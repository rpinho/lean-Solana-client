
// Adapted from Anatoly Yakovenko's percolator-lean svm-runner (Apache-2.0).
// https://github.com/aeyakovenko/percolator-lean/tree/6abfa9e

use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;

const TOKEN_PROGRAM_ID: Address =
    Address::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const TOKEN_2022_PROGRAM_ID: Address =
    Address::from_str_const("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
const WSOL_MINT: Address =
    Address::from_str_const("So11111111111111111111111111111111111111112");
const SYSTEM_PROGRAM_ID: Address =
    Address::from_str_const("11111111111111111111111111111111");
const SPL_TOKEN_RENT_MIN: u64 = 2_039_280;

// Exact v2 layout constants matching Percolator/Layout.lean & Percolator/RewardModule.lean
const DEX_SIZE: usize = 208;
const MKT_SIZE: usize = 400;
const PFL_SIZE: usize = 976;
const INS_SIZE: usize = 88;
const REW_SIZE: usize = 400;
const EPOCH_SIZE: usize = 104;
const BID_SIZE: usize = 120;
const PROP_AMM_SIZE: usize = 272;
const HLP_SIZE: usize = 296;
const HLP_REC_SIZE: usize = 88;
const MAX_LEGS: usize = 8;
const LEG_HEADER: usize = 144;
const LEG_STRIDE: usize = 104;
const POS_SCALE: u64 = 1_000_000;
const ADL_ONE: u64 = 1_000_000_000;

fn make_spl_mint(decimals: u8, supply: u64, mint_auth: &Address) -> Vec<u8> {
    let mut data = vec![0u8; 82];
    data[0..4].copy_from_slice(&1u32.to_le_bytes());
    data[4..36].copy_from_slice(mint_auth.as_ref());
    data[36..44].copy_from_slice(&supply.to_le_bytes());
    data[44] = decimals;
    data[45] = 1;
    data
}

fn make_spl_token_account(mint: &Address, owner: &Address, amount: u64) -> Vec<u8> {
    let mut data = vec![0u8; 165];
    data[0..32].copy_from_slice(mint.as_ref());
    data[32..64].copy_from_slice(owner.as_ref());
    data[64..72].copy_from_slice(&amount.to_le_bytes());
    data[108] = 1; // Initialized
    data
}

fn token_amount(svm: &LiteSVM, acc: &Address) -> u64 {
    let a = svm.get_account(acc).expect("token acc missing");
    u64::from_le_bytes(a.data[64..72].try_into().unwrap())
}

fn read_u64(svm: &LiteSVM, acc: &Address, off: usize) -> u64 {
    let a = svm.get_account(acc).expect("acc missing");
    u64::from_le_bytes(a.data[off..off + 8].try_into().unwrap())
}

fn read_u8(svm: &LiteSVM, acc: &Address, off: usize) -> u8 {
    let a = svm.get_account(acc).expect("acc missing");
    a.data[off]
}

fn pfl_free_capital(svm: &LiteSVM, pfl: &Address) -> u64 {
    read_u64(svm, pfl, 88)
}

fn pfl_locked_mm(svm: &LiteSVM, pfl: &Address) -> u64 {
    read_u64(svm, pfl, 16)
}

fn pfl_total_capital(svm: &LiteSVM, pfl: &Address) -> u64 {
    pfl_free_capital(svm, pfl) + pfl_locked_mm(svm, pfl)
}

fn leg_locked_mm_for_mkt(svm: &LiteSVM, pfl: &Address, mkt_id: u64) -> u64 {
    for idx in 0..MAX_LEGS {
        let base = LEG_HEADER + idx * LEG_STRIDE;
        if read_u8(svm, pfl, base) != 0 && read_u64(svm, pfl, base + 8) == mkt_id {
            return read_u64(svm, pfl, base + 96);
        }
    }
    0
}

fn set_slot(svm: &mut LiteSVM, slot: u64) {
    let mut clock: Clock = svm.get_sysvar();
    clock.slot = slot;
    svm.set_sysvar(&clock);
    svm.expire_blockhash();
}

fn get_slot(svm: &LiteSVM) -> u64 {
    let clock: Clock = svm.get_sysvar();
    clock.slot
}

fn compact_u16_len(n: usize) -> usize {
    if n < 0x80 { 1 } else if n < 0x4000 { 2 } else { 3 }
}

/// Exact Solana legacy wire transaction byte length (must be <= 1,232 bytes for UDP MTU!).
fn legacy_tx_wire_bytes(tx: &Transaction) -> usize {
    let sigs = tx.signatures.len();
    let msg = &tx.message;
    let keys = msg.account_keys.len();
    let ixs = &msg.instructions;
    let mut len = compact_u16_len(sigs) + sigs * 64;
    len += 3; // MessageHeader
    len += compact_u16_len(keys) + keys * 32;
    len += 32; // recent_blockhash
    len += compact_u16_len(ixs.len());
    for ix in ixs {
        len += 1; // program_id_index
        len += compact_u16_len(ix.accounts.len()) + ix.accounts.len();
        len += compact_u16_len(ix.data.len()) + ix.data.len();
    }
    len
}

fn send_ixs_ok_measured(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair, signers: &[&Keypair]) -> (u64, usize) {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let msg = Message::new(ixs, Some(&payer.pubkey()));
    let tx = Transaction::new(signers, msg, bh);
    let wire = legacy_tx_wire_bytes(&tx);
    let res = svm.send_transaction(tx).unwrap_or_else(|e| panic!("Expected OK (wire={}B), got {:?}", wire, e));
    (res.compute_units_consumed, wire)
}

fn send_ixs_ok(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair, signers: &[&Keypair]) -> u64 {
    send_ixs_ok_measured(svm, ixs, payer, signers).0
}

fn send_ok(svm: &mut LiteSVM, ix: Instruction, payer: &Keypair, signers: &[&Keypair]) -> u64 {
    send_ixs_ok(svm, &[ix], payer, signers)
}

fn send_ok_assert_log(
    svm: &mut LiteSVM,
    ix: Instruction,
    payer: &Keypair,
    signers: &[&Keypair],
    expected_prefix: &str,
) -> u64 {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let msg = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(signers, msg, bh);
    let res = svm.send_transaction(tx).unwrap_or_else(|e| panic!("Expected OK, got {:?}", e));
    assert!(
        res.logs.iter().any(|l| l.contains(expected_prefix)),
        "Expected structured log containing '{}' in logs: {:?}",
        expected_prefix,
        res.logs
    );
    res.compute_units_consumed
}

fn send_ixs_err(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair, signers: &[&Keypair], label: &str) {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let msg = Message::new(ixs, Some(&payer.pubkey()));
    let tx = Transaction::new(signers, msg, bh);
    let res = svm.send_transaction(tx);
    assert!(res.is_err(), "Expected rejection for '{}', but tx succeeded!", label);
}

fn send_ixs_try(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair, signers: &[&Keypair]) -> Result<u64, String> {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let msg = Message::new(ixs, Some(&payer.pubkey()));
    let tx = Transaction::new(signers, msg, bh);
    svm.send_transaction(tx)
        .map(|r| r.compute_units_consumed)
        .map_err(|e| format!("{:?}", e))
}

fn send_err(svm: &mut LiteSVM, ix: Instruction, payer: &Keypair, signers: &[&Keypair], label: &str) {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let msg = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(signers, msg, bh);
    let res = svm.send_transaction(tx);
    assert!(res.is_err(), "Expected rejection for '{}', but tx succeeded!", label);
}

fn send_err_custom(
    svm: &mut LiteSVM,
    ix: Instruction,
    payer: &Keypair,
    signers: &[&Keypair],
    expected_code: u32,
    label: &str,
) {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let msg = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(signers, msg, bh);
    let res = svm.send_transaction(tx);
    let err = res.expect_err(&format!(
        "Expected Custom({}) rejection for '{}', but tx SUCCEEDED!",
        expected_code, label
    ));
    let dbg = format!("{:?}", err);
    let needle = format!("Custom({})", expected_code);
    assert!(
        dbg.contains(&needle),
        "Expected {} for '{}', got: {}",
        needle,
        label,
        dbg
    );
}

fn create_prog_acc(svm: &mut LiteSVM, prog_id: &Address, size: usize) -> Address {
    let addr = Keypair::new().pubkey();
    svm.set_account(
        addr,
        Account {
            lamports: 10_000_000,
            data: vec![0u8; size],
            owner: *prog_id,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
    addr
}

fn create_tok_acc_prog(svm: &mut LiteSVM, tok_prog: Address, mint: &Address, owner: &Address, amount: u64) -> Address {
    let addr = Keypair::new().pubkey();
    svm.set_account(
        addr,
        Account {
            lamports: 10_000_000,
            data: make_spl_token_account(mint, owner, amount),
            owner: tok_prog,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
    addr
}

fn create_tok_acc(svm: &mut LiteSVM, mint: &Address, owner: &Address, amount: u64) -> Address {
    create_tok_acc_prog(svm, TOKEN_PROGRAM_ID, mint, owner, amount)
}

fn create_wsol_acc(svm: &mut LiteSVM, owner: &Address, amount: u64) -> Address {
    let addr = Keypair::new().pubkey();
    let mut data = make_spl_token_account(&WSOL_MINT, owner, amount);
    // SPL Token Account layout: is_native = COption::Some(SPL_TOKEN_RENT_MIN) at bytes 109..121
    data[109..113].copy_from_slice(&1u32.to_le_bytes());
    data[113..121].copy_from_slice(&SPL_TOKEN_RENT_MIN.to_le_bytes());
    svm.set_account(
        addr,
        Account {
            lamports: SPL_TOKEN_RENT_MIN + amount,
            data,
            owner: TOKEN_PROGRAM_ID,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
    addr
}

fn mint_supply(svm: &LiteSVM, mint: &Address) -> u64 {
    read_u64(svm, mint, 36)
}

fn derive_rew_auth(rew_prog: &Address, cfg: &Address) -> (Address, u8) {
    Address::find_program_address(&[b"rewm", cfg.as_ref()], rew_prog)
}

/// Pure PDA derivation ONLY — does NOT mock or create the account!
/// `InitDex` itself creates & initializes the SPL Token vault account on-chain via CPI!
fn derive_dex_vault(prog_id: &Address, dex: &Address) -> (Address, u8) {
    Address::find_program_address(&[b"dvlt", dex.as_ref()], prog_id)
}

/// Global + per-market + per-portfolio EXACT invariant verifier!
fn assert_dex_invariants(
    svm: &LiteSVM,
    dex: &Address,
    dex_vault: &Address,
    markets: &[Address],
    portfolios: &[Address],
    label: &str,
) {
    let v = read_u64(svm, dex, 160);
    let c_tot = read_u64(svm, dex, 168);
    let i_tot = read_u64(svm, dex, 176);
    let r_tot = read_u64(svm, dex, 184);
    let s_tot = read_u64(svm, dex, 192);
    let f_tot = read_u64(svm, dex, 200);
    let spl = token_amount(svm, dex_vault);

    assert_eq!(v, spl, "[{}] Dex.vaultBalance ({}) != SPL balance ({})", label, v, spl);
    assert_eq!(
        c_tot as u128 + i_tot as u128 + r_tot as u128 + s_tot as u128 + f_tot as u128,
        v as u128,
        "[{}] EXACT 5-bucket stock equality violated: C({}) + I({}) + R({}) + S({}) + F({}) != V({})",
        label, c_tot, i_tot, r_tot, s_tot, f_tot, v
    );

    let mut sum_i: u64 = 0;
    let mut sum_r: u64 = 0;
    let mut sum_f: u64 = 0;
    for m in markets {
        let r_m = read_u64(svm, m, 216);
        let i_m = read_u64(svm, m, 224);
        let f_m = read_u64(svm, m, 360);
        let oi_l = read_u64(svm, m, 256);
        let oi_s = read_u64(svm, m, 264);
        let raw_l = read_u64(svm, m, 272);
        let raw_s = read_u64(svm, m, 280);
        let adl_l = read_u64(svm, m, 288);
        let adl_s = read_u64(svm, m, 296);
        let max_oi = read_u64(svm, m, 208);

        assert_eq!(oi_l, oi_s, "[{}] Market OI imbalanced: {} != {}", label, oi_l, oi_s);
        assert!(oi_l <= max_oi, "[{}] Market OI {} > maxOi {}", label, oi_l, max_oi);
        assert!(oi_l <= raw_l, "[{}] oiLong {} > rawBasisLong {}", label, oi_l, raw_l);
        assert!(oi_s <= raw_s, "[{}] oiShort {} > rawBasisShort {}", label, oi_s, raw_s);
        assert!(adl_l <= ADL_ONE, "[{}] adlLong {} > ADL_ONE", label, adl_l);
        assert!(adl_s <= ADL_ONE, "[{}] adlShort {} > ADL_ONE", label, adl_s);
        sum_i += i_m;
        sum_r += r_m;
        sum_f += f_m;
    }
    assert_eq!(sum_i, i_tot, "[{}] Σ m.insurance ({}) != Dex.totalInsurance ({})", label, sum_i, i_tot);
    assert_eq!(sum_r, r_tot, "[{}] Σ m.realizedPool ({}) != Dex.totalResidual ({})", label, sum_r, r_tot);
    assert_eq!(sum_f, f_tot, "[{}] Σ m.rewardAccrued ({}) != Dex.totalRewards ({})", label, sum_f, f_tot);
    let _ = s_tot;

    let mut sum_c: u64 = 0;
    for p in portfolios {
        let free_cap = read_u64(svm, p, 88);
        let tot_locked = read_u64(svm, p, 16);
        let tot_mm = read_u64(svm, p, 96);
        let tot_im = read_u64(svm, p, 104);
        let leg_cnt = read_u8(svm, p, 4);
        assert!(leg_cnt as usize <= MAX_LEGS, "[{}] Portfolio legCount exceeded MAX_LEGS: {}", label, leg_cnt);
        let mut calc_mm: u64 = 0;
        let mut calc_im: u64 = 0;
        let mut calc_locked: u64 = 0;
        let mut calc_cnt: u8 = 0;
        for idx in 0..MAX_LEGS {
            let base = LEG_HEADER + idx * LEG_STRIDE;
            let l_locked = read_u64(svm, p, base + 96);
            if read_u8(svm, p, base) != 0 {
                let l_mm = read_u64(svm, p, base + 72);
                let l_im = read_u64(svm, p, base + 80);
                calc_cnt += 1;
                calc_mm += l_mm;
                calc_im += l_im;
                calc_locked += l_locked;
            } else {
                assert_eq!(l_locked, 0, "[{}] Inactive leg {} has nonzero lockedMm {}", label, idx, l_locked);
            }
        }
        assert_eq!(calc_mm, tot_mm, "[{}] Portfolio totalMm mismatch: calc {} != stored {}", label, calc_mm, tot_mm);
        assert_eq!(calc_im, tot_im, "[{}] Portfolio totalIm mismatch: calc {} != stored {}", label, calc_im, tot_im);
        assert_eq!(calc_locked, tot_locked, "[{}] Portfolio totalLockedMm mismatch: calc {} != stored {}", label, calc_locked, tot_locked);
        assert_eq!(calc_cnt, leg_cnt, "[{}] Portfolio legCount mismatch: calc {} != stored {}", label, calc_cnt, leg_cnt);
        sum_c += free_cap + tot_locked;
    }
    assert_eq!(sum_c, c_tot, "[{}] Σ (pfl.freeCapital + pfl.totalLockedMm) ({}) != Dex.totalCapital ({})", label, sum_c, c_tot);
}

// ============================================================================
// Instruction Builders (19 Unified v2 Instructions)
// ============================================================================

fn ix_init_dex(
    prog: Address, dex: Address, admin: Address, mint: Address,
    vault_pda: Address, fee_vault: Address, tok_prog: Address, sys_prog: Address,
    bump: u8, decimals: u8, create_fee: u64, rent_lamports: u64,
) -> Instruction {
    let mut data = vec![0u8; 20];
    data[0] = 0;
    data[1] = bump;
    data[2] = decimals;
    data[4..12].copy_from_slice(&create_fee.to_le_bytes());
    data[12..20].copy_from_slice(&rent_lamports.to_le_bytes());
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(admin, true),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault_pda, false),
            AccountMeta::new_readonly(fee_vault, false),
            AccountMeta::new_readonly(tok_prog, false),
            AccountMeta::new_readonly(sys_prog, false),
        ],
        data,
    }
}

fn ix_sweep_surplus(
    prog: Address, dex: Address, admin: Address, mint: Address,
    vault_pda: Address, fee_vault: Address, tok_prog: Address, amount: u64,
) -> Instruction {
    let mut data = vec![0u8; 9];
    data[0] = 20;
    data[1..9].copy_from_slice(&amount.to_le_bytes());
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new_readonly(admin, true),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault_pda, false),
            AccountMeta::new(fee_vault, false),
            AccountMeta::new_readonly(tok_prog, false),
        ],
        data,
    }
}

fn ix_update_create_fee(prog: Address, dex: Address, admin: Address, new_fee: u64, new_admin: Option<Address>) -> Instruction {
    let mut data = vec![0u8; 9];
    data[0] = 1;
    data[1..9].copy_from_slice(&new_fee.to_le_bytes());
    let mut accounts = vec![AccountMeta::new(dex, false), AccountMeta::new_readonly(admin, true)];
    if let Some(na) = new_admin {
        accounts.push(AccountMeta::new_readonly(na, false));
    }
    Instruction { program_id: prog, accounts, data }
}

#[allow(clippy::too_many_arguments)]
fn ix_create_market_ext(
    prog: Address, dex: Address, mkt: Address, mint: Address, oracle_auth: Address,
    creator: Address, creator_tok: Address, fee_vault: Address,
    init_price: u64, exit_window: u64, max_staleness: u64, warmup_slots: u64,
    im_bps: u64, mm_bps: u64, liq_fee_bps: u64, trade_fee_bps: u64,
    max_move_bps: u64, max_ins_draw_bps: u64, max_oi: u64, min_mm: u64,
) -> Instruction {
    let mut data = vec![0u8; 100];
    data[0] = 2;
    data[4..12].copy_from_slice(&init_price.to_le_bytes());
    data[12..20].copy_from_slice(&exit_window.to_le_bytes());
    data[20..28].copy_from_slice(&max_staleness.to_le_bytes());
    data[28..36].copy_from_slice(&warmup_slots.to_le_bytes());
    data[36..44].copy_from_slice(&im_bps.to_le_bytes());
    data[44..52].copy_from_slice(&mm_bps.to_le_bytes());
    data[52..60].copy_from_slice(&liq_fee_bps.to_le_bytes());
    data[60..68].copy_from_slice(&trade_fee_bps.to_le_bytes());
    data[68..76].copy_from_slice(&max_move_bps.to_le_bytes());
    data[76..84].copy_from_slice(&max_ins_draw_bps.to_le_bytes());
    data[84..92].copy_from_slice(&max_oi.to_le_bytes());
    data[92..100].copy_from_slice(&min_mm.to_le_bytes());
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new_readonly(oracle_auth, false),
            AccountMeta::new_readonly(creator, true),
            AccountMeta::new(creator_tok, false),
            AccountMeta::new(fee_vault, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ],
        data,
    }
}

#[allow(clippy::too_many_arguments)]
fn ix_create_market(
    prog: Address, dex: Address, mkt: Address, mint: Address, oracle_auth: Address,
    creator: Address, creator_tok: Address, fee_vault: Address,
    init_price: u64, exit_window: u64, max_staleness: u64, warmup_slots: u64,
    im_bps: u64, mm_bps: u64, liq_fee_bps: u64, trade_fee_bps: u64,
    max_move_bps: u64, max_ins_draw_bps: u64, max_oi: u64,
) -> Instruction {
    ix_create_market_ext(prog, dex, mkt, mint, oracle_auth, creator, creator_tok, fee_vault,
        init_price, exit_window, max_staleness, warmup_slots, im_bps, mm_bps, liq_fee_bps,
        trade_fee_bps, max_move_bps, max_ins_draw_bps, max_oi, 0)
}

#[allow(clippy::too_many_arguments)]
fn ix_create_market_with_reward(
    prog: Address, dex: Address, mkt: Address, mint: Address, oracle_auth: Address,
    creator: Address, creator_tok: Address, fee_vault: Address,
    init_price: u64, exit_window: u64, max_staleness: u64, warmup_slots: u64,
    im_bps: u64, mm_bps: u64, liq_fee_bps: u64, trade_fee_bps: u64,
    max_move_bps: u64, max_ins_draw_bps: u64, max_oi: u64, min_mm: u64,
    reward_bps: u64, reward_recipient: Address,
) -> Instruction {
    let mut ix = ix_create_market_ext(
        prog, dex, mkt, mint, oracle_auth, creator, creator_tok, fee_vault,
        init_price, exit_window, max_staleness, warmup_slots,
        im_bps, mm_bps, liq_fee_bps, trade_fee_bps,
        max_move_bps, max_ins_draw_bps, max_oi, min_mm,
    );
    ix.data.resize(140, 0);
    ix.data[100..108].copy_from_slice(&reward_bps.to_le_bytes());
    ix.data[108..140].copy_from_slice(reward_recipient.as_ref());
    ix
}

fn ix_claim_reward(
    prog: Address, dex: Address, mkt: Address, rew_auth: Address,
    mint: Address, vault_pda: Address, dest_tok: Address, tok_prog: Address, req_amt: u64,
) -> Instruction {
    let mut data = vec![0u8; 9];
    data[0] = 21;
    data[1..9].copy_from_slice(&req_amt.to_le_bytes());
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new_readonly(rew_auth, true),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault_pda, false),
            AccountMeta::new(dest_tok, false),
            AccountMeta::new_readonly(tok_prog, false),
        ],
        data,
    }
}

fn ix_set_portfolio_matcher(
    prog: Address, pfl: Address, owner: Address, matcher_ctx: Option<Address>,
) -> Instruction {
    let mut accounts = vec![
        AccountMeta::new(pfl, false),
        AccountMeta::new_readonly(owner, true),
    ];
    if let Some(mc) = matcher_ctx {
        accounts.push(AccountMeta::new_readonly(mc, false));
    }
    Instruction { program_id: prog, accounts, data: vec![22] }
}

#[allow(clippy::too_many_arguments)]
fn ix_trade_with_matcher_batch(
    prog: Address, dex: Address,
    taker_pfl: Address, taker_owner: Address, lp_pfl: Address,
    matcher_prog: Address, matcher_ctx: Address,
    offers: &[(Address, u8, bool, u64, u64)], // (mkt, mode, taker_is_long, max_qty, limit_price)
    extra_acc: Option<Address>,
) -> Instruction {
    let k = offers.len();
    let mut data = vec![0u8; 2 + k * 18];
    data[0] = 23;
    data[1] = k as u8;
    let mut accounts = vec![
        AccountMeta::new(dex, false),
        AccountMeta::new(taker_pfl, false),
        AccountMeta::new_readonly(taker_owner, true),
        AccountMeta::new(lp_pfl, false),
        AccountMeta::new_readonly(matcher_prog, false),
        AccountMeta::new(matcher_ctx, false),
    ];
    for (i, &(mkt, mode, taker_is_long, max_qty, limit_price)) in offers.iter().enumerate() {
        let off = 2 + i * 18;
        data[off] = mode;
        data[off + 1] = if taker_is_long { 1 } else { 0 };
        data[off + 2..off + 10].copy_from_slice(&max_qty.to_le_bytes());
        data[off + 10..off + 18].copy_from_slice(&limit_price.to_le_bytes());
        accounts.push(AccountMeta::new(mkt, false));
    }
    if let Some(ex) = extra_acc {
        accounts.push(AccountMeta::new_readonly(ex, false));
    }
    Instruction { program_id: prog, accounts, data }
}

#[allow(clippy::too_many_arguments)]
fn ix_trade_with_matcher(
    prog: Address, dex: Address, mkt: Address,
    taker_pfl: Address, taker_owner: Address, lp_pfl: Address,
    matcher_prog: Address, matcher_ctx: Address, extra_acc: Option<Address>,
    mode: u8, taker_is_long: bool, max_qty: u64, limit_price: u64,
) -> Instruction {
    ix_trade_with_matcher_batch(
        prog, dex, taker_pfl, taker_owner, lp_pfl, matcher_prog, matcher_ctx,
        &[(mkt, mode, taker_is_long, max_qty, limit_price)], extra_acc,
    )
}

fn ix_init_prop_amm(
    matcher_prog: Address, ctx: Address, owner: Address,
    paused: u8, half_spread_bps: u64, impact_bps: u64, max_fill_qty: u64,
    allowed_markets: &[u64],
) -> Instruction {
    assert!(!allowed_markets.is_empty() && allowed_markets.len() <= MAX_LEGS);
    let mut data = vec![0u8; 28 + allowed_markets.len() * 8];
    data[0] = 0;
    data[1] = paused;
    data[2] = allowed_markets.len() as u8;
    data[4..12].copy_from_slice(&half_spread_bps.to_le_bytes());
    data[12..20].copy_from_slice(&impact_bps.to_le_bytes());
    data[20..28].copy_from_slice(&max_fill_qty.to_le_bytes());
    for (i, &mid) in allowed_markets.iter().enumerate() {
        let off = 28 + i * 8;
        data[off..off + 8].copy_from_slice(&mid.to_le_bytes());
    }
    Instruction {
        program_id: matcher_prog,
        accounts: vec![
            AccountMeta::new(ctx, false),
            AccountMeta::new_readonly(owner, true),
        ],
        data,
    }
}

fn ix_update_prop_amm(
    matcher_prog: Address, ctx: Address, owner: Address,
    paused: u8, half_spread_bps: u64, impact_bps: u64, max_fill_qty: u64,
) -> Instruction {
    let mut data = vec![0u8; 28];
    data[0] = 1;
    data[1] = paused;
    data[4..12].copy_from_slice(&half_spread_bps.to_le_bytes());
    data[12..20].copy_from_slice(&impact_bps.to_le_bytes());
    data[20..28].copy_from_slice(&max_fill_qty.to_le_bytes());
    Instruction {
        program_id: matcher_prog,
        accounts: vec![
            AccountMeta::new(ctx, false),
            AccountMeta::new_readonly(owner, true),
        ],
        data,
    }
}

#[allow(clippy::too_many_arguments)]
fn ix_init_hlp_vault(
    hlp_prog: Address, vault: Address, strategist: Address, dex: Address,
    hlp_pfl: Address, hlp_auth_pda: Address, hlp_fee_tok: Address, perc_prog: Address,
    allowed_matcher_prog: Address,
    bump: u8, lockup_slots: u64, deposit_cap: u64, min_deposit: u64,
    allowed_markets: &[u64],
) -> Instruction {
    assert!(!allowed_markets.is_empty() && allowed_markets.len() <= MAX_LEGS);
    let mut data = vec![0u8; 28 + allowed_markets.len() * 8];
    data[0] = 0;
    data[1] = bump;
    data[2] = allowed_markets.len() as u8;
    data[4..12].copy_from_slice(&lockup_slots.to_le_bytes());
    data[12..20].copy_from_slice(&deposit_cap.to_le_bytes());
    data[20..28].copy_from_slice(&min_deposit.to_le_bytes());
    for (i, &mid) in allowed_markets.iter().enumerate() {
        let off = 28 + i * 8;
        data[off..off + 8].copy_from_slice(&mid.to_le_bytes());
    }
    Instruction {
        program_id: hlp_prog,
        accounts: vec![
            AccountMeta::new(vault, false),
            AccountMeta::new_readonly(strategist, true),
            AccountMeta::new(dex, false),
            AccountMeta::new(hlp_pfl, false),
            AccountMeta::new_readonly(hlp_auth_pda, false),
            AccountMeta::new_readonly(hlp_fee_tok, false),
            AccountMeta::new_readonly(perc_prog, false),
            AccountMeta::new_readonly(allowed_matcher_prog, false),
        ],
        data,
    }
}

#[allow(clippy::too_many_arguments)]
fn ix_set_hlp_matcher(
    hlp_prog: Address, vault: Address, strategist: Address,
    hlp_pfl: Address, hlp_auth_pda: Address, perc_prog: Address,
    matcher_ctx: Option<Address>, paused: Option<u8>,
) -> Instruction {
    let mut data = vec![1u8];
    if let Some(p) = paused { data.push(p); }
    let mut accounts = vec![
        AccountMeta::new(vault, false),
        AccountMeta::new_readonly(strategist, true),
        AccountMeta::new(hlp_pfl, false),
        AccountMeta::new_readonly(hlp_auth_pda, false),
        AccountMeta::new_readonly(perc_prog, false),
    ];
    if let Some(mc) = matcher_ctx {
        accounts.push(AccountMeta::new_readonly(mc, false));
    }
    Instruction { program_id: hlp_prog, accounts, data }
}

#[allow(clippy::too_many_arguments)]
fn ix_deposit_hlp(
    hlp_prog: Address, vault: Address, receipt: Address, depositor: Address,
    depositor_tok: Address, dex: Address, hlp_pfl: Address, mint: Address,
    dex_vault: Address, tok_prog: Address, perc_prog: Address, amount: u64,
) -> Instruction {
    let mut data = vec![0u8; 9];
    data[0] = 2;
    data[1..9].copy_from_slice(&amount.to_le_bytes());
    Instruction {
        program_id: hlp_prog,
        accounts: vec![
            AccountMeta::new(vault, false),
            AccountMeta::new(receipt, false),
            AccountMeta::new_readonly(depositor, true),
            AccountMeta::new(depositor_tok, false),
            AccountMeta::new(dex, false),
            AccountMeta::new(hlp_pfl, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(dex_vault, false),
            AccountMeta::new_readonly(tok_prog, false),
            AccountMeta::new_readonly(perc_prog, false),
        ],
        data,
    }
}

#[allow(clippy::too_many_arguments)]
fn ix_withdraw_hlp(
    hlp_prog: Address, vault: Address, receipt: Address, owner: Address,
    dest_tok: Address, dex: Address, hlp_pfl: Address, hlp_auth_pda: Address,
    mint: Address, dex_vault: Address, tok_prog: Address, perc_prog: Address, burn_shares: u64,
) -> Instruction {
    let mut data = vec![0u8; 9];
    data[0] = 3;
    data[1..9].copy_from_slice(&burn_shares.to_le_bytes());
    Instruction {
        program_id: hlp_prog,
        accounts: vec![
            AccountMeta::new(vault, false),
            AccountMeta::new(receipt, false),
            AccountMeta::new(owner, true),
            AccountMeta::new(dest_tok, false),
            AccountMeta::new(dex, false),
            AccountMeta::new(hlp_pfl, false),
            AccountMeta::new_readonly(hlp_auth_pda, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(dex_vault, false),
            AccountMeta::new_readonly(tok_prog, false),
            AccountMeta::new_readonly(perc_prog, false),
        ],
        data,
    }
}

#[allow(clippy::too_many_arguments)]
fn ix_hlp_takeover_liquidate(
    hlp_prog: Address, vault: Address, strategist: Address, dex: Address,
    mkt: Address, owner_pfl_pfl: Address, hlp_fee_tok: Address, mint: Address,
    dex_vault: Address, tok_prog: Address, hlp_pfl: Address, hlp_auth_pda: Address,
    perc_prog: Address, req_qty: u64,
) -> Instruction {
    let mut data = vec![0u8; 9];
    data[0] = 4;
    data[1..9].copy_from_slice(&req_qty.to_le_bytes());
    Instruction {
        program_id: hlp_prog,
        accounts: vec![
            AccountMeta::new_readonly(vault, false),
            AccountMeta::new_readonly(strategist, true),
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new(owner_pfl_pfl, false),
            AccountMeta::new(hlp_fee_tok, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(dex_vault, false),
            AccountMeta::new_readonly(tok_prog, false),
            AccountMeta::new(hlp_pfl, false),
            AccountMeta::new_readonly(hlp_auth_pda, false),
            AccountMeta::new_readonly(perc_prog, false),
        ],
        data,
    }
}

#[allow(clippy::too_many_arguments)]
fn ix_init_reward(
    rew_prog: Address, cfg: Address, mkt_admin: Address, perc_prog: Address,
    dex: Address, mkt: Address, rew_auth_pda: Address,
    quote_mint: Address, quote_vault: Address, quote_tok_prog: Address,
    target_mint: Address, target_escrow: Address, target_tok_prog: Address,
    burn_sink_tok: Option<Address>,
    bump: u8, burn_mode: u8, epoch_slots: u64, min_batch_quote: u64, init_reserve_rate_e6: u64,
) -> Instruction {
    let mut data = vec![0u8; 28];
    data[0] = 0;
    data[1] = bump;
    data[2] = burn_mode;
    data[4..12].copy_from_slice(&epoch_slots.to_le_bytes());
    data[12..20].copy_from_slice(&min_batch_quote.to_le_bytes());
    data[20..28].copy_from_slice(&init_reserve_rate_e6.to_le_bytes());
    let mut accounts = vec![
        AccountMeta::new(cfg, false),
        AccountMeta::new_readonly(mkt_admin, true),
        AccountMeta::new_readonly(perc_prog, false),
        AccountMeta::new_readonly(dex, false),
        AccountMeta::new_readonly(mkt, false),
        AccountMeta::new_readonly(rew_auth_pda, false),
        AccountMeta::new_readonly(quote_mint, false),
        AccountMeta::new_readonly(quote_vault, false),
        AccountMeta::new_readonly(quote_tok_prog, false),
        AccountMeta::new_readonly(target_mint, false),
        AccountMeta::new_readonly(target_escrow, false),
        AccountMeta::new_readonly(target_tok_prog, false),
    ];
    if let Some(sink) = burn_sink_tok {
        accounts.push(AccountMeta::new_readonly(sink, false));
    }
    Instruction { program_id: rew_prog, accounts, data }
}

#[allow(clippy::too_many_arguments)]
fn ix_start_epoch(
    rew_prog: Address, cfg: Address, epoch_acc: Address, dex: Address, mkt: Address,
    rew_auth_pda: Address, quote_mint: Address, dex_vault: Address, quote_vault: Address,
    quote_tok_prog: Address, perc_prog: Address,
) -> Instruction {
    Instruction {
        program_id: rew_prog,
        accounts: vec![
            AccountMeta::new(cfg, false),
            AccountMeta::new(epoch_acc, false),
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new_readonly(rew_auth_pda, false),
            AccountMeta::new_readonly(quote_mint, false),
            AccountMeta::new(dex_vault, false),
            AccountMeta::new(quote_vault, false),
            AccountMeta::new_readonly(quote_tok_prog, false),
            AccountMeta::new_readonly(perc_prog, false),
        ],
        data: vec![1],
    }
}

#[allow(clippy::too_many_arguments)]
fn ix_submit_bid(
    rew_prog: Address, cfg: Address, epoch_acc: Address, bid_receipt: Address,
    bidder: Address, bidder_target_tok: Address, target_escrow: Address,
    target_mint: Address, target_tok_prog: Address, amount: u64,
) -> Instruction {
    let mut data = vec![0u8; 9];
    data[0] = 2;
    data[1..9].copy_from_slice(&amount.to_le_bytes());
    Instruction {
        program_id: rew_prog,
        accounts: vec![
            AccountMeta::new_readonly(cfg, false),
            AccountMeta::new(epoch_acc, false),
            AccountMeta::new(bid_receipt, false),
            AccountMeta::new_readonly(bidder, true),
            AccountMeta::new(bidder_target_tok, false),
            AccountMeta::new(target_escrow, false),
            AccountMeta::new_readonly(target_mint, false),
            AccountMeta::new_readonly(target_tok_prog, false),
        ],
        data,
    }
}

#[allow(clippy::too_many_arguments)]
fn ix_settle_epoch(
    rew_prog: Address, cfg: Address, epoch_acc: Address, rew_auth_pda: Address,
    target_escrow: Address, target_mint: Address, target_tok_prog: Address,
    burn_sink_tok: Option<Address>,
) -> Instruction {
    let mut accounts = vec![
        AccountMeta::new(cfg, false),
        AccountMeta::new(epoch_acc, false),
        AccountMeta::new_readonly(rew_auth_pda, false),
        AccountMeta::new(target_escrow, false),
        AccountMeta::new(target_mint, false),
        AccountMeta::new_readonly(target_tok_prog, false),
    ];
    if let Some(sink) = burn_sink_tok {
        accounts.push(AccountMeta::new(sink, false));
    }
    Instruction { program_id: rew_prog, accounts, data: vec![3] }
}

#[allow(clippy::too_many_arguments)]
fn ix_claim_quote(
    rew_prog: Address, cfg: Address, epoch_acc: Address, bid_receipt: Address,
    bidder: Address, rew_auth_pda: Address, quote_vault: Address,
    bidder_quote_tok: Address, quote_mint: Address, quote_tok_prog: Address,
) -> Instruction {
    Instruction {
        program_id: rew_prog,
        accounts: vec![
            AccountMeta::new(cfg, false),
            AccountMeta::new(epoch_acc, false),
            AccountMeta::new(bid_receipt, false),
            AccountMeta::new(bidder, true),
            AccountMeta::new_readonly(rew_auth_pda, false),
            AccountMeta::new(quote_vault, false),
            AccountMeta::new(bidder_quote_tok, false),
            AccountMeta::new_readonly(quote_mint, false),
            AccountMeta::new_readonly(quote_tok_prog, false),
        ],
        data: vec![4],
    }
}

fn ix_burn_market_admin(prog: Address, mkt: Address, admin: Address) -> Instruction {
    Instruction {
        program_id: prog,
        accounts: vec![AccountMeta::new(mkt, false), AccountMeta::new_readonly(admin, true)],
        data: vec![3, 0],
    }
}

fn ix_update_market_auth(prog: Address, mkt: Address, admin: Address, role: u8, new_key: Address) -> Instruction {
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(mkt, false),
            AccountMeta::new_readonly(admin, true),
            AccountMeta::new_readonly(new_key, false),
        ],
        data: vec![3, role],
    }
}

fn ix_close_account(prog: Address, acc: Address, authority: Address, dest: Address) -> Instruction {
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(acc, false),
            AccountMeta::new_readonly(authority, true),
            AccountMeta::new(dest, false),
        ],
        data: vec![19],
    }
}

#[allow(clippy::too_many_arguments)]
fn ix_liquidate_ext(
    prog: Address, dex: Address, mkt: Address, pfl: Address,
    liq_tok: Address, mint: Address, vault_pda: Address, tok_prog: Address,
    mode: u8, req_qty: u64, takeover: Option<(Address, Address)>,
) -> Instruction {
    let mut data = vec![0u8; 10];
    data[0] = 12;
    data[1] = mode;
    data[2..10].copy_from_slice(&req_qty.to_le_bytes());
    let mut accounts = vec![
        AccountMeta::new(dex, false),
        AccountMeta::new(mkt, false),
        AccountMeta::new(pfl, false),
        AccountMeta::new(liq_tok, false),
        AccountMeta::new_readonly(mint, false),
        AccountMeta::new(vault_pda, false),
        AccountMeta::new_readonly(tok_prog, false),
    ];
    if let Some((liq_pfl, liq_owner)) = takeover {
        accounts.push(AccountMeta::new(liq_pfl, false));
        accounts.push(AccountMeta::new_readonly(liq_owner, true));
    }
    Instruction { program_id: prog, accounts, data }
}

fn ix_update_oracle(prog: Address, mkt: Address, oracle_auth: Address, new_price: u64, fund_sign: u8, fund_e6: u64) -> Instruction {
    let mut data = vec![0u8; 18];
    data[0] = 4;
    data[1..9].copy_from_slice(&new_price.to_le_bytes());
    data[9] = fund_sign;
    data[10..18].copy_from_slice(&fund_e6.to_le_bytes());
    Instruction {
        program_id: prog,
        accounts: vec![AccountMeta::new(mkt, false), AccountMeta::new_readonly(oracle_auth, true)],
        data,
    }
}

/// Smoothly step `mkt` oracle to `target_price` respecting the K=4 per-slot clamp (`maxMoveBps`),
/// advancing the LiteSVM slot by 1 per step. Returns the last step's CU.
fn step_oracle(
    svm: &mut LiteSVM, prog: Address, mkt: Address, oracle: &Keypair,
    target_price: u64, payer: &Keypair,
) -> u64 {
    let max_move_bps = read_u64(svm, &mkt, 192);
    let mut cur = read_u64(svm, &mkt, 112);
    let mut last_cu = 0u64;
    let mut guard = 0u32;
    while cur != target_price {
        guard += 1;
        assert!(guard < 400, "step_oracle did not converge: cur={} target={}", cur, target_price);
        let next_slot = get_slot(svm) + 1;
        set_slot(svm, next_slot);
        let max_step = (((cur as u128 * max_move_bps as u128) / 10_000) as u64).max(1);
        let next_p = if target_price > cur {
            cur.saturating_add(max_step).min(target_price)
        } else {
            cur.saturating_sub(max_step).max(target_price)
        };
        last_cu = send_ok(svm, ix_update_oracle(prog, mkt, oracle.pubkey(), next_p, 0, 0), payer, &[payer, oracle]);
        cur = next_p;
    }
    last_cu
}

/// Synchronously step TWO markets' oracles in lockstep to `target_price` (1 slot per step).
fn step_two_oracles(
    svm: &mut LiteSVM, prog: Address, mkt1: Address, orc1: &Keypair,
    mkt2: Address, orc2: &Keypair, target_price: u64, payer: &Keypair,
) -> u64 {
    let bps1 = read_u64(svm, &mkt1, 192);
    let bps2 = read_u64(svm, &mkt2, 192);
    let mut c1 = read_u64(svm, &mkt1, 112);
    let mut c2 = read_u64(svm, &mkt2, 112);
    let mut last_cu = 0u64;
    let mut guard = 0u32;
    while c1 != target_price || c2 != target_price {
        guard += 1;
        assert!(guard < 400, "step_two_oracles did not converge");
        let next_slot = get_slot(svm) + 1;
        set_slot(svm, next_slot);
        if c1 != target_price {
            let ms = (((c1 as u128 * bps1 as u128) / 10_000) as u64).max(1);
            c1 = if target_price > c1 { c1.saturating_add(ms).min(target_price) } else { c1.saturating_sub(ms).max(target_price) };
            last_cu = send_ok(svm, ix_update_oracle(prog, mkt1, orc1.pubkey(), c1, 0, 0), payer, &[payer, orc1]);
        }
        if c2 != target_price {
            let ms = (((c2 as u128 * bps2 as u128) / 10_000) as u64).max(1);
            c2 = if target_price > c2 { c2.saturating_add(ms).min(target_price) } else { c2.saturating_sub(ms).max(target_price) };
            send_ok(svm, ix_update_oracle(prog, mkt2, orc2.pubkey(), c2, 0, 0), payer, &[payer, orc2]);
        }
    }
    last_cu
}

fn ix_init_portfolio(prog: Address, dex: Address, pfl: Address, owner: Address) -> Instruction {
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(pfl, false),
            AccountMeta::new_readonly(owner, true),
        ],
        data: vec![5],
    }
}

fn ix_deposit_collateral(
    prog: Address, dex: Address, pfl: Address, owner: Address,
    owner_tok: Address, mint: Address, vault_pda: Address, tok_prog: Address, amount: u64,
) -> Instruction {
    let mut data = vec![0u8; 9];
    data[0] = 6;
    data[1..9].copy_from_slice(&amount.to_le_bytes());
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(pfl, false),
            AccountMeta::new_readonly(owner, true),
            AccountMeta::new(owner_tok, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault_pda, false),
            AccountMeta::new_readonly(tok_prog, false),
        ],
        data,
    }
}

fn ix_withdraw_collateral(
    prog: Address, dex: Address, pfl: Address, owner: Address,
    dest_tok: Address, mint: Address, vault_pda: Address, tok_prog: Address, amount: u64,
) -> Instruction {
    let mut data = vec![0u8; 9];
    data[0] = 7;
    data[1..9].copy_from_slice(&amount.to_le_bytes());
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(pfl, false),
            AccountMeta::new_readonly(owner, true),
            AccountMeta::new(dest_tok, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault_pda, false),
            AccountMeta::new_readonly(tok_prog, false),
        ],
        data,
    }
}

fn ix_deposit_insurance_ext(
    prog: Address, dex: Address, mkt: Address, receipt: Address, lp: Address,
    lp_tok: Address, mint: Address, vault_pda: Address, tok_prog: Address, amount: u64, donate: bool,
) -> Instruction {
    let mut data = vec![0u8; 10];
    data[0] = 8;
    data[1..9].copy_from_slice(&amount.to_le_bytes());
    data[9] = if donate { 1 } else { 0 };
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new(receipt, false),
            AccountMeta::new_readonly(lp, true),
            AccountMeta::new(lp_tok, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault_pda, false),
            AccountMeta::new_readonly(tok_prog, false),
        ],
        data,
    }
}

fn ix_deposit_insurance(
    prog: Address, dex: Address, mkt: Address, receipt: Address, lp: Address,
    lp_tok: Address, mint: Address, vault_pda: Address, tok_prog: Address, amount: u64,
) -> Instruction {
    ix_deposit_insurance_ext(prog, dex, mkt, receipt, lp, lp_tok, mint, vault_pda, tok_prog, amount, false)
}

fn ix_withdraw_insurance(
    prog: Address, dex: Address, mkt: Address, receipt: Address, lp: Address,
    dest_tok: Address, mint: Address, vault_pda: Address, tok_prog: Address, burn_shares: u64,
) -> Instruction {
    let mut data = vec![0u8; 9];
    data[0] = 9;
    data[1..9].copy_from_slice(&burn_shares.to_le_bytes());
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new(receipt, false),
            AccountMeta::new_readonly(lp, true),
            AccountMeta::new(dest_tok, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault_pda, false),
            AccountMeta::new_readonly(tok_prog, false),
        ],
        data,
    }
}

fn ix_refresh_leg(prog: Address, dex: Address, mkt: Address, pfl: Address, force_haircut: bool) -> Instruction {
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new(pfl, false),
        ],
        data: vec![10, if force_haircut { 1 } else { 0 }],
    }
}

fn ix_refresh_leg_signed(
    prog: Address, dex: Address, mkt: Address, pfl: Address, owner: Address, force_haircut: bool,
) -> Instruction {
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new(pfl, false),
            AccountMeta::new_readonly(owner, true),
        ],
        data: vec![10, if force_haircut { 1 } else { 0 }],
    }
}

fn ix_trade_ext(
    prog: Address, dex: Address, mkt: Address,
    pfl_l: Address, owner_l: Address, pfl_s: Address, owner_s: Address,
    mode: u8, qty: u64, exec_price: u64,
) -> Instruction {
    let mut data = vec![0u8; 18];
    data[0] = 11;
    data[1] = mode;
    data[2..10].copy_from_slice(&qty.to_le_bytes());
    data[10..18].copy_from_slice(&exec_price.to_le_bytes());
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new(pfl_l, false),
            AccountMeta::new_readonly(owner_l, true),
            AccountMeta::new(pfl_s, false),
            AccountMeta::new_readonly(owner_s, true),
        ],
        data,
    }
}

fn ix_trade(
    prog: Address, dex: Address, mkt: Address,
    pfl_l: Address, owner_l: Address, pfl_s: Address, owner_s: Address,
    mode: u8, qty: u64,
) -> Instruction {
    ix_trade_ext(prog, dex, mkt, pfl_l, owner_l, pfl_s, owner_s, mode, qty, 0)
}

fn ix_liquidate(
    prog: Address, dex: Address, mkt: Address, pfl: Address,
    liq_tok: Address, mint: Address, vault_pda: Address, tok_prog: Address,
) -> Instruction {
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new(pfl, false),
            AccountMeta::new(liq_tok, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault_pda, false),
            AccountMeta::new_readonly(tok_prog, false),
        ],
        data: vec![12],
    }
}

fn ix_clear_dead_leg(prog: Address, dex: Address, mkt: Address, pfl: Address) -> Instruction {
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new(pfl, false),
        ],
        data: vec![13],
    }
}

fn ix_start_wind_down(prog: Address, mkt: Address, caller: Address) -> Instruction {
    Instruction {
        program_id: prog,
        accounts: vec![AccountMeta::new(mkt, false), AccountMeta::new_readonly(caller, true)],
        data: vec![14],
    }
}

fn ix_force_close_pair(prog: Address, dex: Address, mkt: Address, pfl_l: Address, pfl_s: Address) -> Instruction {
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new(pfl_l, false),
            AccountMeta::new(pfl_s, false),
        ],
        data: vec![15],
    }
}

fn ix_resolve_market(prog: Address, dex: Address, mkt: Address) -> Instruction {
    Instruction {
        program_id: prog,
        accounts: vec![AccountMeta::new(dex, false), AccountMeta::new(mkt, false)],
        data: vec![16],
    }
}

fn ix_claim_resolved(prog: Address, dex: Address, mkt: Address, pfl: Address) -> Instruction {
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new(pfl, false),
        ],
        data: vec![17],
    }
}

fn ix_tombstone_market(prog: Address, mkt: Address) -> Instruction {
    Instruction {
        program_id: prog,
        accounts: vec![AccountMeta::new(mkt, false)],
        data: vec![18],
    }
}

/// Build `RefreshLeg` instructions for every active open leg of `pfl` in `markets_by_id`.
fn refresh_open_legs_ixs(
    svm: &LiteSVM,
    prog: Address,
    dex: Address,
    pfl: Address,
    markets: &[(u64, Address)],
) -> Vec<Instruction> {
    let mut ixs = Vec::new();
    for idx in 0..MAX_LEGS {
        let base = LEG_HEADER + idx * LEG_STRIDE;
        if read_u8(svm, &pfl, base) != 0 && read_u8(svm, &pfl, base + 1) != 0 {
            let mid = read_u64(svm, &pfl, base + 8);
            if let Some((_, mkt)) = markets.iter().find(|(id, _)| *id == mid) {
                ixs.push(ix_refresh_leg(prog, dex, *mkt, pfl, false));
            }
        }
    }
    ixs
}

/// Deterministic xorshift64 PRNG for reproducible 1,000-step stateful fuzzing.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn range(&mut self, n: u64) -> u64 {
        if n == 0 { 0 } else { self.next() % n }
    }
}

