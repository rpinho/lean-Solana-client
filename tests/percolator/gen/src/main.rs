#![allow(dead_code)]
include!("helpers.rs");

use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use solana_compute_budget::compute_budget::ComputeBudget;
use solana_instruction::error::InstructionError;
use solana_transaction::TransactionError;
use std::{
    fs,
    path::{Path, PathBuf},
};

const BUDGET: u64 = 200_000;
const ATA: Address = Address::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
const RENT: Address = Address::from_str_const("SysvarRent111111111111111111111111111111111");
const PRICE: u64 = 100 * POS_SCALE;
const MOVE_BPS: u64 = 100;
const DEPOSIT: u64 = 1_000 * POS_SCALE;

fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write;
    let mut out = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        write!(out, "{byte:02x}").unwrap();
    }
    out
}

fn digest(label: &str) -> [u8; 32] {
    Sha256::digest(format!("leansol-percolator-fixture:{label}")).into()
}

fn address(label: &str) -> Address {
    Address::new_from_array(digest(label))
}

fn signer(label: &str) -> Keypair {
    Keypair::new_from_array(digest(label))
}

fn snapshot(svm: &LiteSVM, message: &Message, ix: &Instruction) -> Vec<Value> {
    ix.accounts.iter().map(|meta| {
        let key = meta.pubkey;
        let index = message.account_keys.iter().position(|entry| *entry == key).unwrap();
        let account = svm.get_account(&key);
        let present = account.is_some();
        let account = account.unwrap_or_default();
        json!({
            "key": hex(key.as_ref()),
            "owner": hex(account.owner.as_ref()),
            "lamports": account.lamports,
            "data": hex(&account.data),
            "signer": message.is_signer(index),
            "writable": message.is_maybe_writable_with_reserved_addresses(index, None::<&std::collections::HashSet<Address>>),
            "executable": account.executable,
            "present": present,
        })
    }).collect()
}

fn save_json(path: &Path, value: &Value) {
    let mut bytes = serde_json::to_vec_pretty(value).unwrap();
    bytes.push(b'\n');
    fs::write(path, bytes).unwrap();
}

struct Scenario {
    svm: LiteSVM,
    out: PathBuf,
    payer: Keypair,
    index: usize,
}

impl Scenario {
    fn step(&mut self, name: &str, ix: Instruction, signers: &[&Keypair]) -> (String, Vec<String>) {
        self.svm.expire_blockhash();
        let msg = Message::new(&[ix.clone()], Some(&self.payer.pubkey()));
        assert!(!ix
            .accounts
            .iter()
            .any(|meta| meta.pubkey == self.payer.pubkey()));
        let before = snapshot(&self.svm, &msg, &ix);
        let tx_signers: Vec<_> = std::iter::once(&self.payer)
            .chain(signers.iter().copied())
            .collect();
        let tx = Transaction::new(&tx_signers, msg.clone(), self.svm.latest_blockhash());
        let clock: Clock = self.svm.get_sysvar();
        let (outcome, error, meta) = match self.svm.send_transaction(tx) {
            Ok(meta) => ("success".into(), Value::Null, meta),
            Err(failed) => {
                let outcome = match &failed.err {
                    TransactionError::InstructionError(0, InstructionError::Custom(code)) => {
                        format!("custom error {code}")
                    }
                    TransactionError::InstructionError(0, error) => format!("{error:?}"),
                    error => format!("{error:?}"),
                };
                let error = match &failed.err {
                    TransactionError::InstructionError(0, InstructionError::Custom(code)) => {
                        json!({"variant": "Custom", "code": code})
                    }
                    other => json!({"variant": format!("{other:?}")}),
                };
                (outcome, error, failed.meta)
            }
        };
        let post = snapshot(&self.svm, &msg, &ix);
        self.index += 1;
        let rent = self.svm.get_account(&RENT).expect("rent sysvar");
        save_json(
            &self.out.join(format!("{:02}-{name}.json", self.index)),
            &json!({
                "schema": 1,
                "name": name,
                "program_id": hex(ix.program_id.as_ref()),
                "data": hex(&ix.data),
                "accounts": before,
                "clock": [clock.slot, clock.epoch_start_timestamp as u64, clock.epoch,
                          clock.leader_schedule_epoch, clock.unix_timestamp as u64],
                "rent": hex(&rent.data),
                "compute_budget": BUDGET,
                "result": {
                    "status": outcome,
                    "error": error,
                    "units": meta.compute_units_consumed,
                    "logs": meta.logs,
                    "return_data": {
                        "program_id": hex(meta.return_data.program_id.as_ref()),
                        "data": hex(&meta.return_data.data),
                    },
                    "accounts": post,
                }
            }),
        );
        println!("{name}: {outcome}, {} units", meta.compute_units_consumed);
        if outcome != "success" {
            eprintln!("{name}: {:?}", meta.logs);
        }
        (outcome, meta.logs)
    }

    fn ok(&mut self, name: &str, ix: Instruction, signers: &[&Keypair]) -> Vec<String> {
        let (outcome, logs) = self.step(name, ix, signers);
        assert_eq!(outcome, "success", "{name}");
        logs
    }

    fn seed(&mut self, key: Address, owner: Address, data: Vec<u8>) -> Address {
        self.svm
            .set_account(
                key,
                Account {
                    owner,
                    data,
                    lamports: 10_000_000,
                    ..Account::default()
                },
            )
            .unwrap();
        key
    }

    fn blank(&mut self, name: &str, owner: Address, size: usize) -> Address {
        self.seed(address(name), owner, vec![0; size])
    }
}

fn adapter_init(
    adapter: Address,
    cfg: Address,
    admin: Address,
    percolator: Address,
    market: Address,
    feed: Address,
    bump: u8,
) -> Instruction {
    // Direct FEED mode. Set the age and confidence bounds and disable funding.
    let mut data = vec![0; 28];
    data[1] = bump;
    data[4..12].copy_from_slice(&20u64.to_le_bytes());
    data[12..20].copy_from_slice(&100u64.to_le_bytes());
    Instruction {
        program_id: adapter,
        accounts: vec![
            AccountMeta::new(cfg, false),
            AccountMeta::new_readonly(admin, true),
            AccountMeta::new_readonly(percolator, false),
            AccountMeta::new_readonly(market, false),
            AccountMeta::new_readonly(feed, false),
        ],
        data,
    }
}

fn adapter_crank(
    adapter: Address,
    cfg: Address,
    market: Address,
    feed: Address,
    authority: Address,
    percolator: Address,
) -> Instruction {
    Instruction {
        program_id: adapter,
        accounts: vec![
            AccountMeta::new(cfg, false),
            AccountMeta::new(market, false),
            AccountMeta::new_readonly(feed, false),
            AccountMeta::new_readonly(authority, false),
            AccountMeta::new_readonly(percolator, false),
        ],
        data: vec![1],
    }
}

fn feed_data(price: u64, slot: u64) -> Vec<u8> {
    let mut data = vec![0; 32];
    data[..4].copy_from_slice(b"FEED");
    data[8..16].copy_from_slice(&price.to_le_bytes());
    data[24..32].copy_from_slice(&slot.to_le_bytes());
    data
}

fn main() {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [out] = args.as_slice() else {
        eprintln!("Usage: svm-runner FIXTURE_DIR (from the leansol repository root)");
        std::process::exit(2);
    };
    let root = fs::canonicalize(".").expect("cannot resolve the repository root");
    let out = fs::canonicalize(out).expect("FIXTURE_DIR must already exist");
    if !out.is_dir() || out.starts_with(&root) {
        eprintln!("FIXTURE_DIR must be a directory outside the leansol repository");
        std::process::exit(2);
    }
    let tokens = root.join("tests/programs");
    let program_dir = tokens.join("percolator");
    let mut budget = ComputeBudget::new_with_defaults(false);
    budget.compute_unit_limit = BUDGET;
    let svm = LiteSVM::new()
        .with_compute_budget(budget)
        .with_log_bytes_limit(None);
    let payer = signer("separate transaction fee payer");
    let mut flow = Scenario {
        svm,
        out,
        payer,
        index: 0,
    };
    let percolator = address("percolator");
    let matcher = address("matcher");
    let adapter = address("oracle_adapter");
    let reward = address("reward_module");
    let hlp = address("hlp_vault");
    let programs = [
        ("percolator.so", percolator, &program_dir, 3),
        ("matcher.so", matcher, &program_dir, 3),
        ("oracle_adapter.so", adapter, &program_dir, 3),
        ("reward_module.so", reward, &program_dir, 3),
        ("hlp_vault.so", hlp, &program_dir, 3),
        ("pinocchio_token_program.so", TOKEN_PROGRAM_ID, &tokens, 0),
        (
            "spl_token_2022-10.0.0.so",
            TOKEN_2022_PROGRAM_ID,
            &tokens,
            0,
        ),
        ("spl_associated_token_account-1.1.1.so", ATA, &tokens, 0),
    ];
    let mut manifest = Vec::new();
    for (file, id, dir, version) in programs {
        let bytes = fs::read(dir.join(file)).unwrap();
        assert_eq!(
            u32::from_le_bytes(bytes[48..52].try_into().unwrap()),
            version
        );
        flow.svm
            .add_program(id, &bytes)
            .unwrap_or_else(|e| panic!("{file}: {e}"));
        manifest.push(
            json!({"file": file, "id": hex(id.as_ref()), "version": version,
            "sha256": hex(&Sha256::digest(&bytes))}),
        );
    }
    save_json(&flow.out.join("programs.json"), &json!(manifest));

    let admin = signer("admin");
    let oracle_signer = signer("direct oracle");
    let long = signer("long");
    let short = signer("short");
    for person in [&flow.payer, &admin, &oracle_signer, &long, &short] {
        flow.svm
            .set_account(
                person.pubkey(),
                Account {
                    lamports: 10_000_000_000,
                    ..Account::default()
                },
            )
            .unwrap();
    }
    set_slot(&mut flow.svm, 100);
    let admin_id = admin.pubkey();
    let long_id = long.pubkey();
    let short_id = short.pubkey();
    let dex = flow.blank("dex", percolator, DEX_SIZE);
    let market = flow.blank("market", percolator, MKT_SIZE);
    let reward_cfg = flow.blank("reward config", reward, REW_SIZE);
    let (reward_authority, reward_bump) = derive_rew_auth(&reward, &reward_cfg);
    let long_pfl = flow.blank("long portfolio", percolator, PFL_SIZE);
    let short_pfl = flow.blank("short portfolio", percolator, PFL_SIZE);
    let mint = flow.seed(
        address("quote mint"),
        TOKEN_PROGRAM_ID,
        make_spl_mint(6, 5 * DEPOSIT, &admin_id),
    );
    let long_token = flow.seed(
        address("long token"),
        TOKEN_PROGRAM_ID,
        make_spl_token_account(&mint, &long_id, 2 * DEPOSIT),
    );
    let short_token = flow.seed(
        address("short token"),
        TOKEN_PROGRAM_ID,
        make_spl_token_account(&mint, &short_id, 2 * DEPOSIT),
    );
    let admin_token = flow.seed(
        address("admin token"),
        TOKEN_PROGRAM_ID,
        make_spl_token_account(&mint, &admin_id, DEPOSIT),
    );
    let fees = flow.seed(
        address("fees"),
        TOKEN_PROGRAM_ID,
        make_spl_token_account(&mint, &admin_id, 0),
    );
    let (vault, bump) = derive_dex_vault(&percolator, &dex);
    // InitDex enforces the legacy SPL rent floor even with newer rent rates.
    let rent = flow
        .svm
        .minimum_balance_for_rent_exemption(165)
        .max(SPL_TOKEN_RENT_MIN);
    flow.ok(
        "init-dex",
        ix_init_dex(
            percolator,
            dex,
            admin_id,
            mint,
            vault,
            fees,
            TOKEN_PROGRAM_ID,
            SYSTEM_PROGRAM_ID,
            bump,
            6,
            0,
            rent,
        ),
        &[&admin],
    );

    flow.ok(
        "create-market",
        ix_create_market_with_reward(
            percolator,
            dex,
            market,
            mint,
            oracle_signer.pubkey(),
            admin_id,
            admin_token,
            fees,
            PRICE,
            20,
            50,
            0,
            1_200,
            600,
            50,
            0,
            MOVE_BPS,
            0,
            10_000 * POS_SCALE,
            0,
            500,
            reward_authority,
        ),
        &[&admin],
    );
    let market_id = read_u64(&flow.svm, &market, 8);
    let adapter_cfg = flow.blank("adapter config", adapter, 352);
    let (oracle, oracle_bump) =
        Address::find_program_address(&[b"orac", adapter_cfg.as_ref()], &adapter);
    let feed = flow.seed(
        address("synthetic feed"),
        address("synthetic feed owner"),
        feed_data(PRICE, 100),
    );
    flow.ok(
        "init-adapter",
        adapter_init(
            adapter,
            adapter_cfg,
            admin_id,
            percolator,
            market,
            feed,
            oracle_bump,
        ),
        &[&admin],
    );

    for (role, portfolio, owner, tokens) in [
        ("long", long_pfl, &long, long_token),
        ("short", short_pfl, &short, short_token),
    ] {
        flow.ok(
            &format!("init-{role}"),
            ix_init_portfolio(percolator, dex, portfolio, owner.pubkey()),
            &[owner],
        );
        flow.ok(
            &format!("deposit-{role}"),
            ix_deposit_collateral(
                percolator,
                dex,
                portfolio,
                owner.pubkey(),
                tokens,
                mint,
                vault,
                TOKEN_PROGRAM_ID,
                DEPOSIT,
            ),
            &[owner],
        );
    }
    flow.ok(
        "open-long-short",
        ix_trade(
            percolator, dex, market, long_pfl, long_id, short_pfl, short_id, 0, POS_SCALE,
        ),
        &[&long, &short],
    );
    assert_eq!(read_u64(&flow.svm, &market, 256), POS_SCALE);
    assert_eq!(read_u8(&flow.svm, &long_pfl, LEG_HEADER + 1), 1);
    assert_eq!(read_u8(&flow.svm, &short_pfl, LEG_HEADER + 1), 2);

    set_slot(&mut flow.svm, 101);
    let small = PRICE + PRICE / 200;
    flow.ok(
        "oracle-small-move",
        ix_update_oracle(percolator, market, oracle_signer.pubkey(), small, 0, 0),
        &[&oracle_signer],
    );
    assert_eq!(read_u64(&flow.svm, &market, 112), small);
    set_slot(&mut flow.svm, 102);
    let target = PRICE * 2;
    let (clamped, _) = flow.step(
        "oracle-clamp",
        ix_update_oracle(percolator, market, oracle_signer.pubkey(), target, 0, 0),
        &[&oracle_signer],
    );
    assert_eq!(clamped, "custom error 104");
    assert_eq!(read_u64(&flow.svm, &market, 112), small);
    flow.ok(
        "refresh-long",
        ix_refresh_leg(percolator, dex, market, long_pfl, false),
        &[],
    );
    flow.ok(
        "refresh-short",
        ix_refresh_leg(percolator, dex, market, short_pfl, false),
        &[],
    );
    flow.ok(
        "reduce-only",
        ix_trade(
            percolator,
            dex,
            market,
            long_pfl,
            long_id,
            short_pfl,
            short_id,
            1,
            POS_SCALE / 4,
        ),
        &[&long, &short],
    );
    assert_eq!(read_u64(&flow.svm, &market, 256), POS_SCALE * 3 / 4);
    flow.ok(
        "withdraw",
        ix_withdraw_collateral(
            percolator,
            dex,
            long_pfl,
            long_id,
            long_token,
            mint,
            vault,
            TOKEN_PROGRAM_ID,
            POS_SCALE,
        ),
        &[&long],
    );
    assert_eq!(token_amount(&flow.svm, &long_token), DEPOSIT + POS_SCALE);

    flow.ok(
        "set-oracle-adapter",
        ix_update_market_auth(percolator, market, admin_id, 1, oracle),
        &[&admin],
    );
    set_slot(&mut flow.svm, 103);
    flow.seed(
        feed,
        address("synthetic feed owner"),
        feed_data(target, 103),
    );
    let logs = flow.ok(
        "adapter-crank",
        adapter_crank(adapter, adapter_cfg, market, feed, oracle, percolator),
        &[],
    );
    assert!(logs.contains(&format!("Program {percolator} invoke [2]")));
    assert_eq!(
        read_u64(&flow.svm, &market, 112),
        small + small * MOVE_BPS / 10_000
    );

    flow.ok(
        "refresh-long-for-matcher",
        ix_refresh_leg(percolator, dex, market, long_pfl, false),
        &[],
    );
    flow.ok(
        "refresh-short-for-matcher",
        ix_refresh_leg(percolator, dex, market, short_pfl, false),
        &[],
    );
    let ctx = flow.blank("matcher context", matcher, PROP_AMM_SIZE);
    flow.ok(
        "init-matcher",
        ix_init_prop_amm(matcher, ctx, short_id, 0, 0, 0, POS_SCALE, &[market_id]),
        &[&short],
    );
    flow.ok(
        "set-portfolio-matcher",
        ix_set_portfolio_matcher(percolator, short_pfl, short_id, Some(ctx)),
        &[&short],
    );
    let logs = flow.ok(
        "trade-through-matcher",
        ix_trade_with_matcher(
            percolator,
            dex,
            market,
            long_pfl,
            long_id,
            short_pfl,
            matcher,
            ctx,
            None,
            0,
            true,
            POS_SCALE / 4,
            PRICE * 2,
        ),
        &[&long],
    );
    assert!(logs.contains(&format!("Program {matcher} invoke [2]")));
    assert_eq!(read_u64(&flow.svm, &market, 256), POS_SCALE);
    assert_dex_invariants(
        &flow.svm,
        &dex,
        &vault,
        &[market],
        &[long_pfl, short_pfl],
        "matcher fill",
    );

    let reward_vault = flow.seed(
        address("reward quote vault"),
        TOKEN_PROGRAM_ID,
        make_spl_token_account(&mint, &reward_authority, 0),
    );
    let target_mint = flow.seed(
        address("reward target mint"),
        TOKEN_2022_PROGRAM_ID,
        make_spl_mint(6, 0, &admin_id),
    );
    let target_escrow = flow.seed(
        address("reward target escrow"),
        TOKEN_2022_PROGRAM_ID,
        make_spl_token_account(&target_mint, &reward_authority, 0),
    );
    flow.ok(
        "init-reward",
        ix_init_reward(
            reward,
            reward_cfg,
            admin_id,
            percolator,
            dex,
            market,
            reward_authority,
            mint,
            reward_vault,
            TOKEN_PROGRAM_ID,
            target_mint,
            target_escrow,
            TOKEN_2022_PROGRAM_ID,
            None,
            reward_bump,
            0,
            32,
            POS_SCALE,
            POS_SCALE,
        ),
        &[&admin],
    );

    let hlp_cfg = flow.blank("hlp config", hlp, HLP_SIZE);
    let hlp_pfl = flow.blank("hlp portfolio", percolator, PFL_SIZE);
    let (hlp_auth, hlp_bump) = Address::find_program_address(&[b"hlpv", hlp_cfg.as_ref()], &hlp);
    let hlp_fees = flow.seed(
        address("hlp fee token"),
        TOKEN_PROGRAM_ID,
        make_spl_token_account(&mint, &hlp_auth, 0),
    );
    let logs = flow.ok(
        "init-hlp",
        ix_init_hlp_vault(
            hlp,
            hlp_cfg,
            admin_id,
            dex,
            hlp_pfl,
            hlp_auth,
            hlp_fees,
            percolator,
            matcher,
            hlp_bump,
            20,
            10 * DEPOSIT,
            POS_SCALE,
            &[market_id],
        ),
        &[&admin],
    );
    assert!(logs.contains(&format!("Program {percolator} invoke [2]")));
    assert_eq!(&flow.svm.get_account(&hlp_pfl).unwrap().data[..4], b"PFLO");
}
