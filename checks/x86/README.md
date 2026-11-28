# x86-vectors

A native x86-64 check of the vectors from the ALU translation proof. For each emitted byte sequence and
each of 66 input register files, `run_vectors.c` runs the bytes on the CPU and compares the registers,
the frame and temp words and the branch edge with the Lean model's output. Nothing here is part of leansol.
