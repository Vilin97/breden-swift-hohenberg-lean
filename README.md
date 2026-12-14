# Breden’s Swift–Hohenberg theorem in Lean

Lean 4 formalization of Maxime Breden’s Theorem 1.3.7 for the stationary Swift–Hohenberg equation at `ρ = 500`. The proof uses all 51 binary64 coefficients from Breden’s published data, interpreted as exact dyadic rationals. It certifies a uniform error of at most **6 × 10⁻¹³** on `[0, π]`, below the theorem’s stated tolerance of **1.72847 × 10⁻¹²**. [Original coefficient data](https://github.com/MaximeBreden/HDR/blob/0aeb92d26707c4c8cc187b47704b92bdaec4ff2b/Code_HDR/data_SH.mat)

The proof uses a Banach fixed-point argument in the space of absolutely summable Fourier coefficients. Lean checks the finite residual and operator bounds by integer arithmetic. The theorem depends on exactly `propext`, `Classical.choice`, and `Quot.sound`. [Lean proof](SwiftHohenberg/Breden.lean) · [Arithmetic certificate](SwiftHohenberg/Breden/Certificate.lean)

## Build

With Elan installed, run these commands from the repository root. The project pins Lean 4.36.0 and its Mathlib revision.

```sh
lake exe cache get
lake build
```

The exported declaration is `SwiftHohenberg.breden_theorem_1_3_7`.

```lean
import SwiftHohenberg

#print axioms SwiftHohenberg.breden_theorem_1_3_7
```

## Trusted computing base

Both `#print axioms` and the exported dependency closure reported exactly
`propext`, `Classical.choice`, and `Quot.sound`. The finite arithmetic
certificate uses `decide +kernel`. Approximate inverse generation supplies
candidate data, and Lean's kernel checks the integer inequalities used in the
proof. The ordinary build loads cached Mathlib artifacts. Proof export replay
rechecks the dependency closure. [Lean proof validation](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)

The 51 Lean coefficients were compared in order, as exact rationals, with the
binary64 values in the pinned MATLAB file. The result uses Breden's cosine
series and the boundary conditions in the theorem statement.
[Original coefficient data](https://github.com/MaximeBreden/HDR/blob/0aeb92d26707c4c8cc187b47704b92bdaec4ff2b/Code_HDR/data_SH.mat)

## Build benchmarks

The benchmarks used proof commit `ed85655`, Lean 4.36.0, and an AMD Ryzen 9
9955HX. Each clean run started with an empty project build directory and
reused the pinned Mathlib artifacts. Times are wall-clock seconds.

| Measurement | Time |
| --- | ---: |
| Clean project builds | 12.60 s, 14.18 s, 18.89 s |
| Clean build median | **14.18 s** |
| No-op build | 0.71 s |
| Standalone certificate with readable arrays | 71.33 s |
| Standalone certificate with packed tables | 10.73 s |

The standalone timings are one run per implementation. The packed certificate
has 147 physical lines, down from 205 in the earlier version. The published
project has 1,415 Lean lines including comments and data. The final theorem
and proof occupy 11 lines.

- Fixed-width packed integers turn table access into shifts and remainders.
- Direct recursive sums reduce kernel computation. A Lean lemma connects them
  to `Finset.sum`.
- Even Fourier symmetry, a 17-by-17 finite preconditioner, and analytic tail
  bounds keep the finite checks small.
  [Arithmetic certificate](SwiftHohenberg/Breden/Certificate.lean)

Bhavik Mehta presented a Lean formalization of the same theorem. A timed
comparison requires a buildable source checkout of his implementation.
[IPAM talk](https://www.youtube.com/watch?v=Nbb7ttoHC34)

## Kernel replay

After building the project, export the theorem and run the bundled checks.

```sh
export_dir=$(mktemp -d)
lake env leanexport SwiftHohenberg -- SwiftHohenberg.breden_theorem_1_3_7 > "$export_dir/breden.ndjson"
sha256sum "$export_dir/breden.ndjson"
lake check --paranoid --from-export="$export_dir/breden.ndjson"
```

The recorded export is 185,526,311 bytes. Its SHA-256 and the full checker
matrix are in [audit-results.json](audit-results.json). All six checks bundled
with Lean 4.36.0 accepted in 165.88 s total, including Con Leche and Con Ron in
verified mode. Lean 4.37.0-rc1's paranoid checker also accepted.

All 39 configurations in the pinned Arena snapshot ran against the export.
The separate Arena runs for Con Leche, Con Ron, and Con Agua took 6.28 s,
8.58 s, and 7.38 s, respectively. Runs could overlap, and their timings include
each checker's preprocessing. MetaLean Fast accepted after the Arena filter,
which preserved the target theorem record byte for byte.
[Checker configurations](https://github.com/leanprover/lean-kernel-arena/tree/3efc637ba8ee6b143e948343617db959bf524a9c/checkers)

| Outcome | Count | Details |
| --- | ---: | --- |
| Accepted | 28 | Includes Lean.jl, RPyLean, and both Pestka variants |
| Declined | 6 | Canonical Min, EVMLean, both Kefir variants, MetaLean Slow, Mini |
| Timed out | 3 | Overfull and Vow at 30 s, Sedno at 400 s |
| Rejected | 1 | Lean4COBOL |
| Allocation failure | 1 | Logos Kernel under a local 44 GiB address-space cap |
