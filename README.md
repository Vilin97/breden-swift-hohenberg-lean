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
