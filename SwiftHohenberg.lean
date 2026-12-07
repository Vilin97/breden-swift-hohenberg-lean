module

public import SwiftHohenberg.Breden

namespace SwiftHohenberg

@[expose] public noncomputable def ρ : ℝ := 500
public noncomputable abbrev ubar := Breden.ubar
@[expose] public noncomputable def cosSum := Breden.cosSum

/-- Breden's original 51-coefficient Swift–Hohenberg certificate. -/
public theorem breden_theorem_1_3_7 : Problem ρ (cosSum ubar) :=
  Breden.breden_theorem_1_3_7

end SwiftHohenberg
