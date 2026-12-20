module

public import PeriodGeometricGlue.Transport

@[expose] public section

/-!
# Arithmetic realization on the whole smooth base
-/

namespace SharpPeriods.GeometricGlue

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods ApparentPeriods

set_option autoImplicit false

noncomputable section

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

variable (h : Local P)

def image (d : ℤ) : GeometricPeriods.Image P :=
  letI := h.free.1
  letI := h.free.2
  (link h).image d

theorem arithmetic (d : ℤ) : WeylKatz.Bundle.Global (image P h d).F := by
  let _ := h.free.1
  let _ := h.free.2
  exact global h

include h in
theorem realize : ∃ D : GeometricPeriods.Image P, WeylKatz.Bundle.Global D.F :=
  ⟨image P h 0,arithmetic P h 0⟩

def Claims := ∀ (S : Schemes.Space) (_ : Smooth S.hom) (P : Pair S), Local P →
  ∀ d : ℤ, ∃ D : GeometricPeriods.Image P, D.shift = d ∧ WeylKatz.Bundle.Global D.F

theorem verified : Claims :=
  fun _ _ P h d => ⟨image P h d,rfl,arithmetic P h d⟩

end
end SharpPeriods.GeometricGlue
