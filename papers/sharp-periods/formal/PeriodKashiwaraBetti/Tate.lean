module

public import PeriodKashiwaraBetti.Reality

@[expose] public section

/-!
# Reindexing mixed Hodge structures by a Tate twist
-/

noncomputable section

namespace SharpPeriods.KashiwaraBetti

open Function Set AlgebraicGeometry GeometricPeriods Deligne DeligneGeometry
open RelativeBetti.Monodromy (scalar)
open AdmissibleBetti (NC MC Q Weights Filtration C2)
open MixedComparison (V)
open scoped Schemes Classical
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ}
  {s : Schemes.Point S} {γ : Path s s} {W : AdmissibleBetti.Filtration P l} {c : Fin l → ℤ}



section
variable {E : Type} [AddCommGroup E] [Module ℂ E] {L : Set E} (Y : Mixed L) (t : ℤ)

/-- With a fixed rational generator of the Tate line, the structure
on the twist Y(−t) is carried by the same rational vector space. -/
def twist : Mixed L where
  full := Y.full
  W k := Y.W (k-2*t)
  F p := Y.F (p-t)
  up _ _ h := Y.up (sub_le_sub_right h _)
  down _ _ h := Y.down (sub_le_sub_right h _)
  bounds := by
    obtain ⟨⟨i,h⟩,⟨j,g⟩⟩ := Y.bounds
    exact ⟨⟨i+2*t,by simpa using h⟩,⟨j+2*t,by simpa using g⟩⟩
  ends := by
    obtain ⟨⟨i,h⟩,⟨j,g⟩⟩ := Y.ends
    exact ⟨⟨i+t,by simpa using h⟩,⟨j+t,by simpa using g⟩⟩
  rational _ := Y.rational _
  opposed k := by
    have h := Y.opposed (k-2*t)
    have a (p : ℤ) : k+1-p-t=k-2*t+1-(p-t) := by omega
    have b : k-1-2*t=k-2*t-1 := by omega
    constructor
    · intro s p
      change Y.W (k-2*t)≤Y.flags.flag s (p-t) ⊓ Y.W (k-2*t) ⊔
        Y.flags.flag (!s) (k+1-p-t) ⊓ Y.W (k-2*t) ⊔ Y.W (k-1-2*t)
      rw [a,b]
      exact h.spans s _
    intro s p
    change ∀ x∈Y.flags.flag s (p-t) ⊓ Y.W (k-2*t),∀ y∈Y.flags.flag (!s) (k+1-p-t) ⊓ Y.W (k-2*t),
      x+y∈Y.W (k-1-2*t) → x∈Y.W (k-1-2*t)
    rw [a,b]
    exact h.disjoint s _
end


end SharpPeriods.KashiwaraBetti
