module

public import PeriodKashiwaraBetti.Criterion
public import PeriodKashiwaraBetti.Tate

@[expose] public section

/-!
# All monodromy powers act as strict morphisms into Tate twists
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


variable (w : Weights W c) (h : AdmissibleBetti.Result γ W c) (F : ℤ → Submodule ℂ (V P s))
  (t : Antitone F) (e : (∃ i,F i=⊤) ∧ (∃ i,F i=⊥)) (u : KashiwaraLimit.Shift (NC P γ) F 1)

theorem power_rational (P : Pair S) (γ : Path s s) (r : ℕ) :
    MapsTo (NC P γ ^ r) (P.lattice.carrier s) (RationalHodge.fractions (P.lattice.carrier s)) := by
  induction r with
  | zero => rw [pow_zero];exact fun _ hx => RationalHodge.integral _ hx
  | succ r ih =>
    intro x hx
    rw [← AdmissibleBetti.fractions] at ih ⊢
    obtain ⟨v,hv⟩ := ih hx
    rw [pow_succ',Module.End.mul_apply,← hv,AdmissibleBetti.compare]
    exact mem_range_self _

variable {Z : Mixed (P.lattice.carrier s)} (v : Limit F γ W c Z)
include u v

theorem morphism (r : ℕ) : Z.Maps (twist Z r) (NC P γ ^ r) := by
  refine ⟨power_rational P γ r,fun i => v.2.1.power i r,?_⟩
  have w := u.pow r
  rw [one_mul,← v.1] at w
  exact fun i => w i

theorem joint (r : ℕ) (i p : ℤ) :
    (F p ⊓ Z.W i).map (NC P γ ^ r)=F (p-r) ⊓ Z.W (i-2*r) ⊓ (NC P γ ^ r).range := by
  rw [← v.1]
  exact (morphism F u v r).joint _ _


end SharpPeriods.KashiwaraBetti
