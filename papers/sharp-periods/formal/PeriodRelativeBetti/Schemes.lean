module

public import PeriodRelativeBetti.Transport
public import PeriodBetti.Motion
public import PeriodHodgeComparison.Transport

@[expose] public section

/-!
# Comparison on the relative singular homology of scheme fibers
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open AlgebraicGeometry CategoryTheory Set Filter unitInterval
open scoped Schemes Topology AlgebraicGeometry

variable {S X Y : Schemes.Space} (p : X ⟶ S) (f : Y ⟶ X)
  [∀ s : Schemes.Point S, IsClosedImmersion s.left]

/-- The analytic pair obtained from a morphism over the base.
The fiber and its relative part use scheme-theoretic base change. -/
def family : Family (Schemes.Point S) (Schemes.Point X) where
  bundle := Schemes.points p f
  pair := Schemes.actual p f
  iso := fun s => Schemes.pointIso p f s

variable (k : ℕ) (h : (family p f).Trivializes) (hf : (family p f).IntegralFinite k)
  {x y : Schemes.Point S} (γ : Path x y) (w : ∀ i, Schemes.betti p f (γ i) k)

include h in
theorem carries_iff :
    HodgeComparison.Carries ((family p f).rule k).atPoint γ
      (fun i => (family p f).evaluation k hf (γ i) (w i)) ↔
    ∀ i j, Variation.Paths.includeClass p f k γ i rfl (w i) =
      Variation.Paths.includeClass p f k γ j rfl (w j) :=
  (family p f).carries_iff k γ w h

include h in
theorem carries_lift (a : Schemes.betti p f x k) (hg : Variation.Paths.Products p f γ) :
    HodgeComparison.Carries ((family p f).rule k).atPoint γ
      (fun i => (family p f).evaluation k hf (γ i) (Variation.Paths.lift p f k γ hg i rfl a)) :=
  (carries_iff p f k h hf γ _).mpr fun i j =>
    (Variation.Paths.move_eq p f k γ hg 0 i γ.source rfl a).symm.trans
      (Variation.Paths.move_eq p f k γ hg 0 j γ.source rfl a)

variable {M : S.left.Modules} {D : AlgebraicBundle.Connection M}
  (T : HodgeComparison.Comparison ((family p f).rule k).atPoint D)
  [Smooth S.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

/-- The dual comparison gives the algebraic horizontal functional of
each actual relative homology class, including complex linear combinations. -/
def comparison (u : Schemes.Point S) : Schemes.betti p f u k ≃ₗ[ℂ] AlgebraicBundle.Dual M u :=
  ((family p f).evaluation k hf u).trans (T.cycles u)

theorem eval {O : S.left.Opens} (s : Γ(M,O)) (u : Schemes.Point S) (b : Schemes.betti p f u k) :
    (comparison p f k hf T u b).eval s = T.sectionClass s u b :=
  T.eval s u _

include h in
theorem along_iff : AlgebraicBundle.Along D γ (fun i => comparison p f k hf T (γ i) (w i)) ↔
    ∀ i j, Variation.Paths.includeClass p f k γ i rfl (w i) =
      Variation.Paths.includeClass p f k γ j rfl (w j) :=
  (T.along_iff γ.continuous).trans (carries_iff p f k h hf γ w)

include h in
theorem along_lift (a : Schemes.betti p f x k) (hg : Variation.Paths.Products p f γ) :
    AlgebraicBundle.Along D γ
      (fun i => comparison p f k hf T (γ i) (Variation.Paths.lift p f k γ hg i rfl a)) :=
  (T.along_iff γ.continuous).mpr (carries_lift p f k h hf γ a hg)

end SharpPeriods.RelativeBetti
