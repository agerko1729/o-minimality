module

public import PeriodRelativeBettiBaseChange.Reflection
public import PeriodRelativeBettiBaseChange.Strata

@[expose] public section

/-!
# A necessary and sufficient fiber criterion and the missing-fiber obstruction over both fields
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LongExact Schemes
open scoped Schemes Geometric
attribute [local instance] HasDerivedCategory.standard

variable {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
  (A : Node S) (u : T ⟶ S) (k : ℕ)

private theorem unwrap {C : Type*} [Category* C] {a b c d : C}
    (i : a ≅ b) (j : c ≅ d) (v : b ⟶ c) (h : IsIso (i.hom ≫ v ≫ j.hom)) : IsIso v :=
  (isIso_comp_right_iff _ _).mp ((isIso_comp_left_iff _ _).mp h)

private theorem peel {C : Type*} [Category* C] {a b c : C}
    (i : a ≅ b) (v : b ⟶ c) (h : IsIso (i.hom ≫ v)) : IsIso v := (isIso_comp_left_iff _ _).mp h

theorem higher_iff : IsIso (higher (pos A k) u) ↔ ∀ x, IsIso (change (pos A k) u x) := by
  refine ⟨fun h x => ?_,higher_iso _ _⟩
  have ht : IsIso (atFiber (pos A k) u x) := by
    rw [← onStalk]
    exact (Transfer.source (Image.map u) x _ ≪≫ (site x).mapIso (@asIso _ _ _ _ _ h)).isIso_hom
  exact unwrap (unit (pos A k) _).symm (unit (target (pos A k) u) x) _ ht

theorem higherC_iff : IsIso (higherC A u k) ↔ IsIso (higher (pos A k) u) := by
  refine ⟨fun h => ?_,higherC_iso _ _ _⟩
  let i := (pullC u).mapIso (Rational.compareHigher A.p A.i k).symm
  let j := (Transfer.scalar (Image.map u)).app (pos A k).higher
  let t := Rational.compareHigher (A.change u).p (A.change u).i k
  let v := (Rational.complexify (Image.space T)).map (higher (pos A k) u)
  have hv : IsIso v := unwrap j t v (peel i _ h)
  exact @isIso_of_reflects_iso _ _ _ _ _ _ (higher (pos A k) u) (Rational.complexify (Image.space T)) hv
    (Reflection.conservative (Image.space T))

theorem derived_iff : IsIso (derived A u) ↔ Computes A u := by
  refine ⟨fun h n => (higher_iff A u n).mp ?_,derived_iso _ _⟩
  have he := (Lift.degree (ShQ T) n).map_isIso (derived A u)
  rw [cohomology] at he
  exact peel (shift A u n) _ he

theorem derivedC_iff : IsIso (derivedC A u) ↔ Computes A u := by
  refine ⟨fun h n => (higher_iff A u n).mp ((higherC_iff A u n).mp ?_),complex_iso _ _⟩
  have he := (Lift.degree (ShC T) n).map_isIso (derivedC A u)
  rw [cohomologyC] at he
  exact peel (shiftC A u n) _ he

theorem stable_iff (h : Local.Stable (A.change u).space) :
    Computes A u ↔ ∀ k x, Good (pos A k) (along u x) := by
  have hh (n x) : Good (target (pos A n) u) x := stable _ h x
  exact ⟨fun e n x => reflects _ _ _ (higher_iso _ _ (e n)) (hh n x),
    fun hp n x => change_iso _ _ _ (hp n x) (hh n x)⟩

namespace Example

theorem not_higherC : ¬ Nonempty ((pullC (param 0)).obj (Image.cohomology position.p position.i 0) ≅
    Image.cohomology B.p B.i 0) := by
  rintro ⟨e⟩
  have h : IsZero (Image.cohomology B.p B.i 0) :=
    ((Rational.complexify _).map_isZero zero_target).of_iso (Rational.compareHigher B.p B.i 0).symm
  apply fails_pull
  apply (higherC_iff position.toNode (param 0) 0).mp
  exact (h.eq_of_tgt e.hom (higherC position.toNode (param 0) 0)) ▸ e.isIso_hom

theorem not_fullC : ¬ Nonempty (originalC position.toNode (param 0) ≅ (imageC B.toNode).obj) := by
  rintro ⟨e⟩
  let t := Lift.full (pullC (param 0)) (Rational.schemeC position.p position.i)
  let v : (pullDerivedC (param 0)).obj (imageC position.toNode) ≅ imageC B.toNode := ObjectProperty.isoMk _ (t.symm ≪≫ e)
  exact not_higherC ⟨(shiftC position.toNode (param 0) 0).symm ≪≫ (Lift.degree _ 0).mapIso v⟩

end Example

end SharpPeriods.RelativeBetti.BaseChange
