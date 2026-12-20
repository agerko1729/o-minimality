module

public import PeriodPerverseMorphisms.Rational

@[expose] public section

/-!
# Recognizing rational sections of the horizontal solution sheaf pointwise
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.PerverseMorphisms

open GeometricPeriods AlgebraicBundle HodgeComparison HodgeBundles AnalyticComparison PerversePeriods
attribute [local instance] HasDerivedCategory.standard
variable {S : Schemes.Space} [Smooth S.hom] {P Q R : Pair S} {d : ℤ}
  (A : Realization P d) (B : Realization Q d)

open TopologicalSpace Opposite RelativeBetti.Coefficients
local notation "T" => RelativeBetti.Image.space S
local notation "R₀" => RelativeBetti.Rational.forget T
variable {U : Opens (Schemes.Point S)} {x : Schemes.Point S} (hx : x ∈ U)

def includeQ : higher P ⟶ (R₀).obj (Sol A.L.connection) :=
  into P.p P.i P.degree ≫ (R₀).map (AnalyticDR.sheafIso _ A.image.comparison).hom

abbrev sections (U : Opens (Schemes.Point S)) := (HodgeSheaf.solutions A.L.connection).sections U
abbrev sourceQ (P : Pair S) (U : Opens (Schemes.Point S)) := (higher P).presheaf.obj (op U)

def represent (u : sourceQ P U) : sections A U := (includeQ A).hom.app (op U) u

theorem evaluate (u : sourceQ P U) :
    (represent A u).val x = toDR A.image x ((higher P).presheaf.germ U x hx u) :=
  (agrees hx u A.image).symm

include hx in
theorem is_rat (u : sourceQ P U) : (represent A u).val x ∈ MixedComparison.rational A.image x := by
  rw [evaluate A hx,← rational_range]
  exact mem_range_self _

abbrev localQ (P : Pair S) := RelativeBetti.LocalSystem.rational P.p P.i P.degree P.stable
abbrev localC (P : Pair S) := RelativeBetti.Local.localSystem P.p P.i P.degree P.stable

include hx in
theorem field (u : sourceQ P U) : (represent A u).val x = A.image.identify.toDR x
    (((localQ P).hom.hom.app (op U) u : RelativeBetti.LocalSystem.sections P.space P.degree U).val.val x) := by
  rw [evaluate A hx]
  exact congrArg (A.image.identify.toDR x) (eval_germ P hx u)

theorem moves : Bijective ((localQ P).hom.hom.app (op U)).hom :=
  (((TopCat.Sheaf.forget _ T).mapIso (localQ P)).app (op U)).toLinearEquiv.bijective

theorem inj : Injective (represent (U := U) A) := by
  intro a b he
  apply (moves (P := P) (U := U)).1
  refine Subtype.ext ((P.space.rule P.degree).ext fun x hx => ?_)
  apply (A.image.identify.toDR x).injective
  exact (field A hx a).symm.trans (he ▸ field A hx b)

theorem all_sections (w : sections A U) (h : ∀ x ∈ U, w.val x ∈ MixedComparison.rational A.image x) :
    ∃ u, represent A u = w := by
  let D := A.image
  let g := AnalyticDR.sheafIso _ D.comparison
  let v := g.inv.hom.app (op U) w
  let s : (P.space.rule P.degree).sections U := (localC P).hom.hom.app (op U) v
  have eq (x : Schemes.Point S) (hx : x ∈ U) : D.identify.toDR x (s.val x) = w.val x := by
    have he := RelativeBetti.Local.agrees_on_sections P.p P.i P.degree P.stable _ D.comparison v hx
    have ew : (g.hom.hom.app (op U) v : sections A U) = w := by
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun e => e.hom) g.inv_hom_id) (op U)) w
    exact he.trans (congrArg (fun b : sections A U => b.val x) ew)
  have hs : s ∈ RelativeBetti.LocalSystem.sections P.space P.degree U := by
    intro x hx
    have he := (rational_iff D x _).mp (h x hx)
    rw [← eq x hx,LinearEquiv.symm_apply_apply] at he
    exact he
  obtain ⟨a,ha⟩ := (moves (P := P) (U := U)).2 ⟨s,hs⟩
  exact ⟨a,(HodgeSheaf.solutions _).ext fun y hy => (field A hy a).trans (ha ▸ eq y hy)⟩

end SharpPeriods.PerverseMorphisms
