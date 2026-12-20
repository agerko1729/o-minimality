module

public import PeriodBoundarySplitting.Corrections

@[expose] public section

/-!
# Criterion on the input labels alone
-/

namespace SharpPeriods.BoundarySplitting

open Set Function Filter Topology CategoryTheory RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## The two-weight rational splitting obstruction
-/

section d35split

open scoped Classical
open BoundaryPinching (Labeled)
open PathCocycles (Arc)
open PathHomology (path image Returns)
open MarkedLine (Line V Cuts)
open DeligneLineHodge (F₁ W₀)
open DeligneLineExtension (Torsion normalized)
open PuncturePeriods (turn)
variable {S X:Type}[TopologicalSpace S][TopologicalSpace X]{m n:ℕ}
  {F:MarkedMotion.Family S n m}{B:Family S X}
  (q:Labeled F B)(x:S)

theorem complementary : IsCompl (lower q x) (upper q x):=by
  let f:V (F.a x) (F.b x)→ₗ[ℂ]B.V 1 x:=q.field 1 x
  let W:=W₀ (F.distinct x)
  let H:=F₁ (F.distinct x)
  have h:IsCompl W H:=DeligneLineHodge.splitting (F.distinct x)
  change IsCompl (W.map f) (H.map f)
  refine ⟨Submodule.disjoint_def.mpr ?_,codisjoint_iff.mpr ?_⟩
  · rintro y ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
    have a:v-u∈f.ker:=by change f (v-u)=0;rw [map_sub,eu,ev,sub_self]
    have b:v∈W:=(sub_add_cancel v u) ▸ W.add_mem (q.kernel x a) hu
    rw [←ev,Submodule.disjoint_def.mp h.disjoint v b hv,map_zero]
  rw [←Submodule.map_sup,h.sup_eq_top,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (q.surjective x)

def Split:=∃U ≤ upper q x,IsCompl (lower q x) U ∧ RationalHodge.Rational (lattice (B.pair x) 1) U
theorem split_iff : Split q x ↔ RationalHodge.Rational (lattice (B.pair x) 1) (upper q x):=by
  constructor
  · rintro ⟨U,hu,hh,e⟩
    suffices U=upper q x by rwa [←this]
    rw [←sup_bot_eq U,←(complementary q x).inf_eq_bot,←sup_inf_assoc_of_le _ hu,hh.symm.sup_eq_top,top_inf_eq]
  exact fun h=>⟨_,le_rfl,complementary q x,h⟩

theorem rational : RationalHodge.Rational (lattice (B.pair x) 1) (upper q x) ↔ Test q x:=
  ⟨necessary _ _,sufficient _ _⟩
theorem split : Split q x ↔ Test q x:=(split_iff q x).trans (rational q x)

end d35split

/-!
## The rational splitting criterion on the canonical system
-/

section d35sys

open AlgebraicGeometry DeligneKummer
open scoped Classical AlgebraicGeometry Schemes
open Schemes (affine)
open MarkedScheme (Pt model atPt)
variable {A:Type}[CommRing A][Algebra ℂ A][Smooth (affine A).hom]
  {n m:ℕ}{P:Poles A n}(M:Marks P m){X Y:Schemes.Space}
  [LocallyOfFiniteType X.hom][CompactSpace X.left]
  (f:X⟶affine A)(d:Y⟶X)[IsClosedImmersion d.left]
  (q:BoundaryCurves.Cover M f d)(x:Pt A)

theorem steps : lower q x=AdmissibleGraded.level (BoundaryMixed.weights (BoundaryCurves.system M f d q) x) MarkedWeights.centers 0 ∧
    upper q x=(BoundaryCurves.system M f d q).G 1 x:=by
  constructor
  · exact (BoundaryCurves.project M f d q x _).trans
      ((congrArg _ (MarkedVariation.filters M x 0).1).trans ((BoundaryCurves.quotient M f d q).fibers x 0).1)
  exact (BoundaryCurves.project M f d q x _).trans
    ((congrArg _ (MarkedVariation.filters M x 1).2).trans ((BoundaryCurves.quotient M f d q).fibers x 1).2)

def Rational:=RationalHodge.Rational ((BoundaryCurves.pair M f d q).lattice.carrier x)
  ((BoundaryCurves.system M f d q).G 1 x)
theorem criterion : Rational M f d q x ↔ Test q x:=by
  rw [Rational,←(steps M f d q x).2]
  exact rational _ _

end d35sys

/-!
## Criterion on the input labels alone
-/

section d35label

open AlgebraicGeometry DeligneKummer
open scoped Classical AlgebraicGeometry Schemes
open Schemes (affine)
open MarkedScheme (Pt model atPt)
variable {A:Type}[CommRing A][Algebra ℂ A][Smooth (affine A).hom]
  {n m:ℕ}{P:Poles A n}(M:Marks P m)
  {ι:Type}(p:Fin (m+1)→ι)(s:Set ι)(x:Pt A)
open BoundaryFamily (cover pair system)
open DeligneLineExtension (Torsion)

theorem equal (i j:Fin (m+1)) : (cover M p s).tag x i=(cover M p s).tag x j ↔ p i=p j :=by
  let t:=(model M).distinct x
  change (cover M p s).f x (t.mark i)=(cover M p s).f x (t.mark j) ↔ _
  rw [(cover M p s).same]
  constructor
  · rintro (h|⟨a,b,ha,hb,h⟩)
    · exact congrArg p (t.marks (congrArg Subtype.val h))
    exact (congrArg p (t.marks ha)).trans (h.trans (congrArg p (t.marks hb)).symm)
  exact fun h=>.inr ⟨i,j,rfl,rfl,h⟩

theorem marked (i:Fin (m+1)) : (cover M p s).tag x i∈BoundaryPinching.Labeled.small x ↔ p i∈s:=by
  let t:=(model M).distinct x
  refine ((cover M p s).picks x (t.mark i)).trans ?_
  exact ⟨fun ⟨j,h,hj⟩=>(t.marks h).symm ▸ hj,fun h=>⟨i,rfl,h⟩⟩

def Condition := ∀i j:Fin (m+1),p i=p j ∨ p i∈s ∧ p j∈s → ∀k:Fin n,
  Torsion ((atPt x (M.b j)-atPt x (P.a k))/(atPt x (M.b i)-atPt x (P.a k)))
theorem labels : Test (cover M p s) x ↔ Condition M p s x:=by
  simp only [Test,Tie,equal,marked]
  rfl
theorem pinched : RationalHodge.Rational ((pair M p s).lattice.carrier x) ((system M p s).G 1 x) ↔
    Condition M p s x := (criterion _ _ _ _ _).trans (labels M p s x)

end d35label

end
end SharpPeriods.BoundarySplitting
