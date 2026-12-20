module

public import PeriodDeligneSmoothCurveVariations

@[expose] public section

/-! # Families with several smooth sources -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMultipleModel
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
open DeligneFamilyMap (Family)
open DeligneMarkedModel (restrict fiber marking)
open DeligneCurveDimension (Small curves)
open DeligneGeometry (Mixed)
open DeligneClosedSupports (Algebraic)
open DeligneRealizations (original)
variable (A:Family K)

open DeligneCurveBase (Curves mixed structureOn)
open DeligneSubquotient (Has Both)
open DeligneIntrinsicFamilies (Proper)

open DeligneArrows (marks)
open DeligneMarkDichotomy (Full)
open DeligneSystems (Admissible)
open IsotrivialCurves (Local)

open DeligneArrows (Map replace)
open DeligneFamilyMap (field)
open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (Ready joint)
variable {ι:Type} (B:ι→Family K)
structure Presentation where
  Z : Space
  j : Z⟶A.X
  [closed : IsClosedImmersion j.left]
  larger : marks A⊆range (along j)
  extra : ∀x:Character K,((replace A j).mark x \ A.mark x).Finite
  u : ∀i,Map (B i) (replace A j)
  equal : ∀i,(u i).equal
  outside : UniqueAway (joint (fun i => (u i).f)) (range (along j))
attribute [instance] Presentation.closed

variable {A B}
namespace Presentation
variable (T:Presentation A B) (x:Character K)
abbrev J:=replace A T.j
abbrev insert:=DeligneArrows.enlarge A T.j T.larger
abbrev f (i:ι):=(T.u i).point x
instance [Curves A] : Curves T.J:=⟨Curves.small (A:=A)⟩
instance [IsSeparated A.p.left] : IsSeparated T.J.p.left:=inferInstanceAs (IsSeparated A.p.left)
omit [Algebra.FiniteType ℂ K] in
theorem unique : UniqueAway (joint (T.f x)) (T.J.mark x) := by
  let s := specMap x
  intro y hy
  have b : along (inclusion T.J.p s) y∉marks T.J := (fiber_mem T.J.p s T.J.i y).not.mp hy
  obtain ⟨⟨i,v⟩,hv,h⟩ := T.outside _ b
  change along (T.u i).f v=along (inclusion T.J.p s) y at hv
  have r : v∈range (along (inclusion (B i).p s)) := by
    rw [fiber_range]
    change along (B i).p v=s
    rw [←(T.u i).base,hv]
    exact (fiber_range T.J.p s).subset (mem_range_self y)
  obtain ⟨w,rfl⟩ := r
  refine ⟨⟨i,w⟩,along_inj (inclusion T.J.p s) (((T.u i).apply s w).trans hv),?_⟩
  rintro ⟨j,z⟩ hz
  have t := h ⟨j,along (inclusion (B j).p s) z⟩
    (((T.u j).apply s z).symm.trans (congrArg (along (inclusion T.J.p s)) hz))
  have a:j=i:=congrArg Sigma.fst t
  subst j
  have e:z=w:=along_inj (inclusion (B i).p s) (eq_of_heq (Sigma.mk.inj t).2)
  rw [e]
end Presentation

theorem nonempty (U:Space) [LocallyOfFiniteType U.hom] [AlgebraicGeometry.IsIntegral U.left] : Nonempty (Point U) := by
  let j:DeligneIrreducibleComponents.Index U:=⟨_,irreducibleComponent_mem_irreducibleComponents (genericPoint U.left)⟩
  exact Nonempty.map (along (DeligneIrreducibleComponents.enter j)) (DeligneComponentCover.inhabited j)
theorem closed {U X:Space} [CompactSpace U.left] [IsProper U.hom]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom] (f:U⟶X) : IsClosedMap (along f) := by
  have : IsProper (f.left≫X.hom):=by rw [f.w];infer_instance
  have : IsProper f.left := IsProper.of_comp f.left X.hom
  exact (RelativeBetti.BaseChange.Ultra.proper f).isClosedMap

end SharpPeriods.DeligneMultipleModel


end

/-! ## The actual comparison is jointly injective in positive degree -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMultipleModel
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
open DeligneFamilyMap (Family)
open DeligneMarkedModel (restrict fiber marking)
open DeligneCurveDimension (Small curves)
open DeligneGeometry (Mixed)
open DeligneClosedSupports (Algebraic)
open DeligneRealizations (original)
variable (A:Family K)

open DeligneCurveBase (Curves mixed structureOn)
open DeligneSubquotient (Has Both)
open DeligneIntrinsicFamilies (Proper)

open DeligneArrows (marks)
open DeligneMarkDichotomy (Full)
open DeligneSystems (Admissible)
open IsotrivialCurves (Local)

open DeligneArrows (Map replace)
open DeligneFamilyMap (field)
open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (Ready joint)
variable {ι:Type} (B:ι→Family K)
theorem vanish {X Y:Space} (f:Y⟶X) {M:DeligneMarked.Mark X} {N:DeligneMarked.Mark Y}
    (s:MapsTo (along f) N M) (t:N=DeligneExceptional.pre f M) (k:ℕ)
    (z:RelativeBetti.Cohomology (DeligneExceptional.pair M) k)
    (a:RelativeBetti.pull k (DeligneMarked.arrow f s) z=0) :
    RelativeBetti.pull k (DeligneExceptional.projection f M) z=0 := by
  subst N;exact a

variable {A B}
namespace Presentation
variable (T:Presentation A B) [IsSeparated A.p.left] (x:Character K)
omit [Algebra.FiniteType ℂ K]
theorem onto (k:ℕ) : Surjective (field (k+1) T.insert.arrow x) := by
  have := DeligneModification.hausdorff (A.top x)
  rw [field,DeligneArrows.enlarged]
  exact DeligneFiniteExtras.surjective _ (DeligneClosedSupports.immersion (fiberMap A.p _ A.i)).closed (T.extra x) k
theorem ready (u:∀i,Proper (B i)) : Ready (T.f x) (T.J.mark x) where
  each i := by
    have:=(u i x).2
    exact nonempty ((B i).top x)
  closed i := by
    have:=(u i x).1
    exact DeligneMultipleModel.closed (T.f x i)
  outside:=T.unique x

variable [Finite ι] [∀i,IsSeparated (B i).p.left]
theorem detects (r:Ready (T.f x) (T.J.mark x)) (k:ℕ) (z:T.J.H (k+1) x)
    (e:∀i,field (k+1) (T.u i).arrow x z=0) : z=0 := by
  have a:=DeligneUnpointedCover.bijective (DeligneClosedSupports.immersion (fiberMap T.J.p _ T.J.i)) r k
  apply a.1
  rw [map_zero]
  funext i
  have u:=e i
  rw [field,Map.computes] at u
  exact vanish (T.f x i) ((T.u i).mapped (specMap x)) ((T.u i).marking x (T.equal i)) _ z u
end Presentation

def Claims := ∀{K:Type} [CommRing K] [Algebra ℂ K] {ι:Type} [Finite ι] {A:Family K}
  {B:ι→Family K} [IsSeparated A.p.left] [∀i,IsSeparated (B i).p.left] (T:Presentation A B)
  (x:Character K), (∀i,Proper (B i)) → ∀ k,Surjective (field (k+1) T.insert.arrow x) ∧
    ∀z:T.J.H (k+1) x,(∀i,field (k+1) (T.u i).arrow x z=0) → z=0
theorem verified : Claims := fun T x u k => ⟨T.onto x k,T.detects x (T.ready x u) k⟩

end SharpPeriods.DeligneMultipleModel
