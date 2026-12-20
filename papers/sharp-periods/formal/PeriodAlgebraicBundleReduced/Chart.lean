module

public import PeriodAlgebraicBundleSheaf
public import PeriodThickening.Reduction

@[expose] public section

/-! # Natural comparison on ordinary affine coordinate rings -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleReduced
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech DeRham
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry
open Embeddings (Hom)
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ} {A B : AlgebraicPairs.Covering m K}
    [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    [∀i,Algebra ℂ (B.ring i)] [∀i,IsScalarTower ℂ K (B.ring i)]
    (f : Hom A B) (ha : Plain A) (hb : Plain B) {k : ℕ}

def step : AlgebraicBundleBase.Morphism (AlgHom.id ℂ K) (rings A) (rings B) where
  map i := (f.map i).restrictScalars ℂ
  base i x := (f.map i).commutes x
  square i j e a := DFunLike.congr_fun (f.comm i j (Cech.adj e).subset).symm a

theorem movement (i : Cech.Index m) (n : ℕ) (x : Omega K (A.ring i) n) :
    (step f).pull i n x=DeRham.pull (f.map i) n x := by
  let v := (step f).lift i
  change v.pull n x = _
  obtain ⟨w,rfl⟩ := symbol_surj _ x
  simp only [project_sum,map_sum,RelativeBase.Lift.pull_smul,DeRham.pull_smul,RelativeBase.Lift.pull_symbol,pull_symbol]
  rfl

include hb in
theorem first (v : A.cochains.Cochain) : ordinary B (f.total v)=(step f).rel.f (ordinary A v) := by
  funext i n
  change _ = (step f).pull i n (ordinary A v i n)
  rw [movement]
  exact unique_lift (hb i) (AlgebraicBundleCech.first B _ _ _)
    (pull_lift (f.map i) (f.along i) (AlgebraicBundleCech.first A v n i))

theorem transfer (w : A.cochains.Cohomology k) :
    relative B hb (f.induced k w)=(step f).coho k (relative A ha w) := by
  obtain ⟨v,rfl⟩ := A.cochains.surj k w
  rw [f.induced_class,class_eq,class_eq]
  apply Subtype.ext
  change (rings B).rel.cls (cocycle B hb _)=(step f).rel.h ((rings A).rel.cls (cocycle A ha v))
  rw [AlgebraicBundleLine.Map.cls]
  exact congrArg _ (Subtype.ext (first f hb v.val))

variable [∀i,Algebra.FiniteType K (A.ring i)] [∀i,Algebra.FiniteType K (B.ring i)]
theorem intrinsic (w : Homotopy.Cohomology A k) :
    AlgebraicBundleWitness.restrict B hb (Embeddings.generators B) (Homotopy.functor f k w)=
      (step f).coho k (AlgebraicBundleWitness.restrict A ha (Embeddings.generators A) w) := by
  have e := DFunLike.congr_fun ((Embeddings.generators A).natural (Embeddings.generators B) f (k:=k)) w
  exact (congrArg (relative B hb) e).trans (transfer f ha hb _)

end SharpPeriods.AlgebraicBundleReduced


end

/-! ## Reduction induces a Cartesian comparison of ordinary complex points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleReduced
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech DeRham
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry
open Embeddings (Hom)
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ} {A B : AlgebraicPairs.Covering m K}
    [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    [∀i,Algebra ℂ (B.ring i)] [∀i,IsScalarTower ℂ K (B.ring i)]
    (f : Hom A B) (ha : Plain A) (hb : Plain B) {k : ℕ}

def space (i : Cech.Index m) : A.points i ≃ₜ Pt (A.ring i) where
  toFun := Subtype.val
  invFun x := ⟨x,(ha i).le.trans bot_le⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _
include ha hb in
theorem cartesian (hf : f.Identical) : (step f).Cartesian := by
  let u (i) := ((space hb i).symm.trans (hf.equiv i)).trans (space ha i)
  have hu (i x) : u i x=(step f).point i x :=
    congrArg Subtype.val ((hf i).choose_spec ((space hb i).symm x))
  refine ⟨fun i x y _ h => (u i).injective ((hu i x).trans (h.trans (hu i y).symm)),?_⟩
  intro i P _ y z he
  let g : C(P, Pt ((rings B).R i)) := ⟨(u i).symm ∘ z,(u i).symm.continuous.comp z.continuous⟩
  have e t : (step f).point i (g t)=z t := (hu _ _).symm.trans ((u i).apply_symm_apply _)
  refine ⟨g,fun t => ?_,e⟩
  have h := ((step f).projection i (g t)).symm
  rw [e,he] at h
  exact h

end SharpPeriods.AlgebraicBundleReduced


end

/-! ## An intrinsic isomorphism when affine intersections are thickenings of smooth algebras -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleReduced
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech DeRham
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry
open Embeddings (Hom)
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ} {A B : AlgebraicPairs.Covering m K}
    [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    [∀i,Algebra ℂ (B.ring i)] [∀i,IsScalarTower ℂ K (B.ring i)]
    (f : Hom A B) (ha : Plain A) (hb : Plain B) {k : ℕ}
open AlgebraicBundleCoherent (Model)
open AlgebraicBundleBase
attribute [local instance] baseModule
variable [Algebra.Smooth ℂ K] [∀i,Algebra.FiniteType K (A.ring i)] [∀i,Algebra.FiniteType K (B.ring i)]
    [∀i,Algebra.Smooth K (B.ring i)]
    {X : Schemes.Space} [Smooth X.hom] (P : GeometricPeriods.Pair X) (u : Schemes.affine K ⟶ X)
    (L : ∀j,GeometricDiagram.Link (rings A) j P.p P.i (GeometricDiagram.points u) univ)
    (h : AlgebraicBundleApproach.Surjects (rings A))
    (V : Model (rings A) k) {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))

include hb P u L h in
theorem thick (e : Thickening.Thick f) :
    Bijective (fun w : Homotopy.Cohomology A k =>
      V.map D (AlgebraicBundleWitness.restrict A ha (Embeddings.generators A) w)) := by
  have ht := cartesian f ha hb e.identical
  have : ∀i,Algebra.Smooth ℂ (B.ring i) := fun i => Algebra.Smooth.comp ℂ K _
  have : ∀i,Algebra.FormallySmooth K (B.ring i) := fun i => (show Algebra.Smooth K (B.ring i) from inferInstance).1
  let E : (rings B).Presentation := fun i => AffineRings.affine (B.ring i)
  have he := Model.surjects ht h
  let M (j) : GeometricDiagram.Link (rings B) j P.p P.i (GeometricDiagram.points u) univ :=
    ((L j).pull ht (mapsTo_univ _ _)).relabel _ (fun _ => rfl)
  have hs := AlgebraicBundleSmooth.models P (rings B) E u he M k
  let T := V.pull ht E
  let g := (e.equiv k).trans (AlgebraicBundleOrdinary.comparison B hb (Embeddings.generators B) k)
  have hh := (AlgebraicBundleFaithful.comparison (rings B) D T hs).comp g.bijective
  have heq : (fun w : Homotopy.Cohomology A k => V.map D (AlgebraicBundleWitness.restrict A ha (Embeddings.generators A) w)) =
      T.map D ∘ g := by
    funext w
    have move := V.natural D ht E D (AlgebraicBundleWitness.restrict A ha (Embeddings.generators A) w)
    rw [← intrinsic f ha hb w] at move
    exact move.symm
  rw [heq]
  exact hh

end SharpPeriods.AlgebraicBundleReduced


end

/-! ## The criterion uses only the reduced coordinate rings -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleReduced
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech DeRham
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry
open Embeddings (Hom)
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ} {A B : AlgebraicPairs.Covering m K}
    [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    [∀i,Algebra ℂ (B.ring i)] [∀i,IsScalarTower ℂ K (B.ring i)]
    (f : Hom A B) (ha : Plain A) (hb : Plain B) {k : ℕ}
open AlgebraicBundleCoherent (Model)
open AlgebraicBundleBase
attribute [local instance] baseModule
variable [Algebra.Smooth ℂ K] [∀i,Algebra.FiniteType K (A.ring i)] [∀i,Algebra.FiniteType K (B.ring i)]
    [∀i,Algebra.Smooth K (B.ring i)]
    {X : Schemes.Space} [Smooth X.hom] (P : GeometricPeriods.Pair X) (u : Schemes.affine K ⟶ X)
    (L : ∀j,GeometricDiagram.Link (rings A) j P.p P.i (GeometricDiagram.points u) univ)
    (h : AlgebraicBundleApproach.Surjects (rings A))
    (V : Model (rings A) k) {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))

def SmoothSupport (A : AlgebraicPairs.Covering m K) : Prop :=
  ∀i, Algebra.Smooth K ((Thickening.reduced A).ring i)
include P u L h in
theorem radical (hr : SmoothSupport A) :
    Bijective (fun w : Homotopy.Cohomology A k =>
      V.map D (AlgebraicBundleWitness.restrict A ha (Embeddings.generators A) w)) := by
  have : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing ℂ K
  have : ∀i,Algebra.Smooth K ((Thickening.reduced A).ring i) := hr
  exact thick (Thickening.reduce A) ha (fun _ => rfl) P u L h V D (Thickening.thick A)

end SharpPeriods.AlgebraicBundleReduced


end

/-! ## Full comparison over any chart whose reduced intersections are smooth -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleReduced
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech AlgebraicBundleBase
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
open AlgebraicBundle GeometricDiagram AlgebraicBundleClasses
open AlgebraicBundleSmooth (data coordinates computes)
variable {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    (D : GeometricPeriods.Image P) (C : Chart D.M) [Nontrivial C.ring]
    (A : LocalPeriods.Atlas P.p P.i (AlgebraicBundleClasses.test D C)) (hD : RegularSingular D.F)
attribute [local instance] AlgebraicBundleSmooth.modules
open AlgebraicBundleCovariant
def Good := SmoothSupport (data D C A)
theorem chart (h : Good D C A) : Bijective (sections D C A hD) := by
  exact C.frame.equivFun.symm.bijective.comp (radical (A:=data D C A) (plain _ _)
    P (Op.chart C.U).enter (patch A) (paths A (stable P)) (model D C A hD) (coordinates D C) h)

include hD in
theorem comparison (h : Good D C A) : ∃!e : A.Classes P.degree ≃ₗ[C.ring] C.sections,
    AlgebraicBundleCovariant.Identifies D C A e.toLinearMap := by
  let v := LinearEquiv.ofBijective (sections D C A hD) (chart D C A hD h)
  refine ⟨v,⟨period D C A hD,covariant D C A hD,differential D C A hD,split D C A hD⟩,fun e he => ?_⟩
  apply LinearEquiv.ext
  exact fun w => AlgebraicBundleSmooth.separates D C A w (he.1 w) (AlgebraicBundleCovariant.period D C A hD w)

end SharpPeriods.AlgebraicBundleReduced
