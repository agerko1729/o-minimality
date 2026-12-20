module

public import PeriodDeligneRelative
public import PeriodDeligneAdapted
public import PeriodAlgebraicBundlePeriod

@[expose] public section

/-! # Integration on every geometric affine fiber -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGeneric
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneSpecialize DeligneRelative DeligneAdapted DeligneGeometry
open scoped AffineRings
variable {K:Type} [CommRing K] [Algebra ℂ K] {G:Diagram.Shape} (S:Rings K G)

abbrev dual (x:Point K) (k:ℕ) := Evaluation.Dual (S.bundle.fiber x) k

structure Site (x:Point K) where
  T : Rings ℂ G
  [smooth : ∀i,Algebra.Smooth ℂ (T.R i)]
  E : T.Presentation
  q : Morphism x S T.abs
  cartesian : q.Cartesian
  exact : Exact q
attribute [instance] Site.smooth

variable [∀i,Algebra.Smooth K (S.R i)]
def tensorSite (x:Point K) : Site S x := by
  letI := x.toRingHom.toAlgebra
  haveI : IsScalarTower ℂ K ℂ := .of_algebraMap_eq fun z => (x.commutes z).symm
  let T := tensor ℂ S
  haveI : ∀i,Algebra.Smooth ℂ (T.R i) := fun i => smooth ℂ S i
  exact ⟨T,fun i => AffineRings.affine (T.R i),incl ℂ S,cartesian ℂ S,
    exact_tensor (fun z => ⟨algebraMap ℂ K z,x.commutes z⟩)⟩

namespace Site
variable {S} {x:Point K} (D:Site S x) (k:ℕ)
def order : D.T.space.Betti k≃ₗ[ℂ](S.bundle.fiber x).Betti k :=
  LinearEquiv.ofBijective (D.q.place.betti k) (D.cartesian.place.betti k)
def integrate : D.T.abs.H k≃ₗ[ℂ]dual S x k :=
  (LinearEquiv.ofBijective (D.T.pair D.E k) (D.T.perfect D.E k)).trans (D.order k).symm.dualMap
omit [∀i,Algebra.Smooth K (S.R i)] in
theorem reads [Algebra.FiniteType ℂ K] (E:S.Presentation) (v:S.H k) :
    D.integrate k (D.q.coho k v)=AlgebraicBundlePeriod.period S E x k v := by
  apply LinearMap.ext
  intro b
  obtain ⟨a,rfl⟩ := (D.order k).surjective b
  change D.T.pair D.E k (D.q.coho k v) ((D.order k).symm ((D.order k) a))=_
  rw [LinearEquiv.symm_apply_apply]
  exact (AlgebraicBundlePeriod.value S E D.E D.q k v a).symm
end Site

variable {S} [Algebra.Smooth ℂ K] {k:ℕ} (A:Ready S k)
def vectors (x:Point K) : Column ℂ A.r≃ₗ[ℂ]dual S x k :=
  (dotProductEquiv ℂ (Fin A.r)).trans (A.row x).dualMap

theorem value (x:Point K) (v:Column K A.r) :
    vectors A x (read x v)=A.value x (AlgebraicBundleRealization.basis A v) := by
  apply LinearMap.ext
  intro b
  change dotProduct (x∘v) (A.row x b)=A.value x (∑i,restricted S k (v i) (A.v i)) b
  rw [map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [A.read,show A.value x (restricted S k (v i) (A.v i))=x (v i) • A.value x (A.v i) from
      (A.atPoint x).scales _ _]
  rfl

end SharpPeriods.DeligneGeneric


end

/-! ## Geometric mixed Hodge structures with a de Rham comparison -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGeneric
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneSpecialize DeligneRelative DeligneAdapted DeligneGeometry
open scoped AffineRings
variable {K:Type} [CommRing K] [Algebra ℂ K] {G:Diagram.Shape} (S:Rings K G)

variable (B:Levels G) (k:ℕ) (x:Point K)
structure Input where
  site : Site S x
  V : Type
  [group : AddCommGroup V]
  [scalar : Module ℂ V]
  L : Set V
  M : Mixed L
  cmp : dual S x k≃ₗ[ℂ]V
  w : ∀j,M.W j=(DeligneRelative.W site.T.abs B k j).map ((site.integrate k).trans cmp).toLinearMap
  f : ∀p,M.F p=(PureForms.F site.T.abs k p).map ((site.integrate k).trans cmp).toLinearMap
attribute [instance] Input.group Input.scalar

namespace Input
variable {S B k x} (J:Input S B k x)
abbrev identify := (J.site.integrate k).trans J.cmp
abbrev image (h:Mask G) := (classes J.site.T.abs h k).map J.identify.toLinearMap
theorem effective : DeligneEffective.Effective J.M where
  negative := by rw [J.w,DeligneRelative.negative,Submodule.map_bot]
  zero := by rw [J.f,PureForms.exhaustive _ _ le_rfl,Submodule.map_top,LinearEquiv.range]
theorem top : J.M.W k=⊤ := by rw [J.w,DeligneRelative.total,Submodule.map_top,LinearEquiv.range]

variable [Algebra.Smooth ℂ K] [∀i,Algebra.Smooth K (S.R i)] (A:Ready S k)
def fiber : DeligneAdapted.Fiber k A.r where
  V := J.V
  L := J.L
  M := J.M
  effective := J.effective
  top := J.top
  frame := (vectors A x).trans J.cmp

theorem periods (E:S.Presentation) (v:Column K A.r) :
    (J.fiber A).eval x v=J.cmp (AlgebraicBundlePeriod.period S E x k (AlgebraicBundleRealization.basis A v)) := by
  change J.cmp (vectors A x (read x v))=_
  rw [value]
  exact congrArg J.cmp (LinearMap.ext (AlgebraicBundlePeriod.realize S E A x _)).symm

theorem classes_eq (E:S.Presentation) (h:Mask G) :
    (J.fiber A).image x (moduleOf A h)=((classes S h k).map (J.site.q.coho k)).map J.identify.toLinearMap := by
  have g (v) : (J.fiber A).eval x v=J.identify (J.site.q.coho k (AlgebraicBundleRealization.basis A v)) := by
    rw [periods _ _ E,←J.site.reads];rfl
  rw [Fiber.applied]
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,⟨_,hv,rfl⟩,(g v).symm⟩
  rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
  obtain ⟨v,rfl⟩ := (AlgebraicBundleRealization.basis A).surjective u
  exact ⟨v,hu,g v⟩

theorem lower (E:S.Presentation) (h:Mask G) : (J.fiber A).image x (moduleOf A h)≤J.image h := by
  rw [classes_eq _ _ E]
  exact Submodule.map_mono (forward h _ _)
end Input

end SharpPeriods.DeligneGeneric


end

/-! ## A generic bifiltration on the Gauss–Manin bundle -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGeneric
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneSpecialize DeligneRelative DeligneAdapted DeligneGeometry
open scoped AffineRings
variable {K:Type} [CommRing K] [Algebra ℂ K] {G:Diagram.Shape} (S:Rings K G)

variable {S} {B:Levels G} {k:ℕ} [Algebra.Smooth ℂ K] [∀i,Algebra.Smooth K (S.R i)]
    (A:Ready S k) (J:∀x,Input S B k x) (E:S.Presentation)
abbrev mask (B:Levels G) (k:ℕ) (j:Bool×ℤ) :=
  if j.1 then low G j.2 else rejected B (k-j.2)

include E in
theorem general [IsDomain K] (s:Set K) (t:s.Countable) (h:0∉s) :
    ∃x:Point K,(∀z∈s,x z≠0) ∧ ∀j,((J x).fiber A).image x (moduleOf A (mask B k j))=
      (J x).image (mask B k j) := by
  obtain ⟨x,hx,r⟩ := DeligneSpecialize.common S (mask B k) s t h
  refine ⟨x,hx,fun j => ?_⟩
  rw [Input.classes_eq _ _ E,r (J x).site.q (J x).site.exact j k]

def family [IsDomain K] : DeligneAdapted.Family K k A.r (Point K) where
  W := weight A B
  F := hodge A
  w := DeligneRelative.w A B
  f := DeligneRelative.f A
  at' := id
  data x := (J x).fiber A
  weight x j := ((J x).lower A E (rejected B (k-j))).trans ((J x).w j).ge
  hodge x p := ((J x).lower A E (low G p)).trans ((J x).f p).ge
  general s t h := by
    obtain ⟨x,hx,u⟩ := general A J E s t h
    exact ⟨x,hx,fun j => (u (false,j)).trans ((J x).w j).symm,
      fun p => (u (true,p)).trans ((J x).f p).symm⟩

variable [IsDomain K]
theorem frame : Nonempty (family A J E).Frame := (family A J E).exists_frame

def period (x:Point K) : S.H k→ₗ[ℂ](J x).V :=
  (J x).cmp.toLinearMap.comp (AlgebraicBundlePeriod.period S E x k)

theorem computes (C:(family A J E).Frame) {x:Point K} (hx:x C.P.det≠0) (m p:ℤ) :
    (DeligneRelative.W S B k m⊓PureForms.F S k p).map (period J E x)=(J x).M.W m⊓(J x).M.F p := by
  have a := C.joint hx m p
  change ((J x).fiber A).image x (weight A B m⊓hodge A p)=(J x).M.W m⊓(J x).M.F p at a
  rw [Fiber.applied] at a
  rw [←a]
  apply le_antisymm
  · rintro _ ⟨u,t,rfl⟩
    obtain ⟨v,rfl⟩ := (AlgebraicBundleRealization.basis A).surjective u
    exact ⟨v,t,(J x).periods A E v⟩
  rintro _ ⟨v,t,rfl⟩
  exact ⟨_,t,((J x).periods A E v).symm⟩

theorem differentiates (C:(family A J E).Frame) (δ:Derivation ℂ K K) (i:Fin A.r) :
    (connection A).apply δ (C.P.col i)∈weight A B (C.w i).val⊓hodge A ((C.f i).val-1) :=
  ⟨stable A δ B _ _ (C.column i).1,transverse A δ _ _ (C.column i).2⟩

end SharpPeriods.DeligneGeneric


end

/-! ## Geometric Hodge and weight frames specialize on a dense open and satisfy transversality -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGeneric
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneSpecialize DeligneRelative DeligneAdapted DeligneGeometry
open scoped AffineRings
variable {K:Type} [CommRing K] [Algebra ℂ K] {G:Diagram.Shape} (S:Rings K G)

structure Claims : Prop where
  fiber : ∀{K:Type} [CommRing K] [Algebra ℂ K] {G:Diagram.Shape} (S:Rings K G)
    [∀i,Algebra.Smooth K (S.R i)] (x:Point K), Nonempty (Site S x)
  generic : ∀{K:Type} [CommRing K] [Algebra ℂ K] {G:Diagram.Shape} {S:Rings K G}
    {B:Levels G} {k:ℕ} [Algebra.Smooth ℂ K] [∀i,Algebra.Smooth K (S.R i)]
    (A:Ready S k) (J:∀x,Input S B k x) (E:S.Presentation) [IsDomain K],
    ∃C:(family A J E).Frame,
    (∀x:Point K,x C.P.det≠0 → ∀m p,(DeligneRelative.W S B k m⊓PureForms.F S k p).map (period J E x)=
      (J x).M.W m⊓(J x).M.F p) ∧
    ∀(δ:Derivation ℂ K K) (i:Fin A.r),
      (connection A).apply δ (C.P.col i)∈weight A B (C.w i).val⊓hodge A ((C.f i).val-1)

theorem verified : Claims where
  fiber S _ x := ⟨tensorSite S x⟩
  generic A J E _ :=
    let C := (frame A J E).some
    ⟨C,fun _ h => computes A J E C h,differentiates A J E C⟩

end SharpPeriods.DeligneGeneric
