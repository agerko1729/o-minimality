module

public import PeriodDeligneFamilyMap

@[expose] public section

/-! # From scheme morphisms to arrows on the relative topological spaces -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneArrows
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap
variable {A B:Family K}

abbrev marks (A:Family K) := range (along A.i)
structure Map (A B:Family K) where
  f : A.X⟶B.X
  commutes : f≫B.p=A.p
  respects : MapsTo (along f) (marks A) (marks B)
namespace Map
variable (u:Map A B)
omit [Algebra.FiniteType ℂ K]
theorem base (y:Point A.X) : along B.p (along u.f y)=along A.p y := by
  unfold along;rw [Category.assoc,u.commutes]
def arrow : Arrow A B where
  f _ z := ⟨along u.f z.val,(u.base z.val).trans z.prop⟩
  continuous_total := ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_along u.f).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  maps _ _ h := u.respects h

variable (x:Point (affine K))
def fiber : Schemes.fiber A.p x⟶Schemes.fiber B.p x :=
  fiberLift B.p x (inclusion A.p x≫u.f) (by
    rw [Over.comp_left,Category.assoc,←Over.comp_left,u.commutes]
    exact inclusion_fac ..)
theorem square : u.fiber x≫inclusion B.p x=inclusion A.p x≫u.f := fiberLift_fac ..
theorem apply (y:Point (Schemes.fiber A.p x)) :
    along (inclusion B.p x) (along (u.fiber x) y)=along u.f (along (inclusion A.p x) y) := by
  unfold along;rw [Category.assoc,square,Category.assoc]
theorem mapped : MapsTo (along (u.fiber x)) (DelignePairs.mark (fiberMap A.p x A.i))
    (DelignePairs.mark (fiberMap B.p x B.i)) := by
  intro y hy
  apply (fiber_mem ..).mpr
  rw [apply]
  exact u.respects ((fiber_mem ..).mp hy)
theorem computes : u.arrow.pair x=DeligneMarked.arrow (u.fiber x) (u.mapped x) := by
  apply Cycles.Transport.pair_ext
  ext y
  apply (fiberHomeo B.p x).injective
  change fiberHomeo B.p x ((fiberHomeo B.p x).symm _)=fiberHomeo B.p x (along (u.fiber x) y)
  erw [Homeomorph.apply_symm_apply]
  exact Subtype.ext (u.apply x y).symm

instance [IsFinite u.f.left] : IsFinite (u.fiber x).left := by
  have : IsFinite ((u.fiber x).left≫(inclusion B.p x).left) := by
    rw [←Over.comp_left,u.square,Over.comp_left];infer_instance
  exact IsFinite.of_comp _ (inclusion B.p x).left
end Map
end SharpPeriods.DeligneArrows


end

/-! ## Unique lifting and equality of boundary preimages on fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneArrows
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap
variable {A B:Family K}

namespace Map
variable (u:Map A B) (x:K→ₐ[ℂ]ℂ)
abbrev point : A.top x⟶B.top x := u.fiber (specMap x)
abbrev equal := marks A=along u.f ⁻¹' marks B
abbrev unique := DeligneExceptional.Unique u.f (marks B)
omit [Algebra.FiniteType ℂ K]
theorem marking (a:u.equal) : A.mark x=DeligneExceptional.pre (u.point x) (B.mark x) := by
  ext y
  have b := fiber_mem A.p (specMap x) A.i y
  have c := fiber_mem B.p (specMap x) B.i (along (u.point x) y)
  change y∈A.mark x ↔ along (inclusion A.p (specMap x)) y∈marks A at b
  rw [a] at b
  rw [Map.apply] at c
  exact b.trans c.symm

theorem outside (a:u.unique) : DeligneExceptional.Unique (u.point x) (B.mark x) := by
  let s := specMap x
  intro y hy
  have b : along (inclusion B.p s) y∉marks B := (fiber_mem B.p s B.i y).not.mp hy
  obtain ⟨v,hv,h⟩ := a _ b
  change along u.f v=along (inclusion B.p s) y at hv
  have r : v∈range (along (inclusion A.p s)) := by
    rw [fiber_range]
    change along A.p v=s
    rw [←u.base,hv]
    exact (fiber_range B.p s).subset (mem_range_self y)
  obtain ⟨w,rfl⟩ := r
  refine ⟨w,along_inj (inclusion B.p s) ((u.apply s w).trans hv),fun z hz => ?_⟩
  apply along_inj (inclusion A.p s)
  exact h _ ((u.apply s z).symm.trans (congrArg (along (inclusion B.p s)) hz))
end Map

end SharpPeriods.DeligneArrows


end

/-! ## Enlargement of a closed marking -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneArrows
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap
variable {A B:Family K}

variable (A) {Z:Space} (j:Z⟶A.X) [IsClosedImmersion j.left]
abbrev replace : Family K := {A with Y:=Z,i:=j,closed:=inferInstance}
variable (u:marks A⊆range (along j))
def enlarge : Map A (replace A j) where
  f := 𝟙 A.X
  commutes := Category.id_comp A.p
  respects y t := by change y≫𝟙 _∈range _;rw [Category.comp_id];exact u t
variable (x:K→ₐ[ℂ]ℂ)
omit [Algebra.FiniteType ℂ K]
theorem unchanged : (enlarge A j u).point x=𝟙 (A.top x) := by
  apply Over.OverMorphism.ext
  apply (cancel_mono (inclusion A.p (specMap x)).left).mp
  exact congrArg (fun g:A.top x⟶A.X => g.left)
    ((enlarge A j u).square (specMap x) |>.trans ((Category.comp_id _).trans (Category.id_comp _).symm))
include u in
theorem inside : A.mark x⊆(replace A j).mark x := by
  intro y hy
  exact (fiber_mem A.p (specMap x) j y).mpr (u ((fiber_mem ..).mp hy))
theorem enlarged : (enlarge A j u).arrow.pair (specMap x)=DeligneExceptional.enlarge (inside A j u x) := by
  rw [Map.computes]
  apply Cycles.Transport.pair_ext
  ext y
  change along ((enlarge A j u).point x) y=y
  rw [unchanged]
  exact Category.comp_id y

structure Claims : Prop where
  fibers : ∀{K:Type} [CommRing K] [Algebra ℂ K] {A B:Family K} (f:Map A B) (x:K→ₐ[ℂ]ℂ),
    f.arrow.pair (specMap x)=DeligneMarked.arrow (f.point x) (f.mapped _) ∧
    (f.equal → A.mark x=DeligneExceptional.pre (f.point x) (B.mark x)) ∧
    (f.unique → DeligneExceptional.Unique (f.point x) (B.mark x))
theorem verified : Claims := ⟨fun f x => ⟨f.computes _,f.marking x,f.outside x⟩⟩
end SharpPeriods.DeligneArrows
