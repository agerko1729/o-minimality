module

public import PeriodAlgebraicBundleReduced.Chart

@[expose] public section

/-! # Gluing any cofinal chartwise isomorphisms -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleReduced
open CategoryTheory AlgebraicGeometry
open AlgebraicBundle AlgebraicBundleClasses AlgebraicBundleSheet
open LocalPeriods LocalPeriods.LocalClass
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left]
    (D : GeometricPeriods.Image P) (hD : RegularSingular D.F) {V : X.left.Opens}
open AlgebraicBundleIntrinsic (presents local_ Given)
open AlgebraicBundleCovariant (sections)
def Spans := ∀ (V : X.left.Opens) x,x∈V →
  ∃(C : AlgebraicBundle.Chart D.M) (_ : Nontrivial C.ring),x∈C.U.val ∧ C.U.val≤V ∧
    ∃A:Atlas P.p P.i (AlgebraicBundleClasses.test D C),Bijective (sections D C A hD)
variable (hg : Spans D hD)
include hg in
theorem equal {z w : Section P.p P.i P.degree V}
    (h : ∀x,Schemes.origin x∈V → values z x=values w x) : z=w := by
  apply Subtype.ext
  funext y
  obtain ⟨a,ha,hu⟩ := neighborhood z y
  obtain ⟨b,hb,hv⟩ := neighborhood w y
  obtain ⟨T,hI,hT,hW,B,hb'⟩ := hg _ y.val (show y.val ∈ a.openSet ⊓ b.openSet from ⟨ha,hb⟩)
  have := hI
  obtain ⟨u,he⟩ := presents D T B z a hu (hW.trans inf_le_left)
  obtain ⟨v,hf⟩ := presents D T B w b hv (hW.trans inf_le_right)
  have eq : u=v := by
    apply hb'.1
    apply (AlgebraicBundleCovariant.same D T B hD u v).mpr
    intro x
    let t := Schemes.specMap x
    exact (LocalClass.value z he t).symm.trans ((h _ (he.choose (mem_range_self (Schemes.origin t)))).trans
      (LocalClass.value w hf t))
  subst v
  have hx : y.val ∈ (local_ D T B u).domain := (range_eq D T).superset hT
  exact (he.choose_spec _ hx).trans (hf.choose_spec _ hx).symm
include hg in
theorem injective : Injective ((realizes D hD).apply (V:=V)) := by
  intro z w h
  apply equal D hD hg
  intro x hx
  apply LinearMap.ext
  intro b
  rw [← (realizes D hD).evaluates z x hx b,← (realizes D hD).evaluates w x hx b,h]

variable (t : Γ(D.M,V))
include hg in
theorem near (y : V) : ∃W:X.left.Opens,y.val∈W ∧ W≤V ∧ ∃z : Section P.p P.i P.degree W,Given D t z := by
  obtain ⟨T,hI,hT,hV,B,hb'⟩ := hg V y.val y.prop
  have := hI
  obtain ⟨u,he'⟩ := hb'.2 (Stalk.cut D.M hV t)
  have hu := AlgebraicBundleCovariant.period D T B hD u
  rw [he'] at hu
  let a := local_ D T B u
  have he : Presents a.asSection a := ⟨le_rfl,fun _ _ => rfl⟩
  have eq : a.openSet=T.U.val := SetLike.coe_injective (range_eq D T)
  refine ⟨a.openSet,eq.symm ▸ hT,eq.symm ▸ hV,a.asSection,fun x hx b => ?_⟩
  have h : Schemes.origin x ∈ T.U.val := eq ▸ hx
  obtain ⟨w,rfl⟩ := onto D T h
  refine (DFunLike.congr_fun (LocalClass.value a.asSection he (Schemes.specMap w)) b).trans ?_
  change B.value u (Schemes.specMap w) b=_
  rw [← hu,← D.eval,(D.dual _ b).restrict hV h,D.eval]
include hg in
theorem surjective : Surjective ((realizes D hD).apply (V:=V)) := by
  intro t
  choose W hw i w hz using near D hD hg t
  let F := sourceSheaf (P := P)
  have he : F.presheaf.IsCompatible W w := by
    intro x y
    change LocalClass.restrict (w x) inf_le_left = LocalClass.restrict (w y) inf_le_right
    apply equal D hD hg
    intro a ha
    rw [restrict_value _ _ _ ha,restrict_value _ _ _ ha]
    exact LinearMap.ext fun b => (hz x a ha.1 b).trans (hz y a ha.2 b).symm
  obtain ⟨z,hu,_⟩ := F.existsUnique_gluing' W V (fun x => homOfLE (i x)) (RationalMorphism.covers W hw) w he
  let a : Section P.p P.i P.degree V := z
  refine ⟨a,AlgebraicBundleClasses.unique D a ((realizes D hD).evaluates a) ?_⟩
  intro x hx b
  let y : V := ⟨Schemes.origin x,hx⟩
  have h : LocalClass.restrict a (i y)=w y := hu y
  rw [← restrict_value a (i y) x (hw y),h,hz y x (hw y)]

end SharpPeriods.AlgebraicBundleReduced


end

/-! ## Comparison on the sheaf of intrinsic periods -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleReduced
open CategoryTheory AlgebraicGeometry LocalPeriods LocalPeriods.LocalClass AlgebraicBundle
open scoped Topology Schemes AlgebraicGeometry AffineArithmetic
variable {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
  (D : GeometricPeriods.Image P) (hr : RegularSingular D.F) {V W : S.left.Opens}
open AlgebraicBundleClasses (realizes)
variable [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left]
attribute [local instance] AlgebraicBundleIntrinsic.compact


open AlgebraicBundleSheaf
variable (hg : Spans D hr)
def equiv (V : S.left.Opens) : Γ(AlgebraicBundleSheaf.intrinsic P,V) ≃ₗ[Γ(S.left,V)] Γ(D.M,V) :=
  (read P.p P.i P.degree V).trans (LinearEquiv.ofBijective (linear D hr V) ⟨injective D hr hg,surjective D hr hg⟩)
def inverse : D.M ⟶ AlgebraicBundleSheaf.intrinsic P where
  val.app U := ModuleCat.ofHom (equiv D hr hg U.unop).symm.toLinearMap
  val.naturality {U V} i := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    let h := i.unop.le
    change (equiv D hr hg _).symm (Stalk.cut D.M h z)=Stalk.cut (AlgebraicBundleSheaf.intrinsic P) h ((equiv D hr hg _).symm z)
    apply (equiv D hr hg _).injective
    rw [LinearEquiv.apply_symm_apply]
    change _ = compare D hr _ _
    rw [AlgebraicBundleSheaf.restrict]
    exact congrArg (Stalk.cut D.M h) ((equiv D hr hg _).apply_symm_apply z).symm
def iso : AlgebraicBundleSheaf.intrinsic P ≅ D.M where
  hom := morphism D hr
  inv := inverse D hr hg
  hom_inv_id := by ext V z; exact (equiv D hr hg V).symm_apply_apply z
  inv_hom_id := by ext V z; exact (equiv D hr hg V).apply_symm_apply z

include hg in
theorem isomorphism :
    ∃!e : AlgebraicBundleSheaf.intrinsic P ≅ D.M,Matches D e.hom ∧
      AlgebraicBundleAction.Isomorphism (AlgebraicBundleAction.lift D.F) (dModule (P:=P)) e := by
  refine ⟨iso D hr hg,⟨periods D hr, (linearity D hr).2,?_⟩,fun e he => Iso.ext (unique D he.1 (periods D hr))⟩
  intro U g a
  let k := equiv D hr hg U.val
  let F := (dModule (P:=P)).affine U
  let B := (AlgebraicBundleAction.lift D.F).affine U
  change F.act g (k.symm a) = k.symm (B.act g a)
  apply k.injective
  have he : B.act g (k (k.symm a)) = k (F.act g (k.symm a)) := (linearity D hr).2 U g (k.symm a)
  rw [← he,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]


def ReducedSmooth :=
  ∀ (C : AlgebraicBundle.Chart D.M) [Nontrivial C.ring]
    (A : Atlas P.p P.i (AlgebraicBundleClasses.test D C)),Good D C A

theorem spans (h : ReducedSmooth D) : Spans D hr := by
  intro W x hx
  obtain ⟨T,hT,hW⟩ := AlgebraicBundle.shrink D.M W x hx
  have hI : Nontrivial T.ring := AlgebraicBundleClasses.nonempty D T hT
  obtain ⟨B⟩ := exists_atlas P.p P.i (AlgebraicBundleClasses.test D T)
  exact ⟨T,hI,hT,hW,B,chart D T B hr (h T B)⟩
include hr in
theorem full (h : ReducedSmooth D) : AlgebraicBundleSheaf.IsoClaim D := isomorphism D hr (spans D hr h)

end SharpPeriods.AlgebraicBundleReduced
