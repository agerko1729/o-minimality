module

public import PeriodAlgebraicBundle.Atlas
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.AlgebraicGeometry.Stalk

@[expose] public section

/-! # The actual stalk of a sheaf of modules -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Stalk
open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry Schemes

variable {X : Scheme.{0}} (M : X.Modules) (x : X)

abbrev ring := X.presheaf.stalk x
abbrev space := M.presheaf.stalk x

instance : Module (ring x) (space M x) :=
  let Q : PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat) := M.val
  Q.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier x

abbrev germ {U : X.Opens} (hx : x ∈ U) : Γ(M,U) →+ space M x := (M.presheaf.germ U x hx).hom
abbrev scalar {U : X.Opens} (hx : x ∈ U) : Γ(X,U) →+* ring x := (X.presheaf.germ U x hx).hom
abbrev cut {U V : X.Opens} (h : V ≤ U) : Γ(M,U) →+ Γ(M,V) := (M.presheaf.map (homOfLE h).op).hom

theorem germ_cut {U V : X.Opens} (h : V ≤ U) (hx : x ∈ V) (a : Γ(M,U)) :
    germ M x hx (cut M h a) = germ M x (h hx) a :=
  ConcreteCategory.congr_hom (M.presheaf.germ_res (homOfLE h) x hx) a

theorem germ_smul {U : X.Opens} (hx : x ∈ U) (r : Γ(X,U)) (a : Γ(M,U)) :
    germ M x hx (r • a) = scalar x hx r • germ M x hx a :=
  PresheafOfModules.germ_smul (R := X.presheaf) M.val x U hx r a

section Character

variable {Y : Schemes.Space} (p : Schemes.Point Y)
def char : ring (Schemes.origin p) →+* ℂ := (Scheme.stalkClosedPointTo p.left).hom

set_option backward.isDefEq.respectTransparency false in
theorem char_germ (U : Op Y) (hx : p ∈ Op.locus U) (a : Op.ring U) :
    char p (scalar (Schemes.origin p) hx a) = Op.value U a p := by
  have hU : IsAffineOpen U.val := U.property
  have e : Y.left.presheaf.germ U.val (Schemes.origin p) hx ≫ Scheme.stalkClosedPointTo p.left =
      CommRingCat.ofHom (Op.char U hx).toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono hU.fromSpec).mp
    have h := Scheme.Spec_stalkClosedPointTo_fromSpecStalk p.left
    rw [Spec.map_comp,Category.assoc]
    change Spec.map _ ≫ hU.fromSpecStalk hx = _
    rw [hU.fromSpecStalk_eq_fromSpecStalk]
    exact h.trans (congrArg (fun y : Schemes.Point Y => y.left) (Op.point_char U hx)).symm
  exact (ConcreteCategory.congr_hom e a).trans (Op.value_eq U a hx).symm

end Character

end SharpPeriods.AlgebraicBundle.Stalk


end

/-! ## Sections representing a finite family of stalk elements -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Stalk
open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry Schemes

variable {X : Scheme.{0}} (M : X.Modules) (x : X) {U V : X.Opens}

abbrev cutRing (h : V ≤ U) : Γ(X,U) →+* Γ(X,V) := (X.presheaf.map (homOfLE h).op).hom

theorem scalar_cut (h : V ≤ U) (hx : x ∈ V) (a : Γ(X,U)) :
    scalar x hx (cutRing h a) = scalar x (h hx) a :=
  ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE h) x hx) a

theorem representative (hx : x ∈ U) (w : space M x) :
    ∃ V : X.Opens, ∃ (_ : V ≤ U) (h : x ∈ V) (a : Γ(M,V)), germ M x h a = w := by
  obtain ⟨V,h,a,e⟩ := M.presheaf.exists_germ_eq w
  exact ⟨U ⊓ V,inf_le_left,⟨hx,h⟩,cut M inf_le_right a,(germ_cut M x _ _ _).trans e⟩

theorem null (hx : x ∈ U) {a : Γ(M,U)} (ha : germ M x hx a = 0) :
    ∃ V : X.Opens, ∃ (h : V ≤ U), x ∈ V ∧ cut M h a = 0 := by
  obtain ⟨V,hv,i,j,h⟩ := M.presheaf.germ_eq x hx hx a 0 (ha.trans (map_zero _).symm)
  refine ⟨V,leOfHom i,hv,?_⟩
  exact h.trans (map_zero _)

theorem coefficients (hx : x ∈ U) {ι : Type} [Fintype ι] (a : ι → ring x) :
    ∃ V : X.Opens, ∃ (_ : V ≤ U) (h : x ∈ V) (b : ι → Γ(X,V)), ∀ i, scalar x h (b i) = a i := by
  choose V hv c e using fun i => X.presheaf.exists_germ_eq (a i)
  let W := U ⊓ ⨅ i,V i
  have hw : x ∈ W := by
    refine ⟨hx,?_⟩
    change x ∈ (↑(⨅ i,V i) : Set X)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact mem_iInter.mpr hv
  have h (i) : W ≤ V i := inf_le_right.trans (iInf_le _ i)
  exact ⟨W,inf_le_left,hw,fun i => cutRing (h i) (c i),fun i => (scalar_cut _ _ _ _).trans (e i)⟩

end SharpPeriods.AlgebraicBundle.Stalk


end

/-! ## Bases of module stalks induced by local frames -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Stalk
open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry Schemes

variable {X : Scheme.{0}} {M : X.Modules} {U V : X.Opens}
    (E : Frame.Basis M U) (x : X) (hx : x ∈ U)

def gen (i : Fin E.r) : space M x := germ M x hx (E.frame le_rfl i)

theorem cut_gen (h : V ≤ U) (hv : x ∈ V) (i : Fin E.r) :
    germ M x hv (E.frame h i) = gen E x hx i := by
  rw [← E.res le_rfl h i]
  exact germ_cut M x h hv _

theorem linear (h : V ≤ U) (hv : x ∈ V) (a : Fin E.r → Γ(X,V)) :
    germ M x hv (∑ i, a i • E.frame h i) = ∑ i, scalar x hv (a i) • gen E x hx i := by
  simp only [map_sum,germ_smul,cut_gen E x hx h hv]

theorem spans : ⊤ ≤ Submodule.span (ring x) (range (gen E x hx)) := by
  intro w _
  obtain ⟨V,h,hv,a,rfl⟩ := representative M x hx w
  rw [← (E.frame h).sum_repr a,linear E x hx]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i)))

theorem independent : LinearIndependent (ring x) (gen E x hx) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  obtain ⟨V,h,hv,b,hb⟩ := coefficients x hx a
  have hz : germ M x hv (∑ j, b j • E.frame h j) = 0 := by
    rw [linear E x hx]
    simp only [hb,ha]
  obtain ⟨W,k,hw,he⟩ := null M x hv hz
  have hs (j) : cut M k (b j • E.frame h j) = cutRing k (b j) • E.frame (k.trans h) j := by
    exact (M.map_smul (homOfLE k) _ _).trans (congrArg (cutRing k (b j) • ·) (E.res h k j))
  simp only [map_sum,hs] at he
  have hi := Fintype.linearIndependent_iff.mp (E.frame (k.trans h)).linearIndependent _ he i
  rw [← hb,← scalar_cut x k hw,hi,map_zero]

def basis : Module.Basis (Fin E.r) (ring x) (space M x) :=
  Module.Basis.mk (independent E x hx) (spans E x hx)

theorem basis_eq (i : Fin E.r) : basis E x hx i = germ M x hx (E.frame le_rfl i) :=
  Module.Basis.mk_apply _ _ _

end SharpPeriods.AlgebraicBundle.Stalk


end

/-! ## The complex dual of the stalk -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle
open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} (M : X.left.Modules) (x : Schemes.Point X)

/-- Linear functionals at a complex point act on the module stalk through
the ring map to the residue field induced by that point. -/
abbrev Dual := Stalk.space M (Schemes.origin x) →ₛₗ[Stalk.char x] ℂ

namespace Dual

variable {M x} (β : Dual M x) {O : X.left.Opens}

def eval (s : Γ(M,O)) : ℂ :=
  if h : Schemes.origin x ∈ O then β (Stalk.germ M _ h s) else 0

theorem eq_germ (s : Γ(M,O)) (hx : Schemes.origin x ∈ O) :
    eval β s = β (Stalk.germ M _ hx s) := dite_eq_left _

theorem restrict {V : X.left.Opens} (h : V ≤ O) (hv : Schemes.origin x ∈ V) (s : Γ(M,O)) :
    eval β (Stalk.cut M h s) = eval β s := by
  rw [eq_germ _ _ hv,eq_germ _ _ (h hv),Stalk.germ_cut]

variable (U : Op X) (hx : x ∈ Op.locus U)

include hx in
theorem linear {ι : Type} [Fintype ι] (a : ι → Op.ring U) (w : ι → Op.sections U M) :
    eval β (∑ i, a i • w i) = ∑ i, Op.value U (a i) x * eval β (w i) := by
  have h : Schemes.origin x ∈ U.val := hx
  simp only [eq_germ _ _ h,map_sum,Stalk.germ_smul,map_smulₛₗ,smul_eq_mul,Stalk.char_germ x U hx]

variable (E : Frame.Basis M U.val)

def vec := fun i => eval β (E.frame le_rfl i)

include hx in
theorem coordinates (s : Op.sections U M) :
    eval β s = ∑ i, Op.value U ((E.frame le_rfl).repr s i) x * vec β U E i := by
  calc
    _ = eval β (∑ i, (E.frame le_rfl).repr s i • E.frame le_rfl i) := by rw [Module.Basis.sum_repr]
    _ = _ := linear β U hx _ _

def extend (v : Fin E.r → ℂ) : Dual M x :=
  letI := (Stalk.char x).toAlgebra
  let b := Stalk.basis E (Schemes.origin x) hx
  let f := b.constr ℤ v
  { toFun := f, map_add' := f.map_add, map_smul' := f.map_smul }

theorem vec_extend (v : Fin E.r → ℂ) : vec (extend U hx E v) U E = v := by
  funext i
  unfold vec
  rw [eq_germ _ _ hx,← Stalk.basis_eq E (Schemes.origin x) hx i]
  let _ := (Stalk.char x).toAlgebra
  exact (Stalk.basis E (Schemes.origin x) hx).constr_basis ℤ v i

include hx in
theorem injective : Injective (fun w : Dual M x => vec w U E) := by
  intro a b h
  apply (Stalk.basis E (Schemes.origin x) hx).ext
  intro i
  rw [Stalk.basis_eq E (Schemes.origin x) hx,← eq_germ a _ hx,← eq_germ b _ hx]
  exact congrFun h i

def equiv : Dual M x ≃ (Fin E.r → ℂ) where
  toFun w := vec w U E
  invFun := extend U hx E
  left_inv w := injective U hx E (vec_extend U hx E (vec w U E))
  right_inv := vec_extend U hx E

end Dual

end SharpPeriods.AlgebraicBundle
