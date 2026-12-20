module

public import PeriodAlgebraicBundle.Frames
public import PeriodAlgebraicBundle.Fields

@[expose] public section

/-! # Field-valued points of the algebraic stratum -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle
open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct
variable {X : Schemes.Space} {L : Type} [Field L] [Algebra ℂ L]

/-- A scheme-valued point over a field extension. -/
abbrev FieldPoint (X : Schemes.Space) (L : Type) [Field L] [Algebra ℂ L] := Schemes.affine L ⟶ X

namespace FieldPoint
variable (p : FieldPoint X L)

def center : X.left := p.left (IsLocalRing.closedPoint L)
abbrev ring := Stalk.ring p.center
def char : ring p →+* L := (Scheme.stalkClosedPointTo p.left).hom
instance : Algebra (ring p) L := p.char.toAlgebra

variable (U : Op X) (hx : p.center ∈ U.val)

def pull := (p.char.comp (Stalk.scalar p.center hx))

set_option backward.isDefEq.respectTransparency false in
theorem factors : Spec.map (CommRingCat.ofHom (p.pull U hx)) ≫ U.property.fromSpec = p.left := by
  have hu : IsAffineOpen U.val := U.property
  have eqn := Scheme.Spec_stalkClosedPointTo_fromSpecStalk p.left
  let g : Op.ring U ⟶ p.ring := X.left.presheaf.germ _ _ hx
  change Spec.map (g ≫ CommRingCat.ofHom p.char) ≫ hu.fromSpec = _
  rw [Spec.map_comp,Category.assoc]
  change Spec.map _ ≫ hu.fromSpecStalk hx = _
  rw [hu.fromSpecStalk_eq_fromSpecStalk]
  exact eqn

theorem constants : CommRingCat.ofHom (algebraMap ℂ (Op.ring U)) ≫ CommRingCat.ofHom (p.pull U hx) =
    CommRingCat.ofHom (algebraMap ℂ L) := by
  apply Spec.map_injective
  rw [Spec.map_comp,Op.maps,← Category.assoc,p.factors U hx]
  exact p.w

def onRing : Op.ring U →ₐ[ℂ] L where
  __ := p.pull U hx
  commutes' a := by
    have he := congrArg (fun f : CommRingCat.of ℂ ⟶ CommRingCat.of L => f.hom a) (constants p U hx)
    simp only [CommRingCat.hom_comp,CommRingCat.hom_ofHom,RingHom.comp_apply] at he
    exact he

theorem on_res (V : Op X) (h : V ≤ U) (hv : p.center ∈ V.val) (a : Op.ring U) :
    p.onRing V hv (Op.res U V h a) = p.onRing U hx a :=
  congrArg p.char (Stalk.scalar_cut p.center (show V.val ≤ U.val from h) hv a)

def ofMap (φ : Op.ring U →ₐ[ℂ] L) : FieldPoint X L := Schemes.specMap φ ≫ (Op.chart U).enter

theorem from_mem (φ : Op.ring U →ₐ[ℂ] L) : (ofMap U φ).center ∈ U.val := by
  have he := Schemes.Chart.support_open_eq (X := X) U.val U.property
  change (ofMap U φ).center ∈ (U.val : Set X.left)
  rw [← he]
  exact ⟨(Schemes.specMap φ).left (IsLocalRing.closedPoint L),rfl⟩

theorem on_from (φ : Op.ring U →ₐ[ℂ] L) : (ofMap U φ).onRing U (from_mem U φ) = φ := by
  have hu : IsAffineOpen U.val := U.property
  have h : CommRingCat.ofHom ((ofMap U φ).pull U (from_mem U φ)) = CommRingCat.ofHom φ.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono hu.fromSpec).mp
    exact factors _ _ _
  exact AlgHom.ext (ConcreteCategory.congr_hom h)

end FieldPoint

end SharpPeriods.AlgebraicBundle


end

/-! ## Base change of the module stalk -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.FieldPoint
open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct
variable {X : Schemes.Space} {L : Type} [Field L] [Algebra ℂ L]
    (p : FieldPoint X L) (M : X.left.Modules)

/-- Pullback of the module stalk to the given field. -/
abbrev space := L ⊗[p.ring] Stalk.space M p.center

def push (U : Op X) (hx : p.center ∈ U.val) : Op.sections U M →+ p.space M where
  toFun w := 1 ⊗ₜ[p.ring] Stalk.germ M _ hx w
  map_zero' := by rw [map_zero,TensorProduct.tmul_zero]
  map_add' a b := by rw [map_add,TensorProduct.tmul_add]

theorem push_smul (U : Op X) (hx : p.center ∈ U.val) (a : Op.ring U) (w : Op.sections U M) :
    p.push M U hx (a • w) = p.onRing U hx a • p.push M U hx w := by
  change 1 ⊗ₜ[p.ring] Stalk.germ M _ hx (a • w) = _ • (1 ⊗ₜ[p.ring] Stalk.germ M _ hx w)
  rw [Stalk.germ_smul,← TensorProduct.smul_tmul,TensorProduct.smul_tmul',Algebra.smul_def,mul_one,smul_eq_mul,mul_one]
  rfl

theorem push_cut (U V : Op X) (h : V ≤ U) (hv : p.center ∈ V.val) (a : Op.sections U M) :
    p.push M V hv (Stalk.cut M (show V.val ≤ U.val from h) a) = p.push M U (h hv) a :=
  congrArg (fun z : Stalk.space M p.center => (1 : L) ⊗ₜ[p.ring] z) (Stalk.germ_cut M p.center _ hv a)

variable {M} (C : Chart M) (hx : p.center ∈ C.U.val)

def basis : Module.Basis (Fin C.r) L (p.space M) := (Stalk.basis C.basis p.center hx).baseChange L

theorem basis_apply (i : Fin C.r) : p.basis C hx i = p.push M C.U hx (C.frame i) := by
  rw [basis,Module.Basis.baseChange_apply,Stalk.basis_eq]
  rfl

end SharpPeriods.AlgebraicBundle.FieldPoint


end

/-! ## The chain rule for arbitrary field-valued points -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Fields
variable {K S L : Type} [CommRing K] [CommRing S] [Algebra ℂ K] [Algebra ℂ S] [Field L] [Algebra ℂ L]
    {n : ℕ} (d : Fin n → Derivation ℂ K K) (c : Fin n → L) (δ : Derivation ℂ L L)

def Decomposes (g : K →ₐ[ℂ] L) := ∀ a, δ (g a) = ∑ i, c i * g (d i a)

section
variable [Algebra K L] [IsScalarTower ℂ K L]

def restrict : Derivation ℂ K L :=
  Derivation.mk' (δ.toLinearMap.comp (IsScalarTower.toAlgHom ℂ K L).toLinearMap) (fun a b => by
    change δ (algebraMap K L (a*b)) = a • δ (algebraMap K L b) + b • δ (algebraMap K L a)
    rw [map_mul,δ.leibniz,smul_eq_mul,smul_eq_mul,Algebra.smul_def,Algebra.smul_def])

def combine : Derivation ℂ K L := ∑ i, c i • (Algebra.linearMap K L).compDer (d i)

def test (a : K) : Derivation ℂ K L →ₗ[L] L where
  toFun f := f a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem combine_eq (a : K) : combine d c a = ∑ i, c i * algebraMap K L (d i a) := by
  change test a _ = _
  rw [combine,map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

end

variable (g : K →ₐ[ℂ] L) {t : Fin n → K}
theorem decompose (h : Variation.Coordinates t d) : Decomposes d (fun i => δ (g (t i))) δ g := by
  let _ := g.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq fun z => (g.commutes z).symm
  let q := fun i => δ (g (t i))
  have e : restrict (K := K) δ = combine d q := h.separates fun i => by
    rw [combine_eq]
    simp only [h.dual,apply_ite,map_zero,map_one,mul_one,mul_zero]
    simp
    rfl
  intro a
  exact (congrArg (fun D : Derivation ℂ K L => D a) e).trans (combine_eq _ _ _)

variable (f : K →ₐ[ℂ] S) (g' : S →ₐ[ℂ] L) (d' : Fin n → Derivation ℂ S S)

theorem pull (he : g'.comp f = g) (hf : RingHom.Etale f.toRingHom)
    (hd : ∀ i, FormalConnection.Related f (d i) (d' i)) (h : Decomposes d c δ g) :
    Decomposes d' c δ g' := by
  let _ := f.toRingHom.toAlgebra
  let _ : Algebra.Etale K S := RingHom.etale_algebraMap.mp hf
  let _ := g'.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ S L := IsScalarTower.of_algebraMap_eq fun z => (g'.commutes z).symm
  have eqn (a) : g' (f a) = g a := DFunLike.congr_fun he a
  have e : restrict (K := S) δ = combine d' c := Fields.determined (K := K) (fun a => by
    rw [combine_eq]
    change δ (g' (f a)) = ∑ i, c i * g' (d' i (f a))
    simp only [show ∀ i, d' i (f a) = f (d i a) from fun i => hd i a,eqn]
    exact h a)
  intro a
  exact (congrArg (fun D : Derivation ℂ S L => D a) e).trans (combine_eq _ _ _)

end SharpPeriods.AlgebraicBundle.Fields
