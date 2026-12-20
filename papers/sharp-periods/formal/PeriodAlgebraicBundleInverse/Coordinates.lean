module

public import PeriodAlgebraicBundleRestriction
public import PeriodAlgebraicBundleInverse.Universal

@[expose] public section

/-! # Isomorphisms of free sheaves give isomorphisms of their coordinate modules -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleInverse

open AlgebraicBundle CategoryTheory AlgebraicGeometry AlgebraicBundleRestriction
open scoped AlgebraicGeometry Schemes
open FreeConnection
namespace Parameter
variable {A : Type} [CommRing A] [Algebra ℂ A] {r n : ℕ}

local instance : Algebra ℂ (Op.ring (full A)) := (Op.chart (full A)).algebra
theorem faithful : Injective (section_ (A := A) (r := r)) := by
  intro u v h
  let e := localFrame (full A) r
  funext i
  apply (fromRing_bijective (A := A)).1
  have he := congrArg (fun y => e.repr y i) h
  change e.repr (copy _ e u) i = e.repr (copy _ e v) i at he
  rwa [copy_repr,copy_repr] at he
theorem plus (u v : Fin r → A) : section_ (u+v) = section_ u + section_ v :=
  map_add (copy (fromRing (full A)) (localFrame (full A) r)) _ _
theorem scale (a : A) (v : Fin r → A) :
    section_ (a • v) = fromRing (full A) a • section_ v :=
  copy_smul (fromRing (full A)) (localFrame (full A) r) _ _
variable (p : sheaf A r ⟶ sheaf A n)
def val (v : Fin r → A) := (sections A n (p.app ⊤ (section_ v))).choose
theorem agrees (v) : section_ (val p v) = p.app ⊤ (section_ v) :=
  (sections A n _).choose_spec
def linear : (Fin r → A) →ₗ[A] (Fin n → A) where
  toFun := val p
  map_add' u v := by
    apply faithful
    rw [plus,agrees,agrees,agrees,plus]
    exact map_add (RationalMorphism.sections p ⊤) _ _
  map_smul' a v := by
    apply faithful
    rw [RingHom.id_apply,scale,agrees,agrees,scale]
    exact map_smul (RationalMorphism.sections p ⊤) _ _
theorem inverse (q : sheaf A n ⟶ sheaf A r) (h : p ≫ q = 𝟙 _) (v) : val q (val p v)=v := by
  apply faithful
  rw [agrees,agrees]
  exact congrArg (fun b : sheaf A r ⟶ sheaf A r => b.app ⊤ (section_ v)) h
def equivalence (a : sheaf A r ≅ sheaf A n) : (Fin r → A) ≃ₗ[A] (Fin n → A) where
  __ := linear a.hom
  invFun := val a.inv
  left_inv := inverse _ _ a.hom_inv_id
  right_inv := inverse _ _ a.inv_hom_id
end Parameter

end SharpPeriods.AlgebraicBundleInverse


end

/-! ## Extension of coordinate isomorphisms along a ring homomorphism -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleInverse

namespace Change
variable {A B : Type} [CommRing A] [CommRing B] {r n : ℕ}
    (f : A →+* B) (i : (Fin r → A) ≃ₗ[A] (Fin n → A))
def transform : (Fin r → B) →ₗ[B] (Fin n → B) :=
  (Pi.basisFun B (Fin r)).constr B (fun j => f ∘ i (Pi.single j 1))
theorem column (j) : transform f i (Pi.single j 1) = f ∘ i (Pi.single j 1) := by
  rw [← Pi.basisFun_apply B _ j]
  exact Module.Basis.constr_basis _ _ _ _
theorem unit (j : Fin r) : f ∘ Pi.single j 1 = Pi.single j 1 := by
  funext k; by_cases h : k = j <;> simp [h]
theorem supplied (v : Fin r → A) : transform f i (f ∘ v) = f ∘ i v := by
  have rep {R : Type} [CommRing R] (w : Fin r → R) : w = ∑j,w j • Pi.single j 1 := by
    simpa only [Pi.basisFun_repr,Pi.basisFun_apply] using ((Pi.basisFun R (Fin r)).sum_repr w).symm
  nth_rw 1 [rep (f ∘ v)]
  have hs : i v = ∑j,v j • i (Pi.single j 1) := by
    nth_rw 1 [rep v]; simp only [map_sum,map_smul]
  rw [hs,map_sum]
  funext k
  simp only [map_smul,column,Finset.sum_apply,Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul]
theorem inverse : LeftInverse (transform f i.symm) (transform f i) := by
  have h : (transform f i.symm).comp (transform f i) = LinearMap.id := by
    apply (Pi.basisFun B (Fin r)).ext
    intro j;rw [Pi.basisFun_apply,LinearMap.comp_apply,LinearMap.id_apply,column,supplied,LinearEquiv.symm_apply_apply,unit]
  exact fun v => LinearMap.congr_fun h v
def lift : (Fin r → B) ≃ₗ[B] (Fin n → B) where
  __ := transform f i
  invFun := transform f i.symm
  left_inv := inverse f i
  right_inv := inverse f i.symm
end Change

end SharpPeriods.AlgebraicBundleInverse


end

/-! ## The transformed frame stays a basis on every smaller open -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleInverse


open AlgebraicBundle AlgebraicBundleRestriction CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry Schemes
variable {X Y : Schemes.Space} {M L : X.left.Modules} {N : Y.left.Modules}
    {f : X ⟶ Y} (p : N ⟶ forward (M := M) f) (q : N ⟶ forward (M := L) f)
    {U W : X.left.Opens} {V T : Y.left.Opens}

variable (D : Chart M) (C : Chart N) (E : (Fin C.r → D.ring) ≃ₗ[D.ring] (Fin D.r → D.ring))
    (h : U ≤ D.U.val)
def frame' : Module.Basis (Fin C.r) Γ(X.left,U) Γ(M,U) :=
  (Pi.basisFun Γ(X.left,U) (Fin C.r)).map ((Change.lift (Stalk.cutRing h) E).trans (D.basis.frame h).equivFun.symm)
theorem smaller (i : Fin C.r) :
    frame' D C E h i = Stalk.cut M h (∑j, E (Pi.single i 1) j • D.frame j) := by
  rw [frame',Module.Basis.map_apply,LinearEquiv.trans_apply,Pi.basisFun_apply,Module.Basis.equivFun_symm_apply,map_sum]
  change (∑ j, Change.transform (Stalk.cutRing h) E (Pi.single i 1) j • D.basis.frame h j) = _
  rw [Change.column]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show Stalk.cut M h _ = Stalk.cutRing h (E (Pi.single i 1) j) • Stalk.cut M h (D.frame j)
    from M.map_smul (homOfLE h) _ _,show Stalk.cut M h (D.frame j) = _ from D.basis.res le_rfl h j]
  rfl

def patch (h : D.U.val ≤ f.left ⁻¹ᵁ C.U.val)
    (hv : ∀ j, at' p h (C.frame j) = ∑i, E (Pi.single j 1) i • D.frame i) : Patch p where
  source := D.U.val
  target := C.U.val
  into := h
  section_ := C.basis
  basis := frame' D C E
  image := by intro W u i;rw [smaller,← hv,trans]

end SharpPeriods.AlgebraicBundleInverse
