module

public import PeriodDescent.Generic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

/-!
# Splitting the restriction of scalars by all conjugate maps
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open Descent

variable {K F L M J : Type} [Field K] [Field F] [Field L]
  [Algebra K F] [Algebra K L] [Module.Finite K F]
  [AddCommGroup M] [Module K M] [Module F M] [IsScalarTower K F M]
  [Fintype J] {m r : ℕ}
  (V : Basis K M m) (W : Basis F M r) (f : J → F →ₐ[K] L)

def conjugates : Row L m →ₗ[L] J → Row L r where
  toFun x j b := ∑ a, x a * f j (rows V W a b)
  map_add' x y := by ext j b; simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by ext j b; simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum,RingHom.id_apply]

theorem separating (hf : Function.Injective f) (hd : Fintype.card J = Module.finrank K F) :
    Submodule.span L (Set.range fun j => (f j).toLinearMap) = ⊤ := by
  have : Nonempty J := Fintype.card_pos_iff.mp (hd.symm ▸ Module.finrank_pos)
  refine ((linearIndependent_algHom_toLinearMap K F L).comp _ hf).span_eq_top_of_card_eq_finrank ?_
  rwa [Module.finrank_linearMap_self]

/-- A ground-field coordinate of a lifted module vector. -/
def coordinate (i : Fin m) (b : Fin r) : F →ₗ[K] L where
  toFun y := algebraMap K L (V (y • vec W b) i)
  map_add' x y := by rw [add_smul,map_add,Pi.add_apply,map_add]
  map_smul' c x := by
    rw [smul_assoc,map_smul,Pi.smul_apply,smul_eq_mul,map_mul,RingHom.id_apply,Algebra.smul_def]

omit [Module.Finite K F] in
theorem coordinates (i a : Fin m) :
    ∑ b, coordinate (L := L) V W i b (rows V W a b) = if i = a then 1 else 0 := by
  change (∑ b, algebraMap K L (V (W (vec V a) b • vec W b) i)) = _
  rw [← map_sum,← Finset.sum_apply,← map_sum,← expand,vec,V.apply_symm_apply]
  by_cases h : i = a <;> simp [h]

/-- All conjugates together detect every row, even in a ground-field
basis unrelated to the frame over the extension. -/
theorem conjugates_kernel (hf : Function.Injective f) (hd : Fintype.card J = Module.finrank K F) :
    (conjugates V W f).ker = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  have zero (b : Fin r) (v : F →ₗ[K] L) : (∑ a, x a * v (rows V W a b)) = 0 := by
    let h : (F →ₗ[K] L) →ₗ[L] L :=
      { toFun v := ∑ a, x a * v (rows V W a b)
        map_add' v w := by simp only [LinearMap.add_apply,mul_add,Finset.sum_add_distrib]
        map_smul' c v := by
          simp only [LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
          exact Finset.sum_congr rfl fun _ _ => mul_left_comm .. }
    have he : h = 0 := LinearMap.ext_on_range (separating f hf hd)
      (fun j => congrFun (congrFun hx j) b)
    exact DFunLike.congr_fun he v
  change x = 0
  funext i
  have h : ∑ b, ∑ a, x a * coordinate (L := L) V W i b (rows V W a b) = 0 :=
    Finset.sum_eq_zero fun b _ => zero b _
  rw [Finset.sum_comm] at h
  simp only [← Finset.mul_sum,coordinates,mul_ite,mul_one,mul_zero] at h
  simpa using h

theorem recovery (hf : Function.Injective f) (hd : Fintype.card J = Module.finrank K F) :
    ∃ v : (J → Row L r) →ₗ[L] Row L m, ∀ x, v (conjugates V W f x) = x := by
  obtain ⟨v,hv⟩ := (conjugates V W f).exists_leftInverse_of_injective (conjugates_kernel V W f hf hd)
  exact ⟨v,DFunLike.congr_fun hv⟩

end SharpPeriods.CurveTest
