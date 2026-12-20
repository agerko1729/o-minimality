module

public import PeriodMonodromyHom.Trace

@[expose] public section

/-!
# Orthogonality equations for a subspace in polarized coordinates
-/

noncomputable section

namespace SharpPeriods.MonodromyHom

open Set Function Module
open scoped Classical
set_option autoImplicit false
variable {V U E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup E] [Module ℂ E]

open Matrix
open Hodge (Vec gram)
open Exponential (Mat)
open scoped ComplexOrder
variable {r n : ℕ} {Q : Mat r} {P : ℕ → Mat r} {A : Submodule ℂ (Vec r)}
def linear (Q : Mat r) (v : Vec r) : Vec r →ₗ[ℂ] ℂ where
  toFun := gram Q v
  map_add' _ _ := by simp only [gram,mulVec_add,dotProduct_add]
  map_smul' _ _ := by simp only [gram,mulVec_smul,dotProduct_smul,RingHom.id_apply]

def test (Q : Mat r) (w : Vec r) : Vec r →ₗ[ℂ] ℂ where
  toFun v := star (gram Q v w)
  map_add' _ _ := by simp only [gram,star_add,add_dotProduct]
  map_smul' _ _ := by simp only [gram,star_smul,smul_dotProduct,star_star,RingHom.id_apply]

def tests (Q : Mat r) (A : Submodule ℂ (Vec r)) := LinearMap.pi fun i => test Q (finBasis ℂ A i).val
theorem kills (v : Vec r) : v∈(tests Q A).ker ↔ ∀w∈A,gram Q v w=0 := by
  let e := finBasis ℂ A
  constructor
  · intro j w h
    have t : (linear Q v).comp A.subtype=0 := by
      apply e.ext
      intro i
      exact star_eq_zero.mp (congrFun j i)
    exact LinearMap.congr_fun t ⟨w,h⟩
  intro j
  change tests Q A v=0
  ext i
  exact star_eq_zero.mpr (j _ (e i).prop)

theorem gram_iso {M : Mat r} (h : Mᴴ*Q*M=Q) (x y : Vec r) :
    gram Q (M *ᵥ x) (M *ᵥ y)=gram Q x y := by
  unfold gram
  rw [star_mulVec,←dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,h]


end SharpPeriods.MonodromyHom
