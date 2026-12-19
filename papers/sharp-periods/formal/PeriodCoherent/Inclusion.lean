module

public import PeriodCoherent.Restrictions

@[expose] public section

/-!
# The unaugmented complex as the subcomplex with zero augmentation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul MvPolynomial

namespace Pieces

variable {ι A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [Module (Poly ι A) M] [IsScalarTower A (Poly ι A) M] [LinearOrder ι]
  (W : Pieces ι A M) (c : ℤ)

def embed : W.OpenRow c →ₗ[A] Cochains M (vars ι A) where
  toFun x S := (extendFace (V := fun T => W.localPiece c T) x S).val
  map_add' x y := by
    funext S
    simp only [Pi.add_apply,extendFace]
    split <;> simp
  map_smul' r x := by
    funext S
    simp only [Pi.smul_apply,extendFace,RingHom.id_apply]
    split <;> simp

theorem embed_at (x : W.OpenRow c) (S : Face ι) : W.embed c x S.val = (x S).val :=
  congrArg Subtype.val (extendFace_apply (V := fun T => W.localPiece c T) x S)

theorem embed_zero (x : W.OpenRow c) : W.embed c x ∅ = 0 := by simp [embed,extendFace]

theorem embed_inj : Function.Injective (W.embed c) := by
  intro x y h
  funext S
  apply Subtype.ext
  rw [← W.embed_at c x S,← W.embed_at c y S,h]

theorem embed_mem (x : W.OpenRow c) : W.embed c x ∈ W.sections c :=
  (W.mem_sec c _).mpr fun S => (extendFace (V := fun T => W.localPiece c T) x S).prop

def drop (x : Cochains M (vars ι A)) (hx : x ∈ W.sections c) : W.OpenRow c :=
  fun S => ⟨x S.val,hx _ (Set.mem_univ _)⟩

variable [Fintype ι]

theorem embed_boundary (x : W.OpenRow c) : W.embed c (W.cech c x) =
    boundary M (vars ι A) (W.embed c x) := by
  funext S
  by_cases h : S = ∅
  · subst S
    rw [embed_zero]
    rfl
  let U : Face ι := ⟨S,h⟩
  change W.embed c (W.cech c x) U.val = _
  rw [embed_at]
  have he := diagram_apply (V := fun T => W.localPiece c T)
    (fun h => (W.res c h).toAddMonoidHom) (W.res_comp c) x U
  change W.cech c x U = _ at he
  rw [he]
  change (W.localPiece c S).subtype (∑ i ∈ S, sign S i • W.res c (erase_subset i S)
    (extendFace (V := fun T => W.localPiece c T) x (S.erase i))) = _
  simp only [map_sum,map_zsmul]
  rfl

end Pieces

end SharpPeriods.Coherent
