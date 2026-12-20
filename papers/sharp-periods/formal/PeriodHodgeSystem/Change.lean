module

public import PeriodHodgeSystem.Fibre
public import PeriodHodgeSystem.Coordinates

@[expose] public section

/-!
# Change of flat coordinates on a polarized weight quotient
-/

noncomputable section

open Set Filter Matrix Module SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.Hodge

open scoped Matrix.Norms.Operator ComplexOrder

variable {d n : ℕ} {Q T : Mat d} {P : ℕ → Mat d}

def back (T A : Mat d) := T⁻¹ * A * T

theorem back_mul (ht : IsUnit T) (A : Mat d) : T * back T A = A * T := by
  rw [back, ← mul_assoc, ← mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp ht), one_mul]

theorem back_fix (ht : IsUnit T) (A : Mat d) (v : Vec d) :
    back T A *ᵥ v = v ↔ A *ᵥ (T *ᵥ v) = T *ᵥ v := by
  rw [← (mulVec_injective_iff_isUnit.mpr ht).eq_iff, mulVec_mulVec, back_mul ht, mulVec_mulVec]

theorem Polarized.change (hp : Polarized n Q P) (ht : IsUnit T) :
    Polarized n (Tᴴ * Q * T) (fun i => back T (P i)) := by
  let A := fun i => back T (P i)
  have h (i) : T * A i = P i * T := back_mul ht _
  change Polarized _ _ A
  constructor
  · apply ht.mul_left_cancel
    rw [h, hp.first, one_mul, mul_one]
  · apply ht.mul_left_cancel
    rw [h, hp.last, zero_mul, mul_zero]
  · intro i j hij hj
    apply ht.mul_left_cancel
    rw [← mul_assoc, h, mul_assoc, h, ← mul_assoc, hp.nested i j hij hj]
  · intro i hi
    unfold Adjoint
    have he : (P i)ᴴ * Q = Q * P i := hp.orth i hi
    rw [← mul_assoc, ← mul_assoc, ← conjTranspose_mul, h, conjTranspose_mul,
      mul_assoc Tᴴ, he, ← mul_assoc, mul_assoc (Tᴴ * Q), ← h, ← mul_assoc]
  · have k := hp.pos.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr ht)
    rw [mul_assoc (Tᴴ * Q), layers_intertwine A P parity (fun i _ => h i), ← mul_assoc,
      mul_assoc Tᴴ]
    exact k

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {l : ℕ}
  {L : Filtered V l} {i : Fin l} {s t : Vec d →ₗ[ℂ] V}

def Filtered.Presentation.change (F : L.Presentation i n s) (ht : IsUnit T)
    (h : L.BasisMod i t) (he : ∀ v, t v - s (T *ᵥ v) ∈ L.W i.castSucc) :
    L.Presentation i n t where
  Q := Tᴴ * F.Q * T
  P j := back T (F.P j)
  unit := (((isUnit_conjTranspose _).mpr ht).mul F.unit).mul ht
  herm := by rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    F.herm.eq, mul_assoc]
  polarized := F.polarized.change ht
  pairing a b := by
    rw [gram_conj, F.pairing]
    exact (L.descends _ _ _ _ _ (h.mem a) (h.mem b) (he a) (he b)).symm
  space j hj v := (back_fix ht _ _).trans ((F.space _ hj _).trans (L.mem_iff i (he v) j).symm)

/-- One polarized presentation on each weight quotient suffices. -/
theorem Filtered.polarizable_of_exists {n : Fin l → ℕ}
    (h : ∀ i, ∃ (k : ℕ) (s : Vec k →ₗ[ℂ] V), L.BasisMod i s ∧ Nonempty (L.Presentation i (n i) s)) :
    L.Polarizable n := by
  intro i d t ht
  obtain ⟨k, s, hs, ⟨F⟩⟩ := h i
  have e := hs.dim ht
  subst k
  obtain ⟨T, hu, he⟩ := hs.transition ht
  exact ⟨F.change hu ht he⟩

end SharpPeriods.Hodge
