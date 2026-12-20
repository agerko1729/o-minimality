module

public import PeriodSchmidCoordinates.Centered

@[expose] public section

/-!
# Symmetry of the ranks of opposite monodromy grades
-/

noncomputable section

namespace SharpPeriods.SchmidCoordinates

open Set Function Module Matrix
open Exponential (Mat)
open Hodge (Vec)
open SchmidScale (weight)
open scoped Classical
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V] {r : ℕ}
  {L U : Submodule ℂ V} {M : ℤ → Submodule ℂ V}


open SchmidScale (space head)
variable {N : Mat r} {d : Fin r → ℤ}

theorem difference (k : ℤ) (v : Vec r) (h : v∈weight d k) :
    v-head d k *ᵥ v∈weight d (k-1) := by
  have a := SchmidScale.homogeneous d k v
  apply (SchmidScale.lower d k _ ((weight d k).sub_mem h (SchmidScale.nested _ _ a))).mp
  rw [mulVec_sub,SchmidScale.retraction d k _ a,sub_self]

namespace Lefschetz
variable (h : Lefschetz N d)
include h

theorem move (j : ℕ) {k : ℤ} {v : Vec r} (t : v∈weight d k) :
    N^j *ᵥ v∈weight d (k-2*j) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ',← mulVec_mulVec,show k-2*(↑(j+1):ℤ)=k-2*j-2 by omega]
    exact SchmidScale.moves d N h.drops ih

theorem symmetry_nat (j : ℕ) : finrank ℂ (space d j)=finrank ℂ (space d (-(j:ℤ))) := by
  let m := -(j:ℤ)
  let f : space d j →ₗ[ℂ] space d m :=
    (((head d m).mulVecLin.codRestrict _ (SchmidScale.homogeneous d m)).comp
      (N^j).mulVecLin).domRestrict (space d j)
  have x : Injective f := by
    refine LinearMap.ker_eq_bot.mp (bot_unique fun v t => ?_)
    have hv := SchmidScale.nested d j v.property
    have a := h.move j hv
    rw [show (j:ℤ)-2*j=m by unfold m;omega] at a
    have b := (SchmidScale.lower d m _ a).mp (congrArg Subtype.val t)
    have c := (SchmidScale.lower d j v.val hv).mpr (h.injective j _ hv b)
    rw [SchmidScale.retraction d j _ v.property] at c
    exact Subtype.ext c
  have y : Surjective f := by
    intro v
    obtain ⟨w,t,e⟩ := h.surjective j _ (SchmidScale.nested d m v.property)
    let x := head d j *ᵥ w
    have a := h.move j (difference j w t)
    rw [show (j:ℤ)-1-2*j=m-1 by unfold m;omega,mulVec_sub] at a
    have b : N^j *ᵥ x-v.val∈weight d (m-1) := by
      convert (weight d (m-1)).sub_mem e a using 1
      unfold x
      abel
    have c := (SchmidScale.lower d m _ (SchmidScale.increasing d (by omega : m-1≤m) b)).mpr b
    rw [mulVec_sub,SchmidScale.retraction d m _ v.property,sub_eq_zero] at c
    exact ⟨⟨x,SchmidScale.homogeneous d j w⟩,Subtype.ext c⟩
  exact (LinearEquiv.ofBijective f ⟨x,y⟩).finrank_eq

theorem symmetry (k : ℤ) : finrank ℂ (space d k)=finrank ℂ (space d (-k)) := by
  obtain ⟨j,rfl|rfl⟩ := Int.eq_nat_or_neg k
  · exact h.symmetry_nat j
  rw [neg_neg]
  exact (h.symmetry_nat j).symm
end Lefschetz


end SharpPeriods.SchmidCoordinates
