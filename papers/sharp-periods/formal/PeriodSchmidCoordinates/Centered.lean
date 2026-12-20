module

public import PeriodSchmidCoordinates.Lefschetz

@[expose] public section

/-!
# Identification with the canonical centered monodromy filtration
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


open RelativeMonodromy

theorem pure {A : End ℂ V} (m : Monotone M) (lo : ∃ k,M k=⊥) (hi : ∃ k,M k=⊤)
    (e : ∀ k,MapsTo A (M k) (M (k-2)))
    (x : ∀ (j : ℕ) v,v∈M j → (A^j) v∈M (-(j:ℤ)-1) → v∈M (j-1))
    (y : ∀ (j : ℕ) v,v∈M (-(j:ℤ)) → ∃ w∈M j,(A^j) w-v∈M (-(j:ℤ)-1)) :
    Relative A (oneStep V) (fun _ : Fin 1 => 0) M := by
  refine ⟨m,lo,hi,?_,e,?_,?_⟩
  · intro i
    fin_cases i
    · intro v h
      change v=0 at h
      change A v=0
      rw [h,map_zero]
    exact fun _ _ => trivial
  · intro i
    fin_cases i
    simpa [upper,lower,oneStep] using x
  intro i
  fin_cases i
  simpa [upper,lower,oneStep] using y

theorem canonical {A : End ℂ V} (s : IsNilpotent A) :
    Relative A (oneStep V) (fun _ : Fin 1 => 0) (centered A) := by
  obtain ⟨n,h⟩ := s
  refine pure (increasing A) ⟨_,low A h⟩ ⟨_,high A h⟩ ?_ (fun j _ _ => reflects A j) ?_
  · intro k v t
    have u := moves A k 1
    simp only [pow_one,Nat.cast_one,mul_one] at u
    exact u ⟨v,t,rfl⟩
  intro j v t
  have b := onto A j j le_rfl
  rw [show (j:ℤ)-2*j= -j by omega] at b
  obtain ⟨w,p,q⟩ := b.ge t
  exact ⟨w,p,by rw [q,sub_self];exact Submodule.zero_mem _⟩

variable {N : Mat r} {d : Fin r → ℤ}

theorem Lefschetz.relative (h : Lefschetz N d) :
    Relative N.mulVecLin (oneStep (Vec r)) (fun _ : Fin 1 => 0) (weight d) := by
  refine pure (SchmidScale.increasing d) (SchmidScale.ends d).1 (SchmidScale.ends d).2
    (fun _ _ v => SchmidScale.moves d N h.drops v) ?_ ?_
  · simpa only [mulVec_power] using h.injective
  simpa only [mulVec_power] using h.surjective

theorem Lefschetz.canonical (h : Lefschetz N d) (s : IsNilpotent N) :
    weight d=centered N.mulVecLin := by
  obtain ⟨j,hj⟩ := s
  have t : N.mulVecLin^j=0 := by
    apply LinearMap.ext
    intro v
    rw [mulVec_power,hj,zero_mulVec,LinearMap.zero_apply]
  exact unique h.relative (SchmidCoordinates.canonical ⟨j,t⟩) rfl rfl monotone_const


end SharpPeriods.SchmidCoordinates
