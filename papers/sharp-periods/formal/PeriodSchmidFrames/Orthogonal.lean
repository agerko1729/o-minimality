module

public import PeriodSchmidFrames.Deck
public import PeriodMixedStrictness.Pure

@[expose] public section

/-!
# Orthogonality identifies the conjugate filtration with the projection kernels
-/

noncomputable section

namespace SharpPeriods.SchmidFrames

open Set Function Matrix Filter
open Exponential (Mat)
open Hodge (Vec upper CoverFrame)
open scoped Classical ComplexOrder Matrix.Norms.Operator Topology
set_option autoImplicit false

variable {X : Type*} {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {R : ℕ} {M : Mat R} (Y : CoverFrame V M)


theorem skew_tail {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (D : Hodge.Decomposition.Pure V n) (j : ℕ) {x y : V}
    (a : x∈D.tail j) (b : y∈MixedStrictness.head D j) : D.Q x y=0 := by
  have H (i : Fin (n+1)) (t : j ≤ i.val) (v : V) (w : v∈D.H i) : D.Q v y=0 := by
    have h : MixedStrictness.head D j≤(D.Q v).ker := by
      refine iSup_le fun k => iSup_le fun hk z hz => ?_
      exact D.orthogonal i k (by rintro rfl;omega) v w z hz
    exact h b
  have q : D.tail j≤(D.Q y).ker := by
    refine iSup_le fun i => iSup_le fun k v w => ?_
    change D.Q y v=0
    rw [← D.herm,H i k v w,star_zero]
  rw [← D.herm,show D.Q y x=0 from q a,star_zero]
variable [TopologicalSpace X] {A : Hodge.Germs V} {test : (ℂ → X) → ℂ → Prop} {l r : ℕ}
  (F : Hodge.Variation A test l) (i : Fin l) {L U : Submodule ℂ (Vec R)} (B : SchmidCoordinates.Frame L U r)

namespace Moving
variable {Y F i} (h : Moving Y F i (L := L) (U := U)) {z : ℂ}

theorem kernel (hz : z∈upper) (j : ℕ) (t : j≤F.depth i+1) (v : Vec r)
    (a : ∀ w,lift Y B z w∈(F.fibre _).step i j →
      (F.fibre _).form i (lift Y B z w) (lift Y B z v)=0) : h.P B j z *ᵥ v=0 := by
  have p := h.polarized B hz
  have s (w : Vec r) : Hodge.gram (h.Q B) (h.P B j z *ᵥ w) v=0 := by
    rw [h.inner_eq B hz]
    apply a _ ((h.space B hz t _).mp ?_)
    rw [mulVec_mulVec,p.nested j j le_rfl t]
  have q : h.Q B *ᵥ (h.P B j z *ᵥ v)=0 := by
    funext k
    have f := s (star (Pi.single k 1))
    rw [Hodge.gram,star_mulVec,star_star,← dotProduct_mulVec,mulVec_mulVec,
      show (h.P B j z)ᴴ*h.Q B=_ from p.orth j t,← mulVec_mulVec] at f
    simpa using f
  exact mulVec_injective_of_isUnit (h.pure B).unit (q.trans (mulVec_zero _).symm)
end Moving


end SharpPeriods.SchmidFrames
