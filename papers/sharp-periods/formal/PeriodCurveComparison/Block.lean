module

public import PeriodCurveComparison.Atlas

@[expose] public section

/-!
# Adjoining a constant coordinate to the inhomogeneous equation
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

variable {s : Finset ℂ} {r : ℕ}
variable {U : Set ℂ} {A : ℂ → Mat r} {z : ℂ} {y : ℂ → Vector r}
variable {b : ℂ → Vector r}
open Matrix

variable {K : Type} [Field K]

def block (A : Matrix (Fin r) (Fin r) K) (b : Fin r → K) : Matrix (Fin (r+1)) (Fin (r+1)) K :=
  Fin.cons 0 (fun i => Fin.cons (b i) (fun j => -A j i))

theorem block_vec (A : Matrix (Fin r) (Fin r) K) (b y : Fin r → K) :
    block A b *ᵥ Fin.cons 1 y = Fin.cons 0 (b - y ᵥ* A) := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [block,mulVec,dotProduct]
  · simp [block,mulVec,vecMul,dotProduct,Fin.sum_univ_succ,sub_eq_add_neg,mul_comm]

def extended (A : ℂ → Mat r) (b : ℂ → Vector r) (z : ℂ) := block (A z) (b z)
def augment (y : ℂ → Vector r) (t : ℂ) : Vector (r+1) := Fin.cons 1 (y t)

theorem Hol.block (h : Hol A U) (g : DifferentiableOn ℂ b U) : Hol (extended A b) U := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · exact differentiableOn_const _
  refine Fin.cases ?_ (fun j => ?_) j
  · exact differentiableOn_pi.mp g i
  · exact (h j i).neg

theorem Solves.augment (h : Solves A U b y) : Column (extended A b) U (augment y) := by
  intro z hz
  rw [extended,CurveComparison.augment,block_vec]
  refine hasDerivAt_pi.mpr fun j => Fin.cases ?_ (fun j => ?_) j
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_pi.mp (h z hz) j

theorem column_tail {x : ℂ → Vector (r+1)} (h : Column (extended A b) U x)
    (he : ∀ z ∈ U, x z 0 = 1) : Solves A U b (fun z => Fin.tail (x z)) := by
  intro z hz
  have hx := h z hz
  rw [extended,← Fin.cons_self_tail (x z),he z hz,block_vec] at hx
  exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mp hx i.succ

theorem primitive (ho : IsOpen U) [SimplyConnectedSpace U] (h : Hol A U) (g : DifferentiableOn ℂ b U)
    (hz : z ∈ U) (v : Vector r) : ∃ y, Solves A U b y ∧ y z = v := by
  obtain ⟨x,hx,ex⟩ := column ho (h.block g) hz (Fin.cons 1 v)
  have hd (t) (ht : t ∈ U) : HasDerivAt (fun t => x t 0) 0 t := by
    have e := hasDerivAt_pi.mp (hx t ht) 0
    simpa [extended,CurveComparison.block,mulVec,dotProduct] using e
  have hc : IsPreconnected U := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have he (t) (ht : t ∈ U) : x t 0 = 1 :=
    (ho.is_const_of_deriv_eq_zero hc (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd u hu).deriv) ht hz).trans (congrFun ex 0)
  exact ⟨_,column_tail hx he,congrArg Fin.tail ex⟩

end SharpPeriods.CurveComparison
