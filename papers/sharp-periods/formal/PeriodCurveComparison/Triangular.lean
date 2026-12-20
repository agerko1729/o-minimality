module

public import PeriodCurveComparison.Dual
public import PeriodCurveComparison.Block

@[expose] public section

/-!
# Global nilpotence for the augmented differential system
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

open Horizontal.Principal Descent SharpPeriods.Lattice
variable {s : Finset ℂ} {r : ℕ}
open Matrix
variable (Y : Matrix (Fin r) (Fin r) L)

variable (v : Fin r → L)

def sequence : Mixed.Sequence (Mixed.unit commute) (connection (block Y v)) (connection (-Yᵀ)) where
  left :=
    { map := LinearMap.single L (fun _ : Fin (r+1) => L) 0
      rule := by
        intro i a
        change Pi.single 0 (ordinary.diff i a) = ordinary.vector i (Pi.single 0 a) + Pi.single 0 a ᵥ* block Y v
        ext j
        refine Fin.cases ?_ (fun j => ?_) j <;> simp [Calculus.vector,vecMul,dotProduct,block,Fin.sum_univ_succ] }
  right :=
    { map := LinearMap.pi fun j : Fin r => LinearMap.proj j.succ
      rule := by
        intro i x
        funext j
        change ordinary.diff i (x j.succ) + (x ᵥ* block Y v) j.succ =
          ordinary.diff i (x j.succ) + (Fin.tail x ᵥ* (-Yᵀ)) j
        simp [vecMul,dotProduct,block,Fin.sum_univ_succ,Fin.tail] }
  le x hx := by
    refine ⟨x 0,?_⟩
    change Pi.single 0 (x 0) = x
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · have he : x j.succ = 0 := congrFun hx j
      simp [he]

theorem block_global (h : Mixed.Global (connection Y)) : Mixed.Global (connection (block Y v)) :=
  Mixed.Global.sequence one lifts (sequence Y v) (Mixed.unit_constant commute).global (dual Y h)

theorem Represents.zero (s : Finset ℂ) : Represents s (fun _ => 0) 0 :=
  ⟨0,1,by simp,by simp⟩

theorem Represents.neg {u : ℂ → ℂ} {a : L} (h : Represents s u a) :
    Represents s (fun z => - u z) (-a) := by
  obtain ⟨p,q,h,rfl⟩ := h
  exact ⟨-p,q,fun z hz => ⟨(h z hz).1,by simp [(h z hz).2,neg_div]⟩,by
    rw [map_neg]
    exact (neg_div ..).symm⟩

theorem Nilpotent.extended {A : ℂ → Mat r} {b : ℂ → Vector r}
    (h : Nilpotent s A) (hb : Rational s b) : Nilpotent s (CurveComparison.extended A b) := by
  obtain ⟨Y,hY,hg⟩ := h
  choose v hv using fun i => (hb i).represents
  refine ⟨block Y v,fun i j => ?_,block_global Y v hg⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Represents.zero _
  refine Fin.cases ?_ (fun j => ?_) j
  · exact hv i
  · exact (hY j i).neg

end SharpPeriods.CurveComparison
