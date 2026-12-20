module

public import PeriodSchmidOrbit.Exponential

@[expose] public section

/-!
# The two conjugated gradings act in adjacent Hodge degrees
-/

noncomputable section

namespace SharpPeriods.SchmidOrbit

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}
open SchmidSplit (Grade Pieces)
open NormedSpace (exp)
variable {n : ℕ} (P : Pieces r n) {D Z : Mat r}



def Keeps (A : Mat r) (X : ℤ → Submodule ℂ (Vec r)) (q : ℤ) :=
  ∀ (p : ℤ) (v : Vec r),v∈X p → A *ᵥ v∈X (p+q)

theorem component (j : Fin n) (v : Vec r) :
    P.E j *ᵥ v∈P.top j.val ⊓ P.bottom (j.val+1) := by
  have u (i : Fin n) (t : i≠j) : P.E i *ᵥ (P.E j *ᵥ v)=0 := by
    rw [mulVec_mulVec,P.mul,ite_eq_right t,zero_mulVec]
  exact ⟨fun i h => u i (by rintro rfl;omega),fun i h => u i (by rintro rfl;omega)⟩

theorem adjacent (A : Mat r) {a b : ℤ} (h : Keeps A P.top a) (g : Keeps A P.bottom b)
    (t : a=0 ∧ b=1 ∨ a= -1 ∧ b=0) : P.horizontal A (a+b) := by
  intro i j ij ne
  apply mulVec_injective
  funext v
  rw [Pieces.block,← mulVec_mulVec,← mulVec_mulVec,zero_mulVec]
  have c := component P j v
  by_cases e : (i.val:ℤ)<j.val+a
  · exact h _ _ c.1 i (by omega)
  exact g _ _ c.2 i (by have := Fin.val_ne_of_ne ij;omega)

theorem offset {X : ℤ → Submodule ℂ (Vec r)} {q : ℤ}
    (h : Keeps (grade D (-Z)) X 0) (s : Keeps Z X q) (m : ∀ p,X p ≤ X (p+q)) :
    Keeps (grade D Z) X q := by
  intro p v x
  have b := h p v x
  rw [add_zero] at b
  let U := X (p+q)
  have a : (Z+Z) *ᵥ v∈U := by rw [add_mulVec];exact U.add_mem (s p v x) (s p v x)
  rw [show grade D Z=grade D (-Z)+(Z+Z)+(Z+Z) by unfold grade;abel,add_mulVec,add_mulVec]
  exact U.add_mem (U.add_mem (m p b) a) a

structure Orbit (Q D Z : Mat r) : Prop where
  positive : (Q*P.J).PosDef
  self : Adjoint Q P.G P.G
  skew : Adjoint Q D (-D)
  symmetric : Adjoint Q Z Z
  low : Lowers D Z
  nilpotent : IsNilpotent Z
  first : Keeps (grade D Z) P.top 0
  last : Keeps (grade D (-Z)) P.bottom 0
  down : Keeps Z P.top (-1)
  up : Keeps Z P.bottom 1

variable {P} {Q : Mat r}

theorem Orbit.system (h : Orbit P Q D Z) : SchmidSplit.System P Q (grade D Z) (grade D (-Z)) := by
  have a : Keeps (grade D Z) P.bottom 1 := offset h.last h.up (fun p => P.up (by omega))
  have k : Keeps (-Z) P.top (-1) := by
    intro p v t
    rw [neg_mulVec]
    exact Submodule.neg_mem _ (h.down p v t)
  have b : Keeps (grade D (-Z)) P.top (-1) := offset (by rw [neg_neg];exact h.first) k
    (fun p => P.down (by omega))
  refine ⟨h.positive,h.self,?_,adjacent P _ h.first a (.inl ⟨rfl,rfl⟩),
    adjacent P _ b h.last (.inr ⟨rfl,rfl⟩),h.low.relation⟩
  rw [show -(grade D (-Z))= -D+(Z+Z) by unfold grade;abel]
  exact h.skew.add (h.symmetric.add h.symmetric)


end SharpPeriods.SchmidOrbit
