module

public import PeriodSchmidPrimitive.Pair

@[expose] public section

/-!
# A primitive limiting type is sent to one Hodge summand of the rescaled positive structure
-/

noncomputable section

namespace SharpPeriods.SchmidPrimitive

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}
open SchmidSplit (Grade Pieces)
open NormedSpace (exp)
open SchmidOrbit (Keeps Lowers Orbit space)
variable {n : ℕ} {P : Pieces r n} {D Q Z : Mat r}



def pure (P : Pieces r n) (p : ℤ) := P.top p⊓P.bottom (p+1)
def locus (P : Pieces r n) (D Z : Mat r) (k : ℕ) (p : ℤ) :=
  space D (k:ℤ) ⊓ (Z^(k+1)).mulVecLin.ker ⊓
    ((P.top p).comap (exp Z).mulVecLin ⊓ (P.bottom (p-k+1)).comap (exp (-Z)).mulVecLin)

theorem diagonal {p : ℤ} {x : Vec r} (t : x∈pure P p) (a : ℤ → ℝ) :
    P.diagonal (fun i => a i.val) *ᵥ x=a p • x := by
  unfold Pieces.diagonal
  rw [sum_mulVec]
  suffices e : (∑ i,(a (i.val:ℤ) • P.E i) *ᵥ x)=∑ i,a p • (P.E i *ᵥ x) by rw [e,← Finset.smul_sum,P.sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mulVec]
  rcases lt_trichotomy (i.val:ℤ) p with u|u|u
  · rw [t.1 i u.not_ge,smul_zero,smul_zero]
  · rw [u]
  rw [t.2 i (by omega),smul_zero,smul_zero]

theorem degree {p : ℤ} {x : Vec r} (t : x∈pure P p) : P.G *ᵥ x=(p:ℂ) • x := by
  rw [Grade.real]
  simpa only [Int.cast_natCast] using diagonal t (fun z => z)

theorem sign {p : ℤ} {x : Vec r} (t : x∈pure P p) : P.J *ᵥ x=(-1:ℝ)^p • x := by
  simpa only [zpow_natCast] using diagonal t (fun z => (-1:ℝ)^z)

variable (h : Orbit P Q D Z)
include h
theorem bottom (j : ℕ) {q : ℤ} {x : Vec r} (t : x∈P.bottom q) : Z^j *ᵥ x∈P.bottom (q+j) := by
  induction j with
  | zero => simpa
  | succ j u =>
    rw [pow_succ',← mulVec_mulVec,show q+(↑(j+1):ℤ)=q+j+1 by omega]
    exact h.up _ _ u

theorem regular {k : ℕ} {p : ℤ} {x : Vec r} (t : x∈locus P D Z k p) :
    exp Z *ᵥ x∈pure P p := by
  refine ⟨t.2.1,?_⟩
  rw [reflected h.nilpotent t.1.2]
  apply Submodule.sum_mem
  intro j hj
  have b := P.up (show p-k+1+j≤p+1 by have := Finset.mem_range.mp hj;omega) (bottom h j t.2.2)
  exact (P.bottom (p+1)).smul_of_tower_mem _ b


end SharpPeriods.SchmidPrimitive
