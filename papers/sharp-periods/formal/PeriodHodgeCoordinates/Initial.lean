module

public import PeriodHodgeCoordinates.Parameters

@[expose] public section

/-!
# Homogeneous initial forms in centered coordinates
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalEtale RationalFunctions
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R} {f : Pt R → ℂ}
variable (x : Pt R) (t : Fin n → R)

def Form (k : ℕ) (p : Poly n) : Prop :=
  ∀ (z : ℂ) (y : V n),MvPolynomial.eval (z • y) p = z^k * MvPolynomial.eval y p

abbrev realize := read (center x t)

def Initial (k : ℕ) (a : R) : Prop :=
  ∃ p : Poly n,Form k p ∧ realize x t p ∈ m x ^ k ∧ a - realize x t p ∈ m x ^ (k+1)

namespace Initial
variable {x t} {k l : ℕ} {a b : R}

theorem higher (h : a ∈ m x ^ (k+1)) : Initial x t k a := by
  exact ⟨0,fun _ _ => by simp,by simp,by simpa using h⟩

theorem add (h : Initial x t k a) (g : Initial x t k b) : Initial x t k (a+b) := by
  obtain ⟨p,hp,hu,hv⟩ := h
  obtain ⟨q,hq,hr,hs⟩ := g
  refine ⟨p+q,fun z y => by rw [map_add,map_add,hp,hq,mul_add],?_,?_⟩
  · rw [map_add]; exact (m x^k).add_mem hu hr
  rw [map_add,add_sub_add_comm]
  exact (m x^(k+1)).add_mem hv hs

theorem mem (h : Initial x t k a) : a ∈ m x ^ k := by
  obtain ⟨p,_,hu,hv⟩ := h
  have he := (m x ^ k).add_mem (Ideal.pow_le_pow_right (by omega : k ≤ k+1) hv) hu
  rwa [sub_add_cancel] at he

theorem mul (h : Initial x t k a) (g : Initial x t l b) : Initial x t (k+l) (a*b) := by
  have ha := h.mem
  obtain ⟨p,hp,hu,hv⟩ := h
  obtain ⟨q,hq,hr,hs⟩ := g
  refine ⟨p*q,fun z y => by rw [map_mul,map_mul,hp,hq,pow_add]; ring,?_,?_⟩
  · rw [map_mul,pow_add]; exact Ideal.mul_mem_mul hu hr
  have h₁ := Ideal.mul_mem_mul ha hs
  have h₂ := Ideal.mul_mem_mul hv hr
  rw [← pow_add,← add_assoc] at h₁
  rw [← pow_add,add_right_comm] at h₂
  rw [map_mul,show a*b - realize x t p * realize x t q =
    a * (b - realize x t q) + (a - realize x t p) * realize x t q by ring]
  exact (m x ^ (k+l+1)).add_mem h₁ h₂

theorem constant (x : Pt R) (t : Fin n → R) (a : R) : Initial x t 0 a := by
  refine ⟨MvPolynomial.C (x a),fun _ _ => by simp,by simp,?_⟩
  simp only [realize,RationalEtale.read,MvPolynomial.aeval_C,zero_add,pow_one]
  exact residue x a

end Initial

end SharpPeriods.HodgeCoordinates
