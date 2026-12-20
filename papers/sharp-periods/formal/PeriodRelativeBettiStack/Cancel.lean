module

public import PeriodRelativeBettiStack.Action

@[expose] public section

/-!
# Exact cancellation in the finite diagram of resolutions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Stack

open scoped BigOperators

open CategoryTheory
open scoped Classical
namespace Ladder

variable {G : Diagram.Shape} {N : ℕ} {C : Type*} [Category.{0} C] (L : Ladder G N C)
  {V : Type} [AddCommGroup V] [Module ℂ V] (i j : G.Node) (n : ℕ) (hn : n < N)

include hn in
theorem mixed (hb : n+1 < N) (F : (L.atCol (j,n+1) ⟶ L.atCol (i,n)) → V) :
    L.twice (i,n) (j,n+1) hb F = 0 := by
  rw [L.expand _ _ _ hn,dite_eq_left hb,Finset.sum_eq_single j]
  · simp only [same,next,Finset.smul_sum,smul_smul,L.square]
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [G.sign_step e,← add_smul,show G.weight i j e * (-G.sign i * sign t.val) +
      G.sign i * sign t.val * G.weight i j e = 0 by ring,zero_smul]
  · intro r _ hr
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [L.abstain _ _ _ _ (by simp) (.inl hr.symm),smul_zero]
  simp

include hn in
theorem higher (m : ℕ) (hm : m < N) (e : m ≠ n) (e' : m ≠ n+1)
    (F : (L.atCol (j,m) ⟶ L.atCol (i,n)) → V) :
    L.twice (i,n) (j,m) hm F = 0 := by
  rw [L.expand _ _ _ hn]
  have h (r) (b : G.Edge i r) : L.act (r,n) (j,m) hm (fun u => F (u ≫ L.link i r b n hn)) = 0 :=
    L.abstain _ _ _ _ e (.inr e')
  simp only [h,smul_zero,Finset.sum_const_zero,zero_add]
  split
  swap
  · rfl
  rename_i ht
  by_cases hh : j = i ∧ m = n+2
  swap
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [L.abstain _ _ _ _ e' (not_and_or.mp hh),smul_zero]
  obtain ⟨rfl,rfl⟩ := hh
  simp only [next,Finset.smul_sum,smul_smul]
  have hcoeff (a b : ℕ) : (G.sign j * sign a) * (G.sign j * sign b) = sign a * sign b := by
    rw [mul_mul_mul_comm,show G.sign j * G.sign j = 1 by simp [Diagram.Shape.sign,← mul_pow],one_mul]
  simp only [hcoeff,← smul_smul,← Finset.smul_sum]
  exact (L.level j).cancel n hm F

theorem cancels (H : L.Cancel) (c b : Column G) (hc : c.2 < N) (hb : b.2 < N)
    (F : (L.atCol b ⟶ L.atCol c) → V) : L.twice c b hb F = 0 := by
  rcases c with ⟨i,n⟩
  rcases b with ⟨j,m⟩
  by_cases h : m = n
  · subst m; exact L.diagonal i n hc H j F
  by_cases h' : m = n+1
  · subst m; exact L.mixed i j n hc hb F
  exact L.higher i j n hc m hb h h' F

/-- The weighted sum vanishes for any test on the actual composite
arrows, before passage to rings or complex points. -/
theorem cancellation (H : L.Cancel) (u z : (shape G N).Node) (F : (L.term z ⟶ L.term u) → V) :
    ∑ t, ∑ e : (shape G N).Edge u t, ∑ v : (shape G N).Edge t z,
      ((shape G N).weight u t e * (shape G N).weight t z v) • F (L.arrow t z v ≫ L.arrow u t e) = 0 := by
  have h := L.cancels H (slot G N u) (slot G N z) (slot_le G N u) (slot_le G N z) F
  simp only [twice,act,Finset.smul_sum,smul_smul] at h
  exact h

variable (T : Ladder G N TopCat.{0})

abbrev system : Diagram.System (shape G N) := ⟨T.term,fun i j e => (T.arrow i j e).hom⟩

theorem cancel (h : T.Cancel) : T.system.Cancel :=
  fun i j => T.cancellation h i j (fun f => Cycles.Chains.atom f.hom)

end Ladder

end SharpPeriods.Hyperdescent.Stack
