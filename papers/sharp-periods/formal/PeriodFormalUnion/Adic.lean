module

public import Mathlib.RingTheory.Filtration
public import PeriodFormalSmooth.TransferSurj

@[expose] public section

/-!
# Surjectivity onto the completed intersection
-/

namespace SharpPeriods.FormalUnion

set_option autoImplicit false

noncomputable section

/-!
## Cofinality for the intersection and sum of two ideals
-/

section Power

open DeRham.Adic
open scoped Classical

namespace Completion

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (I J : Ideal A)

theorem mono {I J : Ideal A} (h : I ≤ J) (n : ℕ) : power I M n ≤ power J M n :=
  Submodule.smul_mono (Ideal.pow_right_mono h _) le_rfl

theorem anti {m n : ℕ} (h : m ≤ n) : power I M n ≤ power I M m :=
  Submodule.smul_mono (Ideal.pow_le_pow_right h) le_rfl

theorem right (n : ℕ) : power (I⊔J) M (n+n) ≤ power I M n ⊔ power J M n :=
  (Submodule.smul_mono Ideal.sup_pow_add_le_pow_sup_pow le_rfl).trans_eq (Submodule.sup_smul _ _ _)

variable [IsNoetherianRing A] [Module.Finite A M]

theorem left (n : ℕ) : ∃ k, n ≤ k ∧ power I M k ⊓ power J M k ≤ power (I⊓J) M n := by
  obtain ⟨s,hs⟩ := Ideal.exists_pow_inf_eq_pow_smul I (power J M n)
  refine ⟨n+s,by omega,le_trans (inf_le_inf le_rfl (anti J (show n ≤ n+s by omega))) ?_⟩
  change I^(n+s) • (⊤ : Submodule A M) ⊓ power J M n ≤ _
  rw [hs _ (by omega),Nat.add_sub_cancel_right]
  refine (Submodule.smul_mono le_rfl inf_le_right).trans ?_
  change I^n • J^n • (⊤ : Submodule A M) ≤ _
  rw [← mul_smul,← mul_pow]
  exact mono Ideal.mul_le_inf n

def depth (n : ℕ) := ∑ r ∈ Finset.range (n+1), (left (M := M) I J r).choose

theorem deep (n : ℕ) : n ≤ depth (M := M) I J n ∧ power I M (depth (M := M) I J n) ⊓
    power J M (depth (M := M) I J n) ≤ power (I⊓J) M n := by
  have h := (left (M := M) I J n).choose_spec
  have hn : (left (M := M) I J n).choose ≤ depth (M := M) I J n := by
    rw [depth,Finset.sum_range_succ]
    exact Nat.le_add_left _ _
  exact ⟨h.1.trans hn,(inf_le_inf (anti I hn) (anti J hn)).trans h.2⟩

theorem deeper (n : ℕ) : depth (M := M) I J n ≤ depth (M := M) I J (n+1) := by
  unfold depth
  rw [Finset.sum_range_succ _ (n+1)]
  exact Nat.le_add_right _ _

end Completion

end Power

/-!
## Compatible jets and canonical projections
-/

section Drop

open DeRham.Adic
open scoped Classical

namespace Completion

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (I J : Ideal A)

variable {I J}

theorem weak (h : I ≤ J) : Respects I J 0 (AddMonoidHom.id M) :=
  fun n _ hx => mono h n hx

def project (h : I ≤ J) := (weak (M := M) h).extend

theorem lifts_project (h : I ≤ J) {n : ℕ} {x : AdicCompletion I M} {v : M} (hx : Lifts I n x v) :
    Lifts J n (project h x) v := (weak h).lifting hx

theorem substitute {n : ℕ} {x : AdicCompletion I M} {v w : M} (hx : Lifts I n x v)
    (he : w-v ∈ power I M n) : Lifts I n x w := by
  have hd : (power I M n).mkQ (w-v) = 0 := by
    change w-v ∈ (power I M n).mkQ.ker
    rwa [Submodule.ker_mkQ]
  rw [map_sub,sub_eq_zero] at hd
  exact hd.trans hx

theorem complete (w : ℕ → M) (h : ∀ n, w (n+1) - w n ∈ power I M n) :
    ∃ x, ∀ n, Lifts I n x (w n) := by
  have hu : Stable (fun n => AdicCompletion.of I M (w n)) := fun n =>
    agree_iff.mpr (((of I n _).sub (of I n _)).vanishes (h n))
  exact ⟨hu.limit,fun n => (of I n (w n)).trans (hu.agrees n).symm⟩

variable (I J)

theorem detects [IsNoetherianRing A] [Module.Finite A M] (x : AdicCompletion (I⊓J) M)
    (h : project inf_le_left x = 0) (g : project inf_le_right x = 0) : x = 0 := by
  refine DeRham.Adic.ext fun n => ?_
  obtain ⟨k,hk,he⟩ := left (M := M) I J n
  have hw := lifts (I⊓J) k x
  have hp := lifts_project inf_le_left hw
  have hq := lifts_project inf_le_right hw
  rw [h] at hp
  rw [g] at hq
  refine ⟨_,hw.lower hk,substitute (zero _ _) ?_⟩
  rw [sub_zero]
  exact he ⟨hp.null,hq.null⟩

end Completion

end Drop

/-!
## Two compatible formal sections come from their union
-/

section Glue

open DeRham.Adic
open scoped Classical

namespace Completion

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (I J : Ideal A)

variable {I J} (x : AdicCompletion I M) (y : AdicCompletion J M)
  (h : project (show I ≤ I⊔J from le_sup_left) x = project le_sup_right y)

include h in
theorem common (n : ℕ) : ∃ z, Lifts I n x z ∧ Lifts J n y z := by
  let a := approx I (n+n) x
  let b := approx J (n+n) y
  have ha : Lifts I (n+n) x a := lifts _ _ _
  have hb : Lifts J (n+n) y b := lifts _ _ _
  have hv := lifts_project (show I ≤ I⊔J from le_sup_left) ha
  rw [h] at hv
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp (right I J n (hv.dif (lifts_project le_sup_right hb)))
  refine ⟨a-u,substitute (ha.lower (by omega)) ?_,substitute (hb.lower (by omega)) ?_⟩
  · rw [sub_sub_cancel_left]; exact (power I M n).neg_mem hu
  · rw [sub_right_comm,← he,add_sub_cancel_left]; exact hv

variable [IsNoetherianRing A] [Module.Finite A M]

include h in
theorem glues : ∃ z : AdicCompletion (I⊓J) M, project inf_le_left z = x ∧ project inf_le_right z = y := by
  choose w hx hy using fun n => common x y h (depth (M := M) I J n)
  have he (n) : w (n+1)-w n ∈ power (I⊓J) M n :=
    (deep I J n).2 ⟨((hx _).lower (deeper I J n)).dif (hx _),((hy _).lower (deeper I J n)).dif (hy _)⟩
  obtain ⟨z,hz⟩ := complete w he
  exact ⟨z,DeRham.Adic.ext fun n => ⟨w n,lifts_project inf_le_left (hz n),(hx n).lower (deep I J n).1⟩,
    DeRham.Adic.ext fun n => ⟨w n,lifts_project inf_le_right (hz n),(hy n).lower (deep I J n).1⟩⟩

end Completion

end Glue

/-!
## Surjectivity onto the completed intersection
-/

section Diff

open DeRham.Adic
open scoped Classical

namespace Completion

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (I J : Ideal A)

theorem difference (z : AdicCompletion (I⊔J) M) :
    ∃ x : AdicCompletion I M, ∃ y : AdicCompletion J M,
    project (show I ≤ I⊔J from le_sup_left) x - project le_sup_right y = z := by
  let a (n) := approx (I⊔J) (n+n) z
  have h (n) : Lifts (I⊔J) (n+n) z (a n) := lifts _ _ _
  have he (n) : ∃ u ∈ power I M n, ∃ v ∈ power J M n, u+v = a (n+1)-a n :=
    Submodule.mem_sup.mp (right I J n (((h (n+1)).lower (by omega)).dif (h n)))
  choose u hu v hv hg using he
  let l n := a 0 + ∑ i ∈ Finset.range n, u i
  let r n := ∑ i ∈ Finset.range n, v i
  have hl (n) : l (n+1) = l n + u n := by simp only [l,Finset.sum_range_succ,add_assoc]
  have hr (n) : r (n+1) = r n + v n := Finset.sum_range_succ _ _
  have hs (n) : l n + r n = a n := by
    induction n with
    | zero => simp [l,r]
    | succ n ih => rw [hl,hr,add_add_add_comm,ih,hg,add_sub_cancel]
  obtain ⟨x,hx⟩ := complete l (I := I) (fun n => by rw [hl,add_sub_cancel_left];exact hu n)
  obtain ⟨y,hy⟩ := complete r (I := J) (fun n => by rw [hr,add_sub_cancel_left];exact hv n)
  refine ⟨x,-y,?_⟩
  rw [map_neg,sub_neg_eq_add]
  refine DeRham.Adic.ext fun n => ⟨_,(lifts_project le_sup_left (hx n)).add (lifts_project le_sup_right (hy n)),?_⟩
  rw [hs]; exact (h n).lower (by omega)

end Completion

end Diff

end
end SharpPeriods.FormalUnion
