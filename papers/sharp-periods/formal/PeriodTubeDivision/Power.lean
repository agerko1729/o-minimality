module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry

@[expose] public section

/-!
# Convergence of the divided power series
-/

namespace SharpPeriods.TubeDivision

open Set Function Topology Filter

set_option autoImplicit false

noncomputable section

/-!
## Dividing one homogeneous term by a normal coordinate
-/

section ivOne

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

abbrev Pair (Y : Type) := ℂ × Y

def flat : Pair Y →L[ℂ] Pair Y :=
  ContinuousLinearMap.prod 0 (ContinuousLinearMap.snd ℂ ℂ Y)

def pick (a b : ℕ) : Pair Y →L[ℂ] Pair Y :=
  if b < a then flat else ContinuousLinearMap.id ℂ (Pair Y)

theorem flat_eq (x : Pair Y) : flat x = (0,x.2) := rfl

theorem pick_le (a b : ℕ) : ‖pick (Y := Y) a b‖ ≤ 1 := by
  unfold pick
  split
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp [flat_eq,Prod.norm_def]
  · exact ContinuousLinearMap.norm_id_le

abbrev Form (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℂ Y] (n : ℕ) :=
  ContinuousMultilinearMap ℂ (fun _ : Fin n => Pair Y) ℂ

variable {n : ℕ} (p : Form Y (n+1))

def insert (i : Fin (n+1)) : Form Y n :=
  ((p.curryMid i) (1,0)).compContinuousLinearMap (fun j => pick i.val (i.succAbove j).val)

theorem insert_le (i : Fin (n+1)) : ‖insert p i‖ ≤ ‖p‖ := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ?_
  · exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => pick_le _ _)
  · simpa [Prod.norm_def] using (p.curryMid i).le_opNorm (1,0)

def word (x : Pair Y) (k : ℕ) (j : Fin (n+1)) := pick k j.val x

theorem word_next (x : Pair Y) (i : Fin (n+1)) :
    word x (i.val+1) = update (word x i.val) i (flat x) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [word,pick]
  · rw [update_of_ne h]
    have he : j.val ≠ i.val := fun hh => h (Fin.ext hh)
    have ht : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp only [word,pick,ht]

theorem difference (x : Pair Y) (i : Fin (n+1)) :
    x.1 * insert p i (fun _ => x) = p (word x i.val) - p (word x (i.val+1)) := by
  rw [word_next]
  have he : x.1 • ((1,0) : Pair Y) = word x i.val i - flat x := by
    simp [word,pick,flat_eq,Prod.ext_iff]
  change x.1 • p (i.insertNth (1,0) (i.removeNth (word x i.val))) = _
  rw [Fin.insertNth_removeNth,← p.map_update_smul,he,p.map_update_sub,update_eq_self]

end ivOne

/-!
## Convergence of the divided power series
-/

section ivPower

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (p : FormalMultilinearSeries ℂ (Pair Y) ℂ)

def series : FormalMultilinearSeries ℂ (Pair Y) ℂ := fun n => ∑ i, insert (p (n+1)) i

theorem identity (x : Pair Y) (n : ℕ) :
    x.1 * series p n (fun _ => x) = p (n+1) (fun _ => x) - p (n+1) (fun _ => flat x) := by
  simp only [series,sum_apply,Finset.mul_sum,difference]
  let f := fun k => p (n+1) (word x k)
  rw [Fin.sum_univ_eq_sum_range (fun k => f k - f (k+1)), Finset.sum_range_sub']
  have hd : word (n := n) x 0 = fun _ => x := by funext i; simp [word,pick]
  have he : word (n := n) x (n+1) = fun _ => flat x := by funext i; simp [word,pick,i.isLt]
  simp only [f,hd,he]

theorem bound (n : ℕ) : ‖series p n‖ ≤ 2^n * ‖p (n+1)‖ := by
  have hn : (n:ℝ) + 1 ≤ 2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) n]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => insert_le (p (n+1)) i)).trans ?_)
  simpa using mul_le_mul_of_nonneg_right hn (norm_nonneg (p (n+1)))

theorem radius (h : 0 < p.radius) : 0 < (series p).radius := by
  obtain ⟨r,hr,hp⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have ht : 0 < (r:ℝ) := by exact_mod_cast hr
  obtain ⟨C,_,hC⟩ := p.norm_mul_pow_le_of_lt_radius hp
  have hhalf : 0 < ((r/2:NNReal):ENNReal) := by
    exact_mod_cast half_pos ht
  refine hhalf.trans_le ((series p).le_radius_of_bound (C/r) ?_)
  intro n
  rw [le_div_iff₀ ht]
  calc
    _ ≤ (2^n * ‖p (n+1)‖) * (↑r/2:ℝ)^n * ↑r := by
      simp only [NNReal.coe_div,NNReal.coe_ofNat]
      gcongr
      exact bound p n
    _ = ‖p (n+1)‖ * ↑r^(n+1) := by
      rw [mul_comm (2^n),mul_assoc ‖p (n+1)‖,← mul_pow,show 2*((r:ℝ)/2)=r by ring,pow_succ,mul_assoc]
    _ ≤ C := hC _

end ivPower

end
end SharpPeriods.TubeDivision
