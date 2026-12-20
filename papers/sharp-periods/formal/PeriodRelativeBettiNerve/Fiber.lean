module

public import PeriodRelativeBettiNerve.Local
public import PeriodRelativeBettiNerve.Restrict

@[expose] public section

/-!
# A chain-level proper base change criterion for augmented diagrams
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set Cycles.Chains
open scoped Classical

namespace Over

variable {D : Object} {Y : TopCat.{0}} (p : Over D Y) (x : Y) {W : Set Y} {k : ℤ}

def retracts (U W : Set Y) (n : ℕ) := ∀ (k : ℤ) (z : Chains (D.X n)),
  z ∈ degree (D.X n) k → z ∈ p.on U n → differential (D.X n) z ∈ p.on {x} n →
  ∃ a ∈ degree (D.X n) (k+1), a ∈ p.on W n ∧ z - differential (D.X n) a ∈ p.on {x} n

def localRetracts := ∀ (n : ℕ) (W : Set Y), IsOpen W → x ∈ W →
  ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ p.retracts x U W n

def short (n : ℕ) (z : D.chains.V) := ∀ i, n ≤ i → z i ∈ p.on {x} i

theorem one_shorter {n : ℕ} {z : D.chains.V} {U : Set Y} (h : p.retracts x U W n)
    (hz : z ∈ D.chains.cycles k) (hu : z ∈ p.window U) (hg : p.short x (n+1) z) :
    ∃ a ∈ D.chains.grade (k+1), a ∈ p.window W ∧ p.short x n (z - D.chains.d a) := by
  have he : D.rows.step n (z (n+1)) + sign n • differential (D.X n) (z n) = 0 := congr_fun hz.2 n
  have hd : differential (D.X n) (z n) ∈ p.on {x} n := by
    have hm := (p.on {x} n).neg_mem (p.step n (hg _ le_rfl))
    rw [← eq_neg_of_add_eq_zero_right he] at hm
    simpa only [smul_smul,sign_sq,one_smul] using Submodule.smul_mem _ (sign n) hm
  obtain ⟨a,ha,hw,hf⟩ := h _ _ (hz.1 n) (hu n) hd
  let t := D.rows.unit n (sign n • a)
  have ht := D.rows.unit_short n (sign n • a)
  refine ⟨t,D.rows.unit_grade (Submodule.smul_mem _ _ ?_),?_,?_⟩
  · rwa [show k+1-↑n = k-↑n+1 by omega]
  · intro i
    by_cases h : i = n
    · subst i; rw [show t n = _ from D.rows.unit_self _ _];exact Submodule.smul_mem _ _ hw
    rw [show t i = 0 from Pi.single_eq_of_ne h _];exact Submodule.zero_mem _
  intro i hi
  change z i - D.rows.d t i ∈ _
  rcases hi.eq_or_lt with rfl | hi
  · rw [D.rows.short_top ht,D.rows.unit_self,map_smul,smul_smul,sign_sq,one_smul]
    exact hf
  rw [D.rows.short_d ht i hi,sub_zero]
  exact hg i hi

theorem shrink (h : p.localRetracts x) (hx : p.exactOn {x}) (n : ℕ)
    (hW : IsOpen W) (hw : x ∈ W) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ ∀ z ∈ D.chains.cycles k, z ∈ p.window U → p.short x n z →
      ∃ a ∈ D.chains.grade (k+1), a ∈ p.window W ∧ D.chains.d a = z := by
  induction n with
  | zero =>
    refine ⟨W,hW,hw,Subset.rfl,fun z hz _ hs => ?_⟩
    obtain ⟨a,ha,hb,he⟩ := hx k z hz (fun i => hs i (Nat.zero_le _))
    exact ⟨a,ha,p.mono (singleton_subset_iff.mpr hw) hb,he⟩
  | succ n ih =>
    obtain ⟨V,ho,hv,he,hg⟩ := ih
    obtain ⟨U,hu,hx,hj,ha⟩ := h n V ho hv
    refine ⟨U,hu,hx,hj.trans he,fun z hz hU hs => ?_⟩
    obtain ⟨a,ha,hv,hs⟩ := p.one_shorter x ha hz hU hs
    obtain ⟨b,hb,hw,hd⟩ := hg _ ((D.chains.cycles _).sub_mem hz (D.chains.closed k ⟨a,ha,rfl⟩))
      ((p.window V).sub_mem (p.mono hj hU) (p.lowers hv)) hs
    exact ⟨b+a,Submodule.add_mem _ hb ha,Submodule.add_mem _ hw (p.mono he hv),by rw [map_add,hd,sub_add_cancel]⟩

theorem fibers (h : ∀ x, p.localRetracts x) (he : ∀ x, (p.res {x}).Exact) : D.Exact := by
  refine p.entire (p.global ?_ _ isOpen_univ)
  intro k W hW x hx
  obtain ⟨U,hu,hx,hs,hf⟩ := p.shrink x (k := k) (h x) ((p.res_iff _).mp (he x)) (k.toNat+1) hW hx
  refine ⟨U,hu,hx,hs,fun z hz hU => hf z hz hU fun i hi => ?_⟩
  rw [D.rows.short_grade hz.1 (by omega) i hi];exact Submodule.zero_mem _

end Over

end SharpPeriods.Hyperdescent
