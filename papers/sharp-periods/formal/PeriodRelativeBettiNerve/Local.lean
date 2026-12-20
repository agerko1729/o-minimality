module

public import PeriodRelativeBettiNerve.Union

@[expose] public section

/-!
# Local acyclicity implies global acyclicity for total singular chains
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set Cycles.Chains
open scoped Classical

namespace Over

variable {D : Object} {Y : TopCat.{0}} (p : Over D Y) {U V W : Set Y} {z : D.chains.V} {k : ℤ}

def support (k : ℤ) (z : D.chains.V) :=
  ⋃ i ∈ Finset.range (k.toNat+1), ⋃ j ∈ Finset.range (k.toNat+1), ⋃ σ ∈ (z i j).support,
    range ((p.p i).comp σ)

theorem compact : IsCompact (p.support k z) := by
  exact Finset.isCompact_biUnion _ fun i _ => Finset.isCompact_biUnion _ fun j _ =>
    Finset.isCompact_biUnion _ fun σ _ => isCompact_range ((p.p i).comp σ).continuous

theorem support_iff (h : z ∈ D.chains.grade k) : p.support k z ⊆ U ↔ z ∈ p.window U := by
  simp only [support,iUnion_subset_iff,range_subset_iff]
  constructor
  · intro he i j σ hσ
    obtain ⟨hi,hj⟩ := Object.bounded h i j (by intro e; simp [e] at hσ)
    exact he i hi j hj σ hσ
  exact fun he i _ j _ _ hσ => he i j hσ

theorem none : p.fills k ∅ W := by
  intro z _ h
  have he : z = 0 := by
    funext i j
    apply Finsupp.support_eq_empty.mp
    exact Finset.eq_empty_iff_forall_notMem.mpr fun σ hσ => h i j hσ (Cycles.Chains.center j)
  exact ⟨0,Submodule.zero_mem _,Submodule.zero_mem _,by simp [he]⟩

def localFill (k : ℤ) := ∀ (W : Set Y), IsOpen W → ∀ x ∈ W,
  ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ p.fills k U W

theorem extend (hl : ∀ V, IsOpen V → p.fills (k-1) V V) (h : p.localFill k) (hW : IsOpen W) :
    p.fills k W W := by
  choose U hU hx hs he using fun x : W => h W hW x.val x.2
  let S (t : Finset W) := ⋃ i ∈ t, U i
  have ho (t) : IsOpen (S t) := isOpen_iUnion fun i => isOpen_iUnion fun _ => hU i
  have ht (t) : S t ⊆ W := iUnion_subset fun i => iUnion_subset fun _ => hs i
  have hh (t) : p.fills k (S t) W := by
    induction t using Finset.induction_on with
    | empty => simpa [S] using p.none (k := k) (W := W)
    | insert i t _ ih =>
      rw [show S (insert i t) = U i ∪ S t from Finset.set_biUnion_insert _ _ _]
      exact p.union (hl _ ((hU i).inter (ho t))) (he i) ih (union_subset (hs i) (ht t)) (hU i) (ho t)
  intro z hz hw
  have hc : p.support k z ⊆ ⋃ i, U i := by
    intro y hy
    let t : W := ⟨y,(p.support_iff hz.1).mpr hw hy⟩
    exact mem_iUnion.mpr ⟨t,hx t⟩
  obtain ⟨t,ht⟩ := p.compact.elim_finite_subcover U hU hc
  exact hh t _ hz ((p.support_iff hz.1).mp ht)

theorem global (h : ∀ k, p.localFill k) (W : Set Y) (hW : IsOpen W) : p.exactOn W := by
  have neg (k : ℤ) (hk : k < 0) (V : Set Y) : p.fills k V V := fun z hz _ =>
    ⟨0,Submodule.zero_mem _,Submodule.zero_mem _,by rw [D.chains.neg_zero hz.1 hk,map_zero]⟩
  have pos (k : ℕ) : ∀ V, IsOpen V → p.fills k V V := by
    induction k with
    | zero => exact fun _ ho => p.extend (fun _ _ => neg _ (by omega) _) (h _) ho
    | succ k ih =>
      have he : (↑(k+1) : ℤ) - 1 = k := by omega
      exact fun _ ho => p.extend (he.symm ▸ ih) (h _) ho
  intro k
  cases k with
  | ofNat n => exact pos n _ hW
  | negSucc n => exact neg _ (by omega) W

end Over

end SharpPeriods.Hyperdescent
