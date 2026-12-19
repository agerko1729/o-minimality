module

public import PeriodCycles.Tests
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finsupp.Weight

@[expose] public section

/-!
# Counting slot variables for all monomials of bounded total degree
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Slots

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes Set

open scoped Classical

variable {h d : ℕ}

abbrev Powers (h d : ℕ) := {x : Fin h →₀ ℕ // Finsupp.degree x ≤ d}

abbrev Homogeneous (h d : ℕ) := {x : Fin h →₀ ℕ // Finsupp.degree x = d}

def complete (p : Powers h d) : Homogeneous (h+1) d :=
  ⟨Finsupp.equivFunOnFinite.symm (Fin.snoc (α := fun _ => ℕ) (p.val : Fin h → ℕ) (d-p.val.degree)),by
    rw [Finsupp.degree_eq_sum,Fin.sum_univ_castSucc]
    change (∑ i : Fin h, Fin.snoc (α := fun _ => ℕ) (p.val : Fin h → ℕ) (d-p.val.degree) i.castSucc) +
      Fin.snoc (α := fun _ => ℕ) (p.val : Fin h → ℕ) (d-p.val.degree) (Fin.last h) = d
    simp only [Fin.snoc_castSucc,Fin.snoc_last,← Finsupp.degree_eq_sum]
    exact Nat.add_sub_of_le p.property⟩

theorem complete_first (p : Powers h d) (i : Fin h) : (complete p).val i.castSucc = p.val i :=
  Fin.snoc_castSucc (α := fun _ => ℕ) (d-p.val.degree) (p.val : Fin h → ℕ) i

theorem complete_bijective : Function.Bijective (complete (h := h) (d := d)) := by
  constructor
  · intro p q hp
    apply Subtype.ext
    ext i
    rw [← complete_first p i,← complete_first q i,hp]
  · intro q
    let p : Fin h →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.init (q.val : Fin (h+1) → ℕ))
    have hp : p.degree + q.val (Fin.last h) = d := by
      have he := q.property
      rw [Finsupp.degree_eq_sum,Fin.sum_univ_castSucc] at he
      rw [Finsupp.degree_eq_sum]
      exact he
    let u : Powers h d := ⟨p,by omega⟩
    refine ⟨u,Subtype.ext (Finsupp.ext fun i => ?_)⟩
    refine Fin.lastCases ?_ (fun j => complete_first u j) i
    change Fin.snoc (α := fun _ => ℕ) (p : Fin h → ℕ) (d-p.degree) (Fin.last h) = q.val (Fin.last h)
    rw [Fin.snoc_last]
    omega

def symmetric (h d : ℕ) : Homogeneous h d ≃ Sym (Fin h) d :=
  Equiv.subtypeEquiv (Multiset.toFinsupp.symm.toEquiv) (fun x => by
    change x.degree = d ↔ x.toMultiset.card = d
    rw [Finsupp.card_toMultiset]
    rfl)

def starsBars (h d : ℕ) : Powers h d ≃ Sym (Fin (h+1)) d :=
  (Equiv.ofBijective complete complete_bijective).trans (symmetric _ _)

noncomputable instance (h d : ℕ) : Fintype (Powers h d) := Fintype.ofEquiv _ (starsBars h d).symm

theorem powers_card (h d : ℕ) : Fintype.card (Powers h d) = (h+d).choose h := by
  rw [Fintype.card_congr (starsBars h d),Sym.card_sym_eq_choose,Fintype.card_fin,
    show h+1+d-1=h+d by omega,← Nat.choose_symm (by omega : d ≤ h+d),Nat.add_sub_cancel]

end SharpPeriods.Slots
