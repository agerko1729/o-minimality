module

public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Basic

@[expose] public section

/-!
# A partition by generic smooth principal patches using Noetherian induction
-/

namespace SharpPeriods.SpecializationStrata

open Function

set_option autoImplicit false

noncomputable section

/-!
## Finite disjoint partitions from a family of patches
-/

section Partition

variable {X : Type} {ι : Type*} (U : ι → Set X)

def Partitions (S : Set X) : Prop :=
  ∃ I : Finset ι, (∀ i ∈ I, U i ⊆ S) ∧ ∀ x ∈ S, ∃! i, i ∈ I ∧ x ∈ U i

theorem empty : Partitions U ∅ := ⟨∅,by simp,by simp⟩

theorem singleton (i : ι) : Partitions U (U i) := by
  refine ⟨{i},by simp,fun x hx => ⟨i,⟨Finset.mem_singleton_self i,hx⟩,?_⟩⟩
  exact fun _ h => Finset.mem_singleton.mp h.1

theorem union {S T : Set X} (hd : Disjoint S T) (h₁ : Partitions U S) (h₂ : Partitions U T) :
    Partitions U (S ∪ T) := by
  classical
  obtain ⟨I,hi,hs⟩ := h₁
  obtain ⟨J,hj,ht⟩ := h₂
  refine ⟨I ∪ J,?_,?_⟩
  · intro i h
    rcases Finset.mem_union.mp h with h | h
    · exact (hi i h).trans Set.subset_union_left
    · exact (hj i h).trans Set.subset_union_right
  · rintro x (hx | hx)
    · obtain ⟨i,⟨he,hf⟩,hu⟩ := hs x hx
      refine ⟨i,⟨Finset.mem_union_left _ he,hf⟩,?_⟩
      rintro j ⟨hk,hl⟩
      rcases Finset.mem_union.mp hk with hk | hk
      · exact hu j ⟨hk,hl⟩
      · exact (Set.disjoint_left.mp hd hx (hj _ hk hl)).elim
    · obtain ⟨i,⟨he,hf⟩,hu⟩ := ht x hx
      refine ⟨i,⟨Finset.mem_union_right _ he,hf⟩,?_⟩
      rintro j ⟨hk,hl⟩
      rcases Finset.mem_union.mp hk with hk | hk
      · exact (Set.disjoint_left.mp hd (hi _ hk hl) hx).elim
      · exact hu j ⟨hk,hl⟩

end Partition

/-!
## Principal restrictions of closed sets of primes
-/

section Region

variable {A : Type} [CommRing A] (I : Ideal A) (f g : A)

def region : Set (PrimeSpectrum A) := {p | I ≤ p.asIdeal ∧ f ∉ p.asIdeal}

abbrev close := I ⊔ Ideal.span {g}

theorem closed_le (p : PrimeSpectrum A) : close I g ≤ p.asIdeal ↔ I ≤ p.asIdeal ∧ g ∈ p.asIdeal := by
  rw [close,sup_le_iff,Ideal.span_singleton_le_iff_mem]

theorem grows (hg : g ∉ I) : I < close I g :=
  lt_of_le_of_ne le_sup_left (fun h => hg (h.symm ▸ (show g ∈ close I g from
    Ideal.mem_sup_right (Ideal.subset_span rfl))))

theorem away (p : PrimeSpectrum A) : f*g ∉ p.asIdeal ↔ f ∉ p.asIdeal ∧ g ∉ p.asIdeal := by
  rw [p.isPrime.mul_mem_iff_mem_or_mem,not_or]

theorem region_empty (hf : f ∈ I) : region I f = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ h => h.2 (h.1 hf)

theorem everywhere : region (⊥ : Ideal A) 1 = Set.univ := by
  ext p
  exact iff_true_intro ⟨bot_le,p.isPrime.one_notMem⟩

theorem split : region I f = region I (f*g) ∪ region (close I g) f ∧
    Disjoint (region I (f*g)) (region (close I g) f) := by
  constructor
  · ext p
    simp only [region,Set.mem_ofPred_eq,Set.mem_union,closed_le,away]
    tauto
  · apply Set.disjoint_left.mpr
    exact fun p h h' => ((away f g p).mp h.2).2 ((closed_le I g p).mp h'.1).2

theorem product (b : A) (hb : g*b ∈ I) : region I (f*g) = region (close I b) (f*g) := by
  ext p
  simp only [region,Set.mem_ofPred_eq,closed_le,away]
  constructor
  · rintro ⟨h,hf,hg⟩
    exact ⟨⟨h,(p.isPrime.mem_or_mem (h hb)).resolve_left hg⟩,hf,hg⟩
  · exact fun h => ⟨h.1.1,h.2⟩

end Region

/-!
## A partition by generic smooth principal patches using Noetherian induction
-/

section Noether

variable {A : Type} [CommRing A] [IsNoetherianRing A] {ι : Type*} (U : ι → Set (PrimeSpectrum A))

theorem partition (h : ∀ (I : Ideal A) [I.IsPrime] (f : A), f ∉ I →
    ∃ g ∉ I, ∃ i : ι, U i = region I (f*g)) (I : Ideal A) (f : A) : Partitions U (region I f) := by
  induction I using WellFoundedGT.induction generalizing f with
  | ind I ih =>
    by_cases hf : f ∈ I
    · rw [region_empty I f hf]
      exact empty U
    by_cases hp : I.IsPrime
    · obtain ⟨g,hg,i,he⟩ := h I f hf
      obtain ⟨hr,hd⟩ := split I f g
      rw [hr]
      exact union U hd (he ▸ singleton U i) (ih _ (grows I g hg) f)
    · rcases Ideal.not_isPrime_iff.mp hp with hh | ⟨g,hg,b,hb,hgb⟩
      · exact (hf (hh.symm ▸ Submodule.mem_top)).elim
      obtain ⟨hr,hd⟩ := split I f g
      rw [hr]
      refine union U hd ?_ (ih _ (grows I g hg) f)
      rw [product I f g b hgb]
      exact ih _ (grows I b hb) (f*g)

theorem all (h : ∀ (I : Ideal A) [I.IsPrime] (f : A), f ∉ I →
    ∃ g ∉ I, ∃ i : ι, U i = region I (f*g)) : Partitions U Set.univ := by
  rw [← everywhere]
  exact partition U h ⊥ 1

end Noether

end
end SharpPeriods.SpecializationStrata
