module

public import PeriodRelativeBettiMotion.Roots
public import PeriodRelativeBettiMotion.Labels

@[expose] public section

/-!
# Ambient isotopy of a moving family of complex polynomial zero sets
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Motion

open Set Filter unitInterval
open scoped Topology Classical BigOperators

variable {B ι : Type} (s : Finset ι) (p : ι → B × I → Polynomial ℂ)

def combined (x : B × I) := ∏ i ∈ s, p i x

def labeledRoots (x : B × I) := s.biUnion (fun i => roots (p i x))

theorem roots_combined (h : ∀ i ∈ s, ∀ x, p i x ≠ 0) (x : B × I) :
    roots (combined s p x) = labeledRoots s p x := by
  have hn : combined s p x ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i hi => h i hi x)
  ext z
  rw [mem_roots hn,combined,Polynomial.eval_prod,Finset.prod_eq_zero_iff,labeledRoots,Finset.mem_biUnion]
  exact exists_congr fun i => and_congr_right fun hi => (mem_roots (h i hi x) z).symm

variable [MetricSpace B]

/-- Only the number of distinct roots of the product has to
be constant in time. Repeated roots, common roots and changing
cardinalities across parameters are permitted. -/
theorem polynomials (n : ι → ℕ) (h : ∀ i ∈ s, ∀ x, p i x ≠ 0)
    (hd : ∀ i ∈ s, ∀ x, (p i x).natDegree = n i)
    (hf : ∀ i ∈ s, ∀ j, Continuous (fun x => (p i x).coeff j))
    (hc : ConstantCount (fun x => roots (combined s p x))) :
    ∃ F : Action (B × I) ℂ, (∀ b, F.e (b,0) = Equiv.refl ℂ) ∧
      ∀ i ∈ s, ∀ b t z, (p i (b,0)).eval z = 0 ↔ (p i (b,t)).eval (F.e (b,t) z) = 0 := by
  let A := labeledRoots s p
  let D i := fun x => roots (p i x)
  have ht (i) (hi : i ∈ s) : Tracks (D i) := tracks_roots (hf i hi) (hd i hi) (h i hi)
  have ha : Tracks A := Tracks.union s D ht
  have he : ConstantCount A := by
    change ConstantCount (labeledRoots s p)
    rwa [show labeledRoots s p = _ from (funext (roots_combined s p h)).symm]
  have hn (b : B) : count A b ≤ ∑ i ∈ s, n i :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i hi => (roots_card _).trans_eq (hd i hi _))
  obtain ⟨F,hF,hD⟩ := labeled ha he _ hn
  refine ⟨F,hF,fun i hi b t z => ?_⟩
  have eq := hD (D i) (ht i hi) (fun _ _ hx => Finset.mem_biUnion.mpr ⟨i,hi,hx⟩) b t
  rw [← mem_roots (h i hi _),← mem_roots (h i hi _)]
  change z ∈ D i (b,0) ↔ F.e (b,t) z ∈ D i (b,t)
  rw [← eq,Finset.mem_image]
  exact ⟨fun h => ⟨z,h,rfl⟩,fun ⟨y,hy,e⟩ => (F.e (b,t)).injective e ▸ hy⟩

end SharpPeriods.RelativeBetti.Motion
