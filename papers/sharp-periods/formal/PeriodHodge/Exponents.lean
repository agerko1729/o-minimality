module

public import PeriodHodge.Spectrum
public import PeriodGeometry.ResidueSheets

@[expose] public section

/-!
# A rational annihilator for the residue

The characteristic polynomial yields a list of exponents of exactly
the rank, including multiplicities. This is the form of the exponent
criterion used for logarithmic lattices on algebraic curves.
-/

noncomputable section

open Matrix Polynomial SharpPeriods.Exponential SharpPeriods.Lattice

namespace SharpPeriods.Disc

variable {r : ℕ}

theorem rational_factors {B : Mat r} (hb : RationalSpectrum B) :
    ∃ q : List ℚ, q.length = r ∧ factors (RingHom.id ℂ) B q = 0 := by
  classical
  let p := B.charpoly
  have hm : p.Monic := B.charpoly_monic
  have hr : ∀ x : ℂ, ∃ a : ℚ, x ∈ p.roots → (a : ℂ) = x := by
    intro x
    by_cases hx : x ∈ p.roots
    · obtain ⟨a, ha⟩ := hb x ((eigenvalue_iff_root _ _).mpr ((mem_roots hm.ne_zero).mp hx))
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose f hf using hr
  have he (l : List ℂ) (hl : ∀ x ∈ l, x ∈ p.roots) :
      factors (RingHom.id ℂ) B (l.map f) = aeval B ((l.map fun x => X - C x).prod) := by
    induction l with
    | nil => simp [factors]
    | cons x l ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, factors, ih (fun a ha => hl a (by simp [ha])),
        map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, RingHom.id_apply,
        hf x (hl x (by simp))]
  refine ⟨p.roots.toList.map f, ?_, ?_⟩
  · rw [List.length_map, Multiset.length_toList, ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
    simp [p]
  · rw [he _ (by simp)]
    have e := (IsAlgClosed.splits p).eq_prod_roots_of_monic hm
    rw [← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe] at e
    rw [← e]
    exact B.aeval_self_charpoly

variable {A : ℂ → Mat r} {c : ℝ}

theorem LogSolution.factors (F : LogSolution A c) (ha : ContinuousAt A 0) (hm : QuasiUnipotent F.M) :
    ∃ q : List ℚ, q.length = r ∧ Lattice.factors (RingHom.id ℂ) (A 0) q = 0 :=
  rational_factors (fun _ hv => F.rational ha hm hv)

end SharpPeriods.Disc
