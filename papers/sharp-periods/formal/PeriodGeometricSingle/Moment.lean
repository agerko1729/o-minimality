module

public import PeriodGeometricSingle.Cycle
public import PeriodGeometricEvaluation.Evaluate

@[expose] public section

/-!
# Computing the singleton diagram pairing on all Betti classes
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.GeometricSingle

open AlgebraicBundleDiagram AlgebraicBundleSheet Hyperdescent.Single
open Diagram.System Cycles.Chains
open scoped AffineRings Schemes

variable {K : Type} [CommRing K] [Algebra ℂ K] (B : Rings K shape)
  (E : B.Presentation) (k : ℕ)

open GeometricEvaluation

abbrev tameChains := supports (tame (AlgebraicBundleSheet.frame (E 0)).map k)

theorem represented (v : B.space.Betti k) :
    ∃ z ∈ tameChains B E k, ∃ h : IsCycle ∅ k z, class_ B.space k z h = v := by
  let e := (resolves B.space k).linear
  obtain ⟨z,hz,hc,hv⟩ := tame_rep (E 0) (e v)
  have h := (cycle_iff z).mp hc
  exact ⟨z,hz,h,e.injective (image_injective _ _ ((represent B.space k z h).symm.trans hv))⟩

variable (z : Chain (Pt (B.R 0)) k) (h : IsCycle ∅ k z) (hz : z ∈ tameChains B E k)

include hz in
theorem is_tame : Tame B E (Hyperdescent.Single.lift B.space k z h).val := by
  intro n i
  have e : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst i
  by_cases hn : n = k
  · subst n
    rw [show (Hyperdescent.Single.lift B.space k z h).val k 0 = z from put_value _ _ _]
    exact fun _ ha => ⟨fun _ => mem_univ _,hz ha⟩
  rw [(Hyperdescent.Single.lift B.space k z h).prop.1 n 0 hn]
  exact Submodule.zero_mem _

theorem total (q : B.space.Cochain) :
    q.total k (Hyperdescent.Single.lift B.space k z h).val = q k 0 z := by
  change ∑ n ∈ Finset.range (k+1), ∑ i : Fin 1,
    q n i ((Hyperdescent.Single.lift B.space k z h).val n i) = _
  rw [Finset.sum_eq_single k]
  · rw [Fin.sum_univ_one]
    exact congrArg (q k 0) (put_value B.space k z)
  · intro n _ hn
    exact Finset.sum_eq_zero fun i _ => by
      rw [(Hyperdescent.Single.lift B.space k z h).prop.1 n i hn,map_zero]
  · simp

include hz in
theorem integral (v : B.absolute.Z) :
    B.read E k (B.absolute.cls v) (class_ B.space k z h) = moment (E 0) (v.val 0 k) z := by
  refine (integrates B E k v _ (is_tame B E k z h hz)).trans ?_
  rw [total]
  rw [← sum_atoms z,map_sum,map_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  let t : AlgebraicBundleCompare.simplex (E 0) univ k := ⟨σ,fun _ => mem_univ _,hz hσ⟩
  rw [map_smul,map_smul]
  exact congrArg (_ • ·) ((integrals_atom B E v.val k 0 t).trans (moment_atom _ _ t).symm)

end SharpPeriods.GeometricSingle
