module

public import PeriodGeometricIntegrals.Layout

@[expose] public section

/-!
# Tame total-chain representatives in any algebraic diagram
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.GeometricIntegrals

open AlgebraicBundleDiagram AlgebraicBundleSheet
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (B : Rings K G)
variable (S : Emb K) (E : B.Presentation) (k : ℕ)

open Cycles.Chains Diagram.System

def supported : B.space.Supported where
  node n i := ((B.tame E).sets i).space n
  arrows n i j e a h := by
    rw [← sum_atoms a, map_sum]
    refine Submodule.sum_mem _ fun σ hσ => ?_
    rw [map_smul, mapping_atom]
    exact Submodule.smul_mem _ _ (supported_atom ((B.tame E).closed i j e n σ (h hσ)))

theorem liftable : (supported B E).Liftable := by
  intro n i a h
  have q := (AlgebraicBundleSheet.full (E i)).captures.same
  have all : ∀ m (c : Chain (B.space.X i) m), c ∈ (Cochains.ordinary univ).space m :=
    fun _ _ _ _ _ => mem_univ _
  obtain ⟨b,hb,he⟩ : ∃ b ∈ (supported B E).node n i, fullBoundary _ n (a-b) = 0 := by
    cases n with
    | zero => exact ⟨0,Submodule.zero_mem _,rfl⟩
    | succ n =>
      obtain ⟨b,hb,he⟩ := q.fills n _ h a (all _ a) rfl
      refine ⟨b,hb,?_⟩
      change boundary _ n (a-b) = 0
      rw [map_sub,he,sub_self]
  obtain ⟨d,hd,y,_,e⟩ := q.onto n (a-b) (all _ _) he
  refine ⟨y,?_⟩
  rw [show a - boundary _ n y = d+b by rw [sub_eq_iff_eq_add,add_right_comm,← e,sub_add_cancel]]
  exact Submodule.add_mem _ hd hb

theorem representative (b : B.space.Betti k) :
    ∃ z : B.space.cycles k, B.space.classOf k z = b ∧ GeometricEvaluation.Tame B E z.val := by
  obtain ⟨t,rfl⟩ := Evaluation.onto B.space k b
  obtain ⟨p⟩ := (supported B E).shift_of_liftable (liftable B E)
  obtain ⟨z,hz,h,e⟩ := (supported B E).representative B.square p t.prop
  refine ⟨⟨z,hz⟩,?_,h⟩
  have he : B.space.project k t = B.space.project k ⟨z,hz⟩ := Quotient.sound e
  exact congrArg (B.space.identify k) he.symm

end SharpPeriods.GeometricIntegrals
