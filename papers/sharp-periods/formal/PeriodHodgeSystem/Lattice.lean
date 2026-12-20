module

public import PeriodHodgeSystem.Cover
public import PeriodHodge.Integral

@[expose] public section

/-!
# Integral monodromy from locally constant lattice membership
-/

noncomputable section

open Set Filter Matrix Module SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.Hodge

def intVector {r : ℕ} (a : Fin r → ℤ) : Vec r := fun i => a i

/-- The Betti lattice has a ℤ-basis which complexifies to a basis
of the fiber. The ℤ-rank equals the complex dimension. -/
def Full {E : Type*} [AddCommGroup E] [Module ℂ E] (L : Set E) : Prop :=
  ∃ (k : ℕ) (B : Vec k ≃ₗ[ℂ] E), L = Set.range (fun a => B (intVector a))

private theorem integral_in_frame {E : Type*} [AddCommGroup E] [Module ℂ E] {L : Set E}
    {r : ℕ} {M : Mat r} (b : Vec r ≃ₗ[ℂ] E) (hL : Full L)
    (h : ∀ v, b v ∈ L → b (M *ᵥ v) ∈ L) : IntegralMatrix M := by
  classical
  obtain ⟨k, B, he⟩ := hL
  have hr : k = r := by simpa [Vec] using (B.trans b.symm).finrank_eq
  subst k
  let e := B.trans b.symm
  let T := LinearMap.toMatrix' e.toLinearMap
  have ht (v) : T *ᵥ v = e v := LinearMap.toMatrix'_mulVec _ _
  have hb (v) : b (T *ᵥ v) = B v := by rw [ht]; exact b.apply_symm_apply _
  have hu : IsUnit T := mulVec_injective_iff_isUnit.mp (by
    intro a c hc
    exact e.injective (by simpa only [ht] using hc))
  have col (j : Fin r) : ∃ a : Fin r → ℤ, M *ᵥ T.col j = T *ᵥ intVector a := by
    have hj : b (T.col j) ∈ L := by
      rw [he, ← mulVec_single_one, hb]
      refine ⟨Pi.single j 1, congrArg B ?_⟩
      ext i
      simp [intVector, Pi.single_apply]
    obtain ⟨a, ha⟩ := he ▸ h _ hj
    exact ⟨a, b.injective (ha.symm.trans (hb _).symm)⟩
  choose a ha using col
  refine ⟨T, fun i j => a j i, hu, ?_⟩
  ext i j
  exact congrFun (ha j) i

variable {X : Type*} {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {l r : ℕ} {M : Mat r}

theorem CoverFrame.integral (Y : CoverFrame V M) (L : ∀ x, Set (V x))
    (h : Y.parallel (fun x v => v ∈ L x)) (hL : Full (L (Y.p Complex.I))) :
    IntegralMatrix M :=
  integral_in_frame (Y.b _) hL (fun v => (Y.invariant h i_upper v).mpr)

end SharpPeriods.Hodge
