module

public import PeriodHodgeWeights.Quotients

@[expose] public section

/-!
# Unimodularity of changes of integral quotient coordinates
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeWeights

open Hodge Matrix
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {L : Set V} {W : Submodule ℂ V} {r : ℕ}

variable {a b : V →ₗ[ℂ] Vec r} {c : Vec r →ₗ[ℂ] Vec r}

theorem integral_det (ha : Coordinates L W a) (hb : Coordinates L W b)
    (h : ∀ v, c (a v) = b v) : ∃ n : ℤ, (LinearMap.toMatrix' c).det = (n : ℂ) := by
  have col (j : Fin r) : ∃ v : Fin r → ℤ, intVector v = c (Pi.single j 1) := by
    have hj : Pi.single j 1 ∈ a '' L := by
      rw [ha.integers]
      refine ⟨Pi.single j 1,?_⟩
      ext i
      simp [intVector,Pi.single_apply]
    obtain ⟨x,hx,he⟩ := hj
    change c (Pi.single j 1) ∈ range intVector
    exact hb.integers ▸ (show c (Pi.single j 1) ∈ b '' L from ⟨x,hx,by rw [← he,h]⟩)
  choose v hv using col
  let B : Matrix (Fin r) (Fin r) ℤ := fun i j => v j i
  have he : (Int.castRingHom ℂ).mapMatrix B = LinearMap.toMatrix' c := by
    ext i j
    exact congrFun (hv j) i
  exact ⟨B.det,he ▸ ((Int.castRingHom ℂ).map_det B).symm⟩

theorem unimodular (ha : Coordinates L W a) (hb : Coordinates L W b) :
    ∃ T : Matrix (Fin r) (Fin r) ℂ, T.det * T.det = 1 ∧ ∀ v, T *ᵥ a v = b v := by
  obtain ⟨f,hf⟩ := factor ha hb
  obtain ⟨g,hg⟩ := factor hb ha
  have e : f.comp g = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨v,rfl⟩ := hb.onto x
    rw [LinearMap.comp_apply,hg,hf,LinearMap.id_apply]
  have h := congrArg (fun m => (LinearMap.toMatrix' m).det) e
  rw [LinearMap.toMatrix'_comp,Matrix.det_mul,LinearMap.toMatrix'_id,Matrix.det_one] at h
  obtain ⟨u,hu⟩ := integral_det ha hb hf
  obtain ⟨v,hv⟩ := integral_det hb ha hg
  refine ⟨LinearMap.toMatrix' f,?_,fun x => (LinearMap.toMatrix'_mulVec _ _).trans (hf x)⟩
  rw [hu,hv] at h
  have he : u * v = 1 := by exact_mod_cast h
  rw [hu]
  rcases Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨v,he⟩) with rfl | rfl <;> norm_num

end SharpPeriods.HodgeWeights
