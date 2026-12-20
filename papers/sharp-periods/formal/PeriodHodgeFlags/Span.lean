module

public import PeriodHodgeFlags.Normalization

@[expose] public section

/-!
# Change of frame and invariance of homogeneous coordinates
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeFlags

open Hodge
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n r : ℕ}
  (E : Module.Basis (Fin n) ℂ V) (b : Fin r → V)

abbrev span := Submodule.span ℂ (range b)

theorem containment (v : Fin r → V) (T : Matrix (Fin r) (Fin r) ℂ)
    (h : ∀ j,T.mulVec (row E b j) = row E v j) : span v ≤ span b := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  have he : v i = ∑ j,T i j • b j := by
    apply E.equivFun.injective
    funext k
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← component]
    exact (congrFun (h k) i).symm
  rw [he]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))

theorem normalized (f : Fin r → Fin n) (h : plucker E b f ≠ 0) : span (vector E b f) = span b := by
  apply le_antisymm
  · apply containment E b _ (LinearMap.toMatrix' (normalize E b f))
    exact fun j => (LinearMap.toMatrix'_mulVec _ _).trans (compute E b f j)
  exact containment E _ _ _ (reverse E b f h)

theorem change (v : Fin r → V) (hb : LinearIndependent ℂ b) (hv : LinearIndependent ℂ v)
    (hs : span v ≤ span b) : ∃ c : ℂ,c ≠ 0 ∧ plucker E v = c • plucker E b := by
  let B := Module.Basis.span hb
  let t (i : Fin r) : span b := ⟨v i,hs (Submodule.subset_span (mem_range_self i))⟩
  let A : Matrix (Fin r) (Fin r) ℂ := fun i => B.equivFun (t i)
  have he (i) : v i = ∑ j,A i j • b j := by
    have he := congrArg (span b).subtype (B.sum_repr (t i)).symm
    simp only [map_sum,map_smul,Submodule.subtype_apply,B,Module.Basis.coe_span_apply] at he
    exact he
  have hd (f) : matrix E v f = A * matrix E b f := by
    ext i j
    simp only [Matrix.mul_apply,matrix_eq,he,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have eq (f) : plucker E v f = A.det * plucker E b f := by rw [plucker,hd,Matrix.det_mul]; rfl
  obtain ⟨f,hf⟩ := pivot E v hv
  rw [eq] at hf
  exact ⟨A.det,left_ne_zero_of_mul hf,funext eq⟩

end SharpPeriods.HodgeFlags
