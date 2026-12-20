module

public import PeriodMonodromyHom.Orthogonal

@[expose] public section

/-!
# Invariant Hodge subspaces have invariant complements even for an indefinite polarization
-/

noncomputable section

namespace SharpPeriods.MonodromyHom

open Set Function Module
open scoped Classical
set_option autoImplicit false
variable {V U E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup E] [Module ℂ E]

open Matrix
open Hodge (Vec gram)
open Exponential (Mat)
open scoped ComplexOrder
variable {r n : ℕ} {Q : Mat r} {P : ℕ → Mat r} {A : Submodule ℂ (Vec r)}
def Stable (A : Submodule ℂ (Vec r)) (n : ℕ) (P : ℕ → Mat r) := ∀j≤n,∀x∈A,P j *ᵥ x∈A
theorem Stable.layers (s : Stable A n P) (c : ℕ → ℝ) {v : Vec r} (a : v∈A) :
    Hodge.layers n P c *ᵥ v∈A := by
  have t (x : Vec r) (h : x∈A) (y : ℝ) : y • x∈A := A.smul_mem (y:ℂ) h
  rw [Hodge.layers,add_mulVec,smul_mulVec,one_mulVec,sum_mulVec]
  refine A.add_mem (t _ a _) (A.sum_mem fun i b => ?_)
  rw [smul_mulVec]
  exact t _ (s _ (Finset.mem_range.mp b) _ a) _

theorem complement (s : Stable A n P) (p : Hodge.Polarized n Q P) : IsCompl A (tests Q A).ker := by
  let f := tests Q A
  have w : finrank ℂ f.range≤finrank ℂ A := by
    have a := Submodule.finrank_le f.range
    rwa [finrank_fintype_fun_eq_card,Fintype.card_fin] at a
  apply (Submodule.isCompl_iff_disjoint _ _ (by rw [←f.finrank_range_add_finrank_ker];exact Nat.add_le_add_right w _)).mpr
  apply disjoint_iff_inf_le.mpr
  rintro x ⟨h,b⟩
  change x=0
  by_contra y
  have z := (kills x).mp b _ (s.layers Hodge.parity h)
  rw [gram,mulVec_mulVec] at z
  exact ne_of_gt (p.pos.dotProduct_mulVec_pos y) z

theorem polarized (s : Stable A n P) (p : Hodge.Polarized n Q P) (g : Vec r ≃ₗ[ℂ] Vec r)
    (t : ∀x y,gram Q (g x) (g y)=gram Q x y) (h : MapsTo g A A) : Split g A := by
  have a : A.map g.toLinearMap=A := Submodule.eq_of_le_of_finrank_eq
    (Submodule.map_le_iff_le_comap.mpr h) (g.finrank_map_eq _)
  refine ⟨_,complement s p,fun x b => (kills _).mpr (fun y v => ?_)⟩
  rw [←a] at v
  obtain ⟨z,u,rfl⟩ := v
  exact (t x z).trans ((kills _).mp b _ u)


end SharpPeriods.MonodromyHom
