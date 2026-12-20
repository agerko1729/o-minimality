module

public import PeriodSchmidCoordinates.Frame

@[expose] public section

/-!
# An adapted frame for the shifted monodromy filtration
-/

noncomputable section

namespace SharpPeriods.SchmidCoordinates

open Set Function Module Matrix
open Exponential (Mat)
open Hodge (Vec)
open SchmidScale (weight)
open scoped Classical
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V] {r : ℕ}
  {L U : Submodule ℂ V} {M : ℤ → Submodule ℂ V}


def Aligned (B : Frame L U r) (d : Fin r → ℤ) (c : ℤ) (M : ℤ → Submodule ℂ V) :=
  ∀ k,B.layer (M (c+k))=weight d k

theorem frame [Module.Finite ℂ V] (u : L≤U) (m : Monotone M) {a b : ℤ}
    (ha : M a=⊥) (hb : M b=⊤) (c : ℤ) :
    ∃ (r : ℕ) (B : Frame L U r) (d : Fin r → ℤ),Aligned B d c M := by
  let P := L.comap U.subtype
  let Y := fun k => ((M (c+k)).comap U.subtype).map P.mkQ
  have t : Monotone Y := fun _ _ h => Submodule.map_mono (Submodule.comap_mono (m (by omega)))
  have low : Y (a-c)=⊥ := by simp [Y,ha]
  have high : Y (b-c)=⊤ := by simp [Y,hb]
  obtain ⟨E,d,h⟩ := coordinates t low high
  let f := E.toLinearMap.comp P.mkQ
  obtain ⟨q,p⟩ := f.exists_extend
  have qeq (v : U) : q v.val=E (P.mkQ v) := LinearMap.congr_fun p v
  obtain ⟨s,e⟩ := f.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (E.surjective.comp P.mkQ_surjective))
  have ker (v : V) (w : v∈U) : q v=0 ↔ v∈L := by
    rw [qeq ⟨v,w⟩,map_eq_zero_iff _ E.injective]
    exact Submodule.Quotient.mk_eq_zero P
  let B : Frame L U _ :=
    ⟨u,q,U.subtype.comp s,fun x => (s x).property,fun x => (qeq (s x)).trans (LinearMap.congr_fun e x),ker⟩
  refine ⟨_,B,d,fun k => le_antisymm ?_ ?_⟩
  · rintro _ ⟨v,⟨vU,w⟩,rfl⟩
    change q v∈weight d k
    rw [qeq ⟨v,vU⟩,← h]
    exact ⟨⟨v,vU⟩,w,rfl⟩
  intro x hx
  have z := (h k (E.symm x)).mpr (by rwa [E.apply_symm_apply])
  obtain ⟨v,w,t⟩ := z
  refine ⟨v.val,⟨v.property,w⟩,?_⟩
  change q v.val=x
  rw [qeq,t,E.apply_symm_apply]


end SharpPeriods.SchmidCoordinates
