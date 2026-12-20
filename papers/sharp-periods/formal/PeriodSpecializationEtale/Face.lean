module

public import PeriodSpecializationEtale.Cut

@[expose] public section

/-!
# Slicing removes exactly one coordinate
-/

namespace SharpPeriods.SpecializationEtale

open KaehlerDifferential Function

set_option autoImplicit false

noncomputable section

/-!
## The differential basis of a smooth coordinate slice
-/

section Dual

namespace Frame

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {ι : Type} [Fintype ι] [DecidableEq ι]
  (t : ι → A) (d : ι → Derivation k A A)
  (hd : ∀ i j, d i (t j) = if i=j then 1 else 0)
  (hs : Submodule.span A (Set.range fun j => D k A (t j)) = ⊤)

include hd in
theorem independent : LinearIndependent A (fun j => D k A (t j)) := by
  refine Fintype.linearIndependent_iff.mpr fun u hu i => ?_
  have he := congrArg (d i).liftKaehlerDifferential hu
  simpa [map_sum,map_smul,Derivation.liftKaehlerDifferential_comp_D,hd] using he

def ofDual : Frame k A ι where
  u := t
  basis := Module.Basis.mk (independent t d hd) hs.ge
  exact' := Module.Basis.mk_apply _ _

variable {n : ℕ} (F : Frame k A (Fin (n+1))) (c : k)

/-- Equation of the first relative coordinate on the graph of a section. -/
def equation := F.u 0 - algebraMap k A c

theorem normal : F.dual 0 (F.equation c) = 1 := by
  simp [equation,acts]

theorem tangent (j : Fin n) : F.dual j.succ (F.equation c) = 0 := by
  simp [equation,acts]

def value (j : Fin n) := project k (F.equation c) (F.u j.succ)

def deriv (j : Fin n) := descend (F.dual j.succ) (F.tangent c j)

theorem dual_cut (i j : Fin n) : F.deriv c i (F.value c j) = if i=j then 1 else 0 := by
  rw [deriv,value,descend_apply,acts]
  by_cases h : i = j <;> simp [h]

end Frame

end Dual

/-!
## Slicing removes exactly one coordinate
-/

section Face

namespace Frame

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
  {n : ℕ} (F : Frame k A (Fin (n+1))) (c : k)

theorem first : project k (F.equation c) (F.u 0) = algebraMap k (Cut (F.equation c)) c := by
  have h := project_self (k := k) (F.equation c)
  change project k (F.equation c) (F.u 0 - algebraMap k A c) = 0 at h
  rwa [map_sub,AlgHom.commutes,sub_eq_zero] at h

theorem span_cut :
    Submodule.span (Cut (F.equation c)) (Set.range fun j => D k (Cut (F.equation c)) (F.value c j)) = ⊤ := by
  let B := Cut (F.equation c)
  let P := Submodule.span B (Set.range fun j => D k B (F.value c j))
  let w := KaehlerDifferential.map k k A B
  have he : (⊤ : Submodule A (KaehlerDifferential k A)) ≤ (P.restrictScalars A).comap w := by
    rw [← F.span,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change KaehlerDifferential.map k k A B (D k A (F.u i)) ∈ P
    rw [map_D]
    change D k B (project k (F.equation c) (F.u i)) ∈ P
    induction i using Fin.cases with
    | zero => rw [first,Derivation.map_algebraMap]; exact P.zero_mem
    | succ j => exact Submodule.subset_span (Set.mem_range_self j)
  apply top_unique
  change (⊤ : Submodule B (KaehlerDifferential k B)) ≤ P
  rw [← span_range_derivation,Submodule.span_le]
  rintro _ ⟨y,rfl⟩
  obtain ⟨x,rfl⟩ := project_surjective (k := k) (F.equation c) y
  have hw := he (show D k A x ∈ ⊤ by trivial)
  change KaehlerDifferential.map k k A B (D k A x) ∈ P at hw
  rw [map_D] at hw
  exact hw

def face : Frame k (Cut (F.equation c)) (Fin n) :=
  ofDual (F.value c) (F.deriv c) (F.dual_cut c) (F.span_cut c)

end Frame

end Face

end
end SharpPeriods.SpecializationEtale
