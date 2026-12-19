module

public import PeriodSchemes.Chart
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

@[expose] public section

/-!
# Affine intersections for schemes with affine diagonal
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open TopologicalSpace CategoryTheory.Limits

variable {X : Space} {m : ℕ}

def Chart.fromOpen (U : X.left.Opens) (hU : IsAffineOpen U) : Chart X :=
  Chart.ofSpec _ hU.fromSpec

theorem Chart.support_open_eq (U : X.left.Opens) (hU : IsAffineOpen U) :
    (Chart.fromOpen U hU).support = U := hU.range_fromSpec

namespace Cover

variable (C : Cover X m)

def sectionAt (s : Finset (Fin m)) : X.left.Opens := ⨅ i : s, (C.chart i).enter.left.opensRange

theorem mem_section (s : Finset (Fin m)) (x : X.left) :
    x ∈ C.sectionAt s ↔ ∀ i ∈ s, x ∈ (C.chart i).support := by
  change x ∈ (↑(⨅ i : s, (C.chart i).enter.left.opensRange) : Set X.left) ↔ _
  rw [Opens.coe_iInf,mem_iInter]
  exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h _ i.2⟩

theorem section_mono {s t : Finset (Fin m)} (h : s ⊆ t) : C.sectionAt t ≤ C.sectionAt s :=
  fun x hx => (C.mem_section s x).mpr (fun i hi => (C.mem_section t x).mp hx i (h hi))

theorem section_affine [IsAffineHom (pullback.diagonal X.hom)] {s : Finset (Fin m)}
    (hs : s.Nonempty) : IsAffineOpen (C.sectionAt s) := by
  let _ : Nonempty s := hs.to_subtype
  have he {U V : X.left.Opens} (hu : IsAffineOpen U) (hv : IsAffineOpen V) : IsAffineOpen (U ⊓ V) :=
    isAffineHom_diagonal_iff.mp (inferInstance : IsAffineHom (pullback.diagonal X.hom))
      ⊤ (isAffineOpen_top _) U (by simp) V (by simp) hu hv
  exact InfClosed.iInf_mem_of_nonempty (s := Set.ofPred IsAffineOpen) (fun _ h _ k => he h k)
    (fun i : s => isAffineOpen_opensRange (C.chart i).enter.left)

end Cover
end SharpPeriods.Schemes
