module

public import Speissegger.COne.Conclusions

@[expose] public section

/-!
# Further parameters in the common expansion

A change of parameter need only be definable in the
common expansion. No continuity or subanalyticity is
needed of this change, or of the masks and sections.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.COne

set_option autoImplicit false

variable {A Q F : Type}

def parameterMap (p : Q → A) (w : Q × F) := (p w.1,w.2)

theorem pull_indicator [Zero F] (p : Q → A) (V : A × F → F) (D : Set (A × F)) :
    D.indicator V ∘ parameterMap p = (parameterMap p ⁻¹' D).indicator (V ∘ parameterMap p) := by
  funext w
  by_cases h : parameterMap p w ∈ D <;> simp [h]

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {p : Q → A} {L : Set Atom}

theorem parameterMap_definable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hp : DefMap L univ p) : DefMap L univ (parameterMap (F := F) p) :=
  (DefMap.var.fst.map hp).pair DefMap.var.snd

theorem pull_monotone {V : A × Plane → Plane} (h : Recovery.MonotoneFamily L V)
    (hp : DefMap L univ p) : Recovery.MonotoneFamily L (V ∘ parameterMap p) := by
  intro E _ _ _ f D hf hD i
  exact h (hf.map hp) hD i

section Plane

variable {V : A × Plane → Plane} {D : Set (A × Plane)} {W H : Set (Q × Plane)}

theorem pulled_marks (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V)
    (hp : DefMap sourceAtoms univ p) (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hc : ∀ q, IsPreconnected (sliceAt W q)) (hd : ∀ q, Disjoint (sliceAt H q) (sliceAt W q)) :
    Definable sourceAtoms (Returns.markedReturns (V ∘ parameterMap p)
      (W ∩ parameterMap p ⁻¹' D) (H ∩ parameterMap p ⁻¹' D)) := by
  rw [← marks_domain,← pull_indicator]
  exact global_marks source_tests (pull_monotone (monotone_family hv hr) hp)
    (fun q => hr.extended (p q)) ((parameterMap_definable hp).map (indicator_definable hv.definable)) hw hh hc hd

theorem pulled_returns (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V)
    (hp : DefMap sourceAtoms univ p) (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hc : ∀ q, IsPreconnected (sliceAt W q)) (hd : ∀ q, Disjoint (sliceAt H q) (sliceAt W q)) :
    Definable sourceAtoms (Returns.returns (V ∘ parameterMap p)
      (W ∩ parameterMap p ⁻¹' D) (H ∩ parameterMap p ⁻¹' D)) :=
  Returns.returns_definable_of_marks (pulled_marks hv hr hp hw hh hc hd)

end Plane

namespace Spherical

open Speissegger.Sphere

variable {V : A × Space → Space} {D : Set (A × Space)} {W H : Set (Q × Space)}

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
theorem projected_pull (p : Q → A) (V : A × Space → Space) :
    projected univ (V ∘ parameterMap p) = projected univ V ∘ parameterMap (parameterMap p) := by
  rw [projected_mask,projected_mask,pull_indicator]
  rfl

theorem ProjectedData.pull (h : ProjectedData V) (hp : DefMap sourceAtoms univ p) :
    ProjectedData (V ∘ parameterMap p) := by
  have hf := parameterMap_definable (F := Space) hp
  refine ⟨fun q => h.tangent (p q),?_,?_,?_⟩
  · rw [projected_pull]
    exact (parameterMap_definable hf).map h.defined
  · rw [projected_pull]
    exact fun q => h.regular (parameterMap p q)
  rw [projected_pull]
  exact pull_monotone h.monotone hf

theorem pulled_marks (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V)
    (hp : DefMap sourceAtoms univ p) (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hs : ∀ w ∈ W, w.2 ∈ globe) (hc : ∀ q, IsPreconnected (sliceAt W q))
    (hd : ∀ q, Disjoint (sliceAt H q) (sliceAt W q)) :
    Definable sourceAtoms (Sphere.markedReturns (V ∘ parameterMap p)
      (W ∩ parameterMap p ⁻¹' D) (H ∩ parameterMap p ⁻¹' D)) := by
  rw [← marks_domain,← pull_indicator]
  exact ((projections hv hr).pull hp).marks hw hh hs hc hd

theorem pulled_returns (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V)
    (hp : DefMap sourceAtoms univ p) (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hs : ∀ w ∈ W, w.2 ∈ globe) (hc : ∀ q, IsPreconnected (sliceAt W q))
    (hd : ∀ q, Disjoint (sliceAt H q) (sliceAt W q)) :
    Definable sourceAtoms (Sphere.returns (V ∘ parameterMap p)
      (W ∩ parameterMap p ⁻¹' D) (H ∩ parameterMap p ⁻¹' D)) :=
  Sphere.returns_of_marks (pulled_marks hv hr hp hw hh hs hc hd)

end Spherical

end Speissegger.COne
