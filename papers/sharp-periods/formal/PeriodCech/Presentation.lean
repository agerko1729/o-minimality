module

public import PeriodCech.Given

@[expose] public section

/-!
# Constructing the ordinary period from a fiberwise Čech cocycle
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Transport
open Cycles.Size (height)
open Volumes (Signs)

variable {a m k N j : ℕ} {X : Type} [TopologicalSpace X]

namespace Family.Realization

variable {B : Bundle (RealSpace a) X} {U : Set (RealSpace a)}
  {F : Family B U m} {D : Diagram.Bundle (shape m) (RealSpace a)}
  (P : F.Realization D) (C : Diagram.Coordinates D)

/-- No cancellation certificate is needed for intersection arrows. -/
def geometry (small : C.Small k N) (guard : Signs U N)
    (loci : ∀ i, Signs ((C.frame i).incidence (D.locus i)) N) (maps : C.Maps U N) :
    Diagram.Geometry D k N where
  coords := C
  small := small
  valid := U
  guard := guard
  locus := loci
  maps := maps
  cancel _ ht := (P.fiber ht).cancel

end Family.Realization

/-- Geometric input for a relative Čech cocycle. Each intersection
can use its own coordinates and a finite collection of local forms.
The closedness equations need only hold at the slots used. -/
structure Presentation (a : ℕ) (X : Type) [TopologicalSpace X] (N j : ℕ) where
  bundle : Bundle (RealSpace a) X
  used : Set (RealSpace a)
  count : ℕ
  family : Family bundle used count
  diagram : Diagram.Bundle (shape count) (RealSpace a)
  realization : family.Realization diagram
  dimension : ℕ
  base : Diagram.Geometry diagram dimension (height N j)
  valid : used ⊆ base.valid
  forms : Diagram.Charted.Forms base.coords
  bounded : forms.Bounded dimension N j
  equations : ∀ t ∈ used, forms.Cocycle t dimension

namespace Presentation

variable (G : Presentation a X N j) {t : RealSpace a}

theorem exists_pairing (ht : t ∈ G.used) :
    ∃! v : (G.diagram.fiber t).H G.dimension → ℂ, G.forms.ambient.Evaluates t G.dimension v :=
  Diagram.Charted.Forms.pairing G.base G.forms (G.valid ht) (G.equations t ht)

def value (s : RealSpace a) : (G.diagram.fiber s).H G.dimension → ℂ :=
  if h : s ∈ G.used then (G.exists_pairing h).choose else fun _ => 0

theorem evaluates (ht : t ∈ G.used) : G.forms.ambient.Evaluates t G.dimension (G.value t) := by
  rw [value,dite_eq_left ht]
  exact (G.exists_pairing ht).choose_spec.1

def values : Values a X where
  bundle := G.bundle
  used := G.used
  count := G.count
  family := G.family
  diagram := G.diagram
  realization := G.realization
  dimension := G.dimension
  value := G.value
  linear _ ht := G.base.linear _ (G.valid ht) (G.evaluates ht)

def pairing := G.values.ordinary

def input : Diagram.Charted.Input G.values.total N j := ⟨G.base,G.forms,G.bounded⟩

theorem computes (ht : t ∈ G.used) : G.input.Computes t :=
  ⟨G.valid ht,(G.equations t ht).regular,G.evaluates ht⟩

end Presentation
end SharpPeriods.Cech
