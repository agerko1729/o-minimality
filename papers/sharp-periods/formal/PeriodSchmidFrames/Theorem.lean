module

public import PeriodSchmidFrames.Exponential

@[expose] public section

/-!
# Pure period maps on the weight quotients in any monodromy frame
-/

noncomputable section

namespace SharpPeriods.SchmidFrames

open Set Function Matrix Filter
open Exponential (Mat)
open Hodge (Vec upper CoverFrame)
open scoped Classical ComplexOrder Matrix.Norms.Operator Topology
set_option autoImplicit false

variable {X : Type*} {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {R : ℕ} {M : Mat R} (Y : CoverFrame V M)


structure Claims : Prop where
  deck : ∀ {X : Type} [TopologicalSpace X] {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {R : ℕ} {M : Mat R} (Y : CoverFrame V M) {A : Hodge.Germs V} {test : (ℂ → X) → ℂ → Prop} {l r : ℕ}
    (F : Hodge.Variation A test l) (i : Fin l) {L U : Submodule ℂ (Vec R)} (B : SchmidCoordinates.Frame L U r)
    (h : Moving Y F i (L := L) (U := U)) {N : Mat r},NormedSpace.exp N=B.matrix M.mulVecLin →
    SchmidPure.Deck (h.pure B).flag N
  quotient : ∀ {R r : ℕ} {L U : Submodule ℂ (Vec R)} (B : SchmidCoordinates.Frame L U r) {A : Mat R},
    IsNilpotent A → BoundaryTransport.Preserves L A → BoundaryTransport.Preserves U A →
    ∀ (w : ℂ) (v : Vec R),v∈U → B.q (v ᵥ* BoundaryDisc.power A w)=NormedSpace.exp (w • induced B A) *ᵥ B.q v

theorem verified : Claims := by
  constructor
  · intro X _ V _ _ R M Y A test l r F i L U B h N t
    exact h.deck B t
  intro R r L U B A a l u w v t
  exact projected B a l u w t


end SharpPeriods.SchmidFrames
