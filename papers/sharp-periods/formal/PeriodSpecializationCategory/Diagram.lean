module

public import PeriodSpecializationBoundary.Theorem
public import PeriodSpecializationCategory.Realization

@[expose] public section

/-!
# Vanishing and nearby objects with an actual variation arrow
-/

namespace SharpPeriods.SpecializationCategory

open CategoryTheory Limits SpecializationModules SpecializationCycles SpecializationEtale

set_option autoImplicit false

noncomputable section

/-!
## Fixed order and weight filtrations on every differential module
-/

section Order

variable {A : Type} [CommRing A] [Algebra ℂ A] (P : Differential A)

/-- The order filtration is coherent and exhaustive. We translate
the finite weight filtration to start at zero. -/
structure Filtrations where
  order : Specialization.Coherent A P.sections
  first : ∀ d p, Set.MapsTo (P.connection.apply d) (order.F p) (order.F (p+1))
  weight : ℕ → Submodule A P.sections
  bottom : weight 0 = ⊥
  increasing : Monotone weight
  finite : ∃ k, weight k = ⊤
  stable : ∀ d k, Set.MapsTo (P.connection.apply d) (weight k) (weight k)

variable {P} {g : A} {d : Derivation ℂ A A} {hd : d g = 1}

/-- Specialization uses the same two filtrations for every equation. -/
structure Matches (F : Filtrations P) (V : Specializable P g d hd) : Prop where
  order : V.graph.H = F.order
  weight : ∀ k (x : Specialization.Jets P.sections), (∃ n, Specialization.Jets.degree x n) →
    (x ∈ V.weights.W k ↔ ∀ j, x j ∈ F.weight k)

/-- Only smooth affine complex rings are used. -/
abbrev Family := ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A], Realization A

def Member (D : Family) : SpecializationModules.Class :=
  fun {A} _ _ P => ∃ (h : Algebra.Smooth ℂ A) (p : (@D A _ _ h).objects), (@D A _ _ h).underlying p = P

theorem member (D : Family) [Algebra.Smooth ℂ A] (p : (D A).objects) :
    Member D ((D A).underlying p) := ⟨inferInstance,p,rfl⟩

end Order

/-!
## Vanishing and nearby objects with an actual variation arrow
-/

section Diagram

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : Differential A}
  (F : Filtrations P) (g : A) (d : Derivation ℂ A A) (hd : d g = 1)
  (C : Realization (Cut g))

/-- Underlying left differential modules of the unipotent
vanishing object and the nearby object with Tate shift. -/
structure Diagram where
  graph : Specializable P g d hd
  compatible : Matches F graph
  vanishing : C.objects
  nearby : C.objects
  supported : Diagonal graph (C.underlying vanishing) (C.underlying nearby)
  variation : vanishing ⟶ nearby
  acts : (C.arrow variation).map = supported.var

namespace Diagram

variable {F g d hd C} (W : Diagram F g d hd C)

def ker : Kernel W.supported.var (C.underlying (kernel W.variation)) := W.acts ▸ C.ker W.variation

def coker : Cokernel W.supported.var (C.underlying (cokernel W.variation)) := W.acts ▸ C.coker W.variation

theorem restriction [Algebra.Smooth ℂ A] : Pullback (project ℂ g) P (C.underlying (cokernel W.variation)) :=
  W.coker.pullback W.supported

def supportedPart [IsNoetherianRing A] : TorOne P g (C.underlying (kernel W.variation)) :=
  W.ker.tor W.supported

theorem ordinary [Module.Finite A P.sections] : Slice P g d hd (C.underlying W.nearby) :=
  SpecializationCycles.ordinary W.graph W.supported.near

end Diagram

end Diagram

end
end SharpPeriods.SpecializationCategory
