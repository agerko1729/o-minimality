module

public import PeriodRelativeBettiMonodromy.Endpoint

@[expose] public section

/-!
# Homeomorphisms of topological pairs varying jointly in the base
-/

noncomputable section

namespace SharpPeriods.BettiModel

open Set Function CategoryTheory RelativeBetti Cycles.Transport unitInterval
open scoped Topology
set_option autoImplicit false

variable {S X Y Z : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]


abbrev Graph (F : Family S X) := {z : S × X // z.2∈F.bundle.locus z.1}

structure Model (F : Family S X) (G : Family S Y) where
  fiber : ∀ s,F.bundle.space s ≃ₜ G.bundle.space s
  boundary : ∀ s z,z.val∈F.bundle.boundary s ↔ (fiber s z).val∈G.bundle.boundary s
  forward : Continuous (fun z : Graph F => (fiber z.val.1 ⟨z.val.2,z.2⟩).val)
  backward : Continuous (fun z : Graph G => ((fiber z.val.1).symm ⟨z.val.2,z.2⟩).val)

variable {F : Family S X} {G : Family S Y}
namespace Model
variable (e : Model F G)

def symm : Model G F where
  fiber s := (e.fiber s).symm
  boundary s z := by rw [e.boundary,Homeomorph.apply_symm_apply]
  forward := e.backward
  backward := e.forward

def map (s : S) : F.bundle.fiber s ≅ G.bundle.fiber s := ofHomeomorph (e.fiber s) (e.boundary s)
def pair (s : S) : F.pair s ≅ G.pair s := ((F.iso s).trans (e.map s)).trans (G.iso s).symm
def act (k : ℕ) (s : S) : G.V k s ≃ₗ[ℂ] F.V k s :=
  ((singular k).mapIso (e.pair s)).toLinearEquiv.dualMap

theorem pull (k : ℕ) (s : S) (v : G.V k s) :
    e.act k s v=RelativeBetti.pull k (e.pair s).hom v := rfl

theorem integral (k : ℕ) (s : S) (v : G.V k s) :
    e.act k s v∈lattice (F.pair s) k ↔ v∈lattice (G.pair s) k := by
  constructor
  · intro h
    have c := integral_pull k (e.pair s).inv h
    change (e.act k s).symm (e.act k s v)∈_ at c
    rwa [LinearEquiv.symm_apply_apply] at c
  exact integral_pull k (e.pair s).hom

theorem joint {p : Z → S} {u : Z → X} (hp : Continuous p) (hu : Continuous u)
    (h : ∀ z,u z∈F.bundle.locus (p z)) : Continuous (fun z => (e.fiber (p z) ⟨u z,h z⟩).val) :=
  e.forward.comp ((hp.prodMk hu).subtype_mk h)
end Model


end SharpPeriods.BettiModel
