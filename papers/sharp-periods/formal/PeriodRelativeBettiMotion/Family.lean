module

public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Constructions

@[expose] public section

/-!
# Families of homeomorphisms with joint continuity in both directions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Motion

open Set Filter
open scoped Topology

structure Action (B E : Type) [TopologicalSpace B] [TopologicalSpace E] where
  e : B → E ≃ E
  forward : Continuous (fun p : B × E => e p.1 p.2)
  reverse : Continuous (fun p : B × E => (e p.1).symm p.2)

namespace Action

variable {B E P Y : Type} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace P] [TopologicalSpace Y]

def id : Action B E := ⟨fun _ => Equiv.refl E,continuous_snd,continuous_snd⟩

variable (F G : Action B E)

def homeo (b : B) : E ≃ₜ E :=
  ⟨F.e b,F.forward.comp (continuous_const.prodMk continuous_id),
    F.reverse.comp (continuous_const.prodMk continuous_id)⟩

def inverse : Action B E := ⟨fun b => (F.e b).symm,F.reverse,F.forward⟩

theorem apply {b : P → B} {z : P → E} (hb : Continuous b) (hz : Continuous z) :
    Continuous (fun p => F.e (b p) (z p)) := F.forward.comp (hb.prodMk hz)

theorem back {b : P → B} {z : P → E} (hb : Continuous b) (hz : Continuous z) :
    Continuous (fun p => (F.e (b p)).symm (z p)) := F.reverse.comp (hb.prodMk hz)

def trans : Action B E :=
  ⟨fun b => (F.e b).trans (G.e b),G.apply continuous_fst F.forward,F.back continuous_fst G.reverse⟩

def reindex {b : P → B} (hb : Continuous b) : Action P E :=
  ⟨fun p => F.e (b p),F.apply (hb.comp continuous_fst) continuous_snd,
    F.back (hb.comp continuous_fst) continuous_snd⟩

def conjugate (v : E ≃ₜ Y) : Action B Y :=
  ⟨fun b => v.symm.toEquiv.trans ((F.e b).trans v.toEquiv),
    v.continuous.comp (F.apply continuous_fst (v.symm.continuous.comp continuous_snd)),
    v.continuous.comp (F.back continuous_fst (v.symm.continuous.comp continuous_snd))⟩

/-- The change on the second coordinate depends on the source
value of the first coordinate. -/
def triangular (L : Action (B × E) Y) : Action B (E × Y) where
  e b := {
    toFun := fun p => (F.e b p.1,L.e (b,p.1) p.2)
    invFun := fun p => ((F.e b).symm p.1,(L.e (b,(F.e b).symm p.1)).symm p.2)
    left_inv := by intro p; simp
    right_inv := by intro p; simp }
  forward := (F.apply continuous_fst (continuous_fst.comp continuous_snd)).prodMk
    (L.apply (continuous_fst.prodMk (continuous_fst.comp continuous_snd)) (continuous_snd.comp continuous_snd))
  reverse :=
    let h := F.back continuous_fst (continuous_fst.comp continuous_snd)
    h.prodMk (L.back (continuous_fst.prodMk h) (continuous_snd.comp continuous_snd))

end Action

end SharpPeriods.RelativeBetti.Motion
