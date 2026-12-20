module

public import PeriodRationalHodge.Fractions

@[expose] public section

/-!
# The real structure of a full Betti lattice is canonical
-/

noncomputable section

open Set Filter Function Module
open scoped Classical Topology

namespace SharpPeriods.RationalHodge

open Hodge
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {n : ℕ} {L : Set V}

abbrev Anti (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] :=
  V →ₛₗ[starRingEnd ℂ] W

def bar (n : ℕ) : Anti (Vec n) (Vec n) where
  toFun u i := star (u i)
  map_add' u v := funext fun i => star_add (u i) (v i)
  map_smul' a u := funext fun i => star_mul' a (u i)

theorem fixed (u : Fin n → ℤ) : bar n (intVector u) = intVector u := by
  funext i
  exact star_intCast (u i)

theorem determines (h : Full L) {σ : ℂ →+* ℂ} {f g : V →ₛₗ[σ] W} (e : EqOn f g L) : f = g := by
  obtain ⟨m,B,rfl⟩ := h
  apply ((Pi.basisFun ℂ (Fin m)).map B).ext
  intro i
  exact e ⟨Pi.basisFun ℤ (Fin m) i,congrArg B (integers_unit i)⟩

def Fixes (L : Set V) (f : Anti V V) := ∀ v ∈ L, f v = v

theorem real_structure (h : Full L) : ∃! f : Anti V V, Fixes L f := by
  obtain ⟨m,B,hL⟩ := h
  let p := B.toLinearMap.comp ((bar m).comp B.symm.toLinearMap)
  have e : Fixes L p := by
    rw [hL]
    rintro _ ⟨a,rfl⟩
    change B (bar m (B.symm (B (intVector a)))) = _
    rw [B.symm_apply_apply,fixed]
  exact ⟨p,e,fun _ he => determines ⟨m,B,hL⟩ fun x hx => (he x hx).trans (e x hx).symm⟩

def conjugate (h : Full L) := (real_structure h).choose

theorem conjugate_mem (h : Full L) : Fixes L (conjugate h) := (real_structure h).choose_spec.1

end SharpPeriods.RationalHodge
