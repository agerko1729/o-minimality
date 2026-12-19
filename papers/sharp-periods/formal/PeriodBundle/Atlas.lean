module

public import PeriodBundle.Logarithmic
public import PeriodBundle.Stratum

@[expose] public section

/-!
# Flat bundles with local algebraic pairings
-/

namespace SharpPeriods.Bundle

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

open SharpLN SharpLN.LN SharpLN.Filtration Boxes AlgebraicChart Horizontal Volumes
open Stokes.Description
open Converse (Def)
open scoped Matrix

variable {j v k d : ℕ}

/-- The local frames of a connection in ambient coordinates on
a stratum. A state may store its fiber index. Only its pairing
and its transported coordinates are needed. -/
structure Atlas (j v : ℕ) where
  base : Set (Space j)
  State : Type
  fiber : Space j → Set State
  value : Space j → State → Space v
  Label : Type
  rank : Label → ℕ
  frame : ∀ i, Flat j (rank i)
  output : ∀ i, Space j → Rect v (rank i)
  regular : ∀ i, RegularMatrix (frame i).base (output i)
  vec : ∀ i, Space j → State → Horizontal.Vector (rank i)
  pairing : ∀ i, ∀ x ∈ (frame i).base, ∀ u ∈ fiber x, output i x *ᵥ vec i x u = value x u

namespace Atlas

variable (A : Atlas j v)

def Section (U : Set (Space j)) (f : Space j → A.State) :=
  ∀ i, ∀ x ∈ (A.frame i).base ∩ U,
    ∃ V, IsOpen V ∧ x ∈ V ∧ ∃ X, (A.frame i).Section V X ∧
      ∀ y ∈ (A.frame i).base ∩ U, y ∈ V → A.vec i y (f y) = X y

def travel (γ : unitInterval → Space j) (w : unitInterval → A.State) :=
  ∀ t, ∃ U, IsOpen U ∧ γ t ∈ U ∧ ∃ f, A.Section U f ∧ ∀ᶠ i in 𝓝 t, w i = f (γ i)

def stratum : Stratum j v := ⟨A.base,A.State,A.fiber,A.value,A.travel⟩

theorem branch (i : A.Label) {γ : unitInterval → Space j} {w : unitInterval → A.State}
    (hc : Continuous γ) (hg : ∀ t, γ t ∈ (A.frame i).base) (ht : A.travel γ w) :
    (A.frame i).Branch univ γ (fun t => A.vec i (γ t) (w t)) := by
  intro t _
  obtain ⟨U,hU,hu,f,hf,he⟩ := ht t
  obtain ⟨V,hV,hv,X,hX,h⟩ := hf i _ ⟨hg t,hu⟩
  refine ⟨V,hV,hv,X,hX,?_⟩
  rw [nhdsWithin_univ]
  filter_upwards [hc.continuousAt (hU.mem_nhds hu),hc.continuousAt (hV.mem_nhds hv),he] with p h₁ h₂ h₃
  exact h₃.symm ▸ h _ ⟨hg p,h₁⟩ h₂

def coordinates (i : A.Label) (L : Logarithmic (A.frame i)) : A.stratum.Coordinates (L.sheet (A.regular i)) where
  vec x := A.vec i (L.proj.base x)
  value x hx u hu := (L.computes _ hx _).trans (A.pairing i _ (L.proj.into hx) u hu)
  horizontal γ w hc hg _ ht := by
    have h : Continuous (L.proj.base ∘ γ) := continuous_iff_continuousAt.mpr fun t =>
      (L.proj.analytic _ (hg t)).continuousAt.comp hc.continuousAt
    exact (A.frame i).branch_pull L.proj.analytic L.proj.into (fun t _ => hg t)
      (A.branch i h (fun t => L.proj.into (hg t)) ht)

/-- At each point of the compactification choose an ambient frame,
an étale chart and a logarithmic gauge. All these choices can vary
from point to point. -/
def ProjectiveFrames := ∃ (m : ℕ) (Y : Projective m) (ι : A.base → Cyclic.Ambient m),
  (∀ y, ι y ∈ Y.space) ∧ ∀ x ∈ Y.space, ∃ (i : A.Label) (L : Logarithmic (A.frame i)),
    Nonempty (EtaleAt ι (L.sheet (A.regular i)) x)

theorem ProjectiveFrames.covered {A : Atlas j v} (h : A.ProjectiveFrames) :
    Covered A.base A.stratum.HasCoordinates := by
  obtain ⟨_,Y,ι,hi,hx⟩ := h
  refine etale_cover ι Y hi fun x h => ?_
  obtain ⟨i,L,he⟩ := hx _ h
  exact ⟨_,⟨A.coordinates i L⟩,he⟩

theorem ProjectiveFrames.definable {A : Atlas j v} (h : A.ProjectiveFrames)
    {U : Set (RealSpace (k+(j+j)))} {E : Set (RealSpace ((k+d)+(v+v)))} {V : RealSpace k → RealSpace d → Prop}
    (hU : Described (· ∈ U)) (hB : ∀ x p, related U x p → p ∈ A.base) (hE : Def Leaves E)
    (hs : A.stratum.Period U E V) : Def Leaves (Continuation.outputs (domain U) V) :=
  hs.definable hU hB hE h.covered

theorem ProjectiveFrames.graph {A : Atlas j v} (h : A.ProjectiveFrames)
    {U : Set (RealSpace (k+(j+j)))} {f : RealSpace k → Space v} (hU : Described (· ∈ U))
    (hB : ∀ x p, related U x p → p ∈ A.base) (hf : A.stratum.Single U f) : Def Leaves (Bundle.graph U f) :=
  hf.definable hU hB h.covered

end Atlas

end
end SharpPeriods.Bundle
