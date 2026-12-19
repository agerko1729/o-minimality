module

public import PeriodBundle.Continuation

@[expose] public section

/-!
# Single-valued period functions on algebraic strata
-/

namespace SharpPeriods.Bundle

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Transport, fiberwise pairings and local trivializations
-/

section Stratum

open SharpLN SharpLN.LN SharpLN.Filtration Boxes AlgebraicChart Horizontal Volumes
open Stokes.Description
open Converse (Def)
open scoped Matrix

variable {j v k d : ℕ}

/-- States in different fibers can be represented in a disjoint
union. No global frame is chosen. `travel` is the transport law
on the ordinary stratum. -/
structure Stratum (j v : ℕ) where
  base : Set (Space j)
  State : Type
  fiber : Space j → Set State
  value : Space j → State → Space v
  travel : (unitInterval → Space j) → (unitInterval → State) → Prop

namespace Stratum

variable (S : Stratum j v) (P : Sheet j v)

/-- A coordinate expression of the transported sections. This
is the original equation on the stratum, before any disc
rescaling, extension or spectral decomposition. -/
structure Coordinates where
  vec : Space (P.n+P.a) → S.State → Horizontal.Vector P.r
  value : ∀ x ∈ P.chart.good, ∀ u ∈ S.fiber (P.base x),
    P.result x (vec x u) = S.value (P.base x) u
  horizontal : ∀ (γ : unitInterval → Space (P.n+P.a)) (u : unitInterval → S.State), Continuous γ →
    (∀ t, γ t ∈ P.chart.good) → (∀ t, u t ∈ S.fiber (P.base (γ t))) → S.travel (P.base ∘ γ) u →
    P.connection.Branch univ γ (fun t => vec (γ t) (u t))

def HasCoordinates := Nonempty (S.Coordinates P)

variable (U : Set (RealSpace (k+(j+j)))) (E : Set (RealSpace ((k+d)+(v+v))))
  (V : RealSpace k → RealSpace d → Prop)

/-- The initial class is common to all paths starting at the same
point. The pathwise endpoint vector need not be unique. -/
def Period := ∀ x p, related U x p → ∃ c ∈ S.fiber p,
  ∀ (γ : unitInterval → RealSpace k) (δ : unitInterval → Space j),
    Continuous γ → Continuous δ → γ 0 = x → δ 0 = p → (∀ t, related U (γ t) (δ t)) →
    ∃ w : unitInterval → S.State, (∀ t, w t ∈ S.fiber (δ t)) ∧ w 0 = c ∧ S.travel δ w ∧
      ∀ y, read E (γ 1) (S.value (δ 1) (w 1)) y ↔ V (γ 1) y

variable {S P U E V}

theorem Coordinates.continues (F : S.Coordinates P) (h : S.Period U E V) : P.Continues U E V := by
  intro x hx
  obtain ⟨c,_,hc⟩ := h _ _ hx.2
  refine ⟨F.vec (Grid.join x) c,fun y γ hγ => ?_⟩
  let a : unitInterval → RealSpace k := fun t => initial (γ t)
  let b : unitInterval → Space (P.n+P.a) := fun t => Grid.join (γ t)
  have ha : Continuous a := continuous_pi fun i => (continuous_apply _).comp γ.continuous
  have hb : Continuous b := Grid.join_continuous.comp γ.continuous
  have hp : Continuous (P.base ∘ b) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have he : ContinuousAt P.base (b t) := continuousAt_pi.mpr fun i =>
      ((P.map i).analytic (P.map_regular _ (hγ t).1 i)).continuousAt
    exact he.comp hb.continuousAt
  obtain ⟨w,hw,h₀,ht,hv⟩ := hc a (P.base ∘ b) ha hp (by simp [a]) (by simp [b]) (fun t => (hγ t).2)
  refine ⟨fun t => F.vec (b t) (w t),F.horizontal b w hb (fun t => (hγ t).1) hw ht,by simp [b,h₀],?_⟩
  have he := F.value (b 1) (hγ 1).1 (w 1) (hw 1)
  simp only [b,Path.target] at he
  simpa only [a,b,Function.comp_apply,Path.target,he] using hv

theorem Period.definable (h : S.Period U E V) (hU : Described (· ∈ U))
    (hB : ∀ x p, related U x p → p ∈ S.base) (hE : Def Leaves E)
    (hc : Covered S.base S.HasCoordinates) : Def Leaves (Continuation.outputs (domain U) V) :=
  hc.definable hU hB hE (fun _ hF => hF.some.continues h)

end Stratum

end Stratum

/-!
## Horizontal transport as continuation of local sections
-/

section Sheaf

open SharpLN SharpLN.LN SharpLN.Filtration Boxes AlgebraicChart Horizontal Volumes
open Stokes.Description
open Converse (Def)

variable {j v k d m : ℕ}

/-- Local frames for a bundle with a pairing. The common state
space identifies overlapping fibers. Ranks and affine embeddings
may depend on the chart. -/
structure LocalSystem (j v : ℕ) where
  base : Set (Space j)
  State : Type
  fiber : Space j → Set State
  value : Space j → State → Space v
  Label : Type
  chart : Label → Sheet j v
  vec : ∀ i, Space ((chart i).n+(chart i).a) → State → Horizontal.Vector (chart i).r
  pairing : ∀ i, ∀ x ∈ (chart i).chart.good, ∀ u ∈ fiber ((chart i).base x),
    (chart i).result x (vec i x u) = value ((chart i).base x) u

namespace LocalSystem

variable (S : LocalSystem j v)

/-- Horizontal equations hold on each ordinary chart. The
holomorphic representative may be chosen afresh at each point. -/
def Section (U : Set (Space j)) (f : Space j → S.State) :=
  ∀ i, ∀ x ∈ (S.chart i).chart.good, (S.chart i).base x ∈ U →
    ∃ V, IsOpen V ∧ x ∈ V ∧ ∃ X, (S.chart i).connection.Section V X ∧
      ∀ y ∈ (S.chart i).chart.good ∩ V, (S.chart i).base y ∈ U →
        S.vec i y (f ((S.chart i).base y)) = X y

def travel (γ : unitInterval → Space j) (w : unitInterval → S.State) :=
  ∀ t, ∃ U, IsOpen U ∧ γ t ∈ U ∧ ∃ f, S.Section U f ∧ ∀ᶠ i in 𝓝 t, w i = f (γ i)

def stratum : Stratum j v := ⟨S.base,S.State,S.fiber,S.value,S.travel⟩

def coordinates (i : S.Label) : S.stratum.Coordinates (S.chart i) where
  vec := S.vec i
  value := S.pairing i
  horizontal γ w hγ hg _ h := by
    intro t _
    obtain ⟨U,hU,ht,f,hf,he⟩ := h t
    obtain ⟨V,hV,hv,X,hX,h⟩ := hf i _ (hg t) ht
    have hc : ContinuousAt (S.chart i).base (γ t) := continuousAt_pi.mpr fun a =>
      (((S.chart i).map a).analytic ((S.chart i).map_regular _ (hg t) a)).continuousAt
    refine ⟨V,hV,hv,X,hX,?_⟩
    rw [nhdsWithin_univ]
    filter_upwards [hγ.continuousAt (hV.mem_nhds hv),(hc.comp hγ.continuousAt) (hU.mem_nhds ht),he] with p h₁ h₂ h₃
    exact h₃.symm ▸ h _ ⟨hg p,h₁⟩ h₂

def ProjectiveFrames := ∃ (m : ℕ) (Y : Projective m) (ι : S.base → Cyclic.Ambient m),
  (∀ y, ι y ∈ Y.space) ∧ ∀ x ∈ Y.space, ∃ i, Nonempty (EtaleAt ι (S.chart i) x)

theorem ProjectiveFrames.covered {S : LocalSystem j v} (h : S.ProjectiveFrames) :
    Covered S.base S.stratum.HasCoordinates := by
  obtain ⟨_,Y,ι,hi,hx⟩ := h
  refine etale_cover ι Y hi fun x h => ?_
  obtain ⟨i,he⟩ := hx _ h
  exact ⟨S.chart i,⟨S.coordinates i⟩,he⟩

theorem ProjectiveFrames.definable {S : LocalSystem j v} (h : S.ProjectiveFrames)
    {U : Set (RealSpace (k+(j+j)))} {E : Set (RealSpace ((k+d)+(v+v)))} {V : RealSpace k → RealSpace d → Prop}
    (hU : Described (· ∈ U)) (hB : ∀ x p, related U x p → p ∈ S.base) (hE : Def Leaves E)
    (hs : S.stratum.Period U E V) : Def Leaves (Continuation.outputs (domain U) V) :=
  hs.definable hU hB hE h.covered

end LocalSystem

end Sheaf

/-!
## Single-valued period functions on algebraic strata
-/

section Single

open SharpLN SharpLN.LN SharpLN.Filtration Boxes AlgebraicChart Horizontal Volumes Cycles
open Stokes.Description
open Converse (Def)

variable {j v k : ℕ} (U : Set (RealSpace (k+(j+j)))) (f : RealSpace k → Space v)

def graph := mapGraph (domain U) (Grid.split ∘ f)

def outputEquals (k v : ℕ) := {z : RealSpace ((k+(v+v))+(v+v)) | suffix (initial z) = suffix z}

theorem output_test (k v : ℕ) : Described (· ∈ outputEquals k v) :=
  (Tuple.copy ((Copy.right k (v+v)).comp (Copy.left _ _))).eqv (Tuple.copy (Copy.right _ _))

namespace Stratum

variable (S : Stratum j v)

/-- Path-independent scalar or tuple obtained from a transported
class. The parameter relation carries its branch restrictions. -/
def Single := ∀ x p, related U x p → ∃ c ∈ S.fiber p,
  ∀ (γ : unitInterval → RealSpace k) (δ : unitInterval → Space j),
    Continuous γ → Continuous δ → γ 0 = x → δ 0 = p → (∀ t, related U (γ t) (δ t)) →
    ∃ w : unitInterval → S.State, (∀ t, w t ∈ S.fiber (δ t)) ∧ w 0 = c ∧ S.travel δ w ∧
      S.value (δ 1) (w 1) = f (γ 1)

variable {U f S}

theorem Single.period (h : S.Single U f) : S.Period U (outputEquals k v) (fun x y => y = Grid.split (f x)) := by
  intro x p hx
  obtain ⟨c,hc,H⟩ := h x p hx
  refine ⟨c,hc,fun γ δ hγ hδ hg hd hp => ?_⟩
  obtain ⟨w,hw,h₀,ht,h₁⟩ := H γ δ hγ hδ hg hd hp
  exact ⟨w,hw,h₀,ht,fun _ => by simp only [read,outputEquals,mem_ofPred_eq,initial_append,suffix_append,h₁]⟩

theorem Single.definable (h : S.Single U f) (hU : Described (· ∈ U)) (hB : ∀ x p, related U x p → p ∈ S.base)
    (hc : Covered S.base S.HasCoordinates) : Def Leaves (graph U f) :=
  h.period.definable hU hB (Def.signs Leaves (output_test k v).choose_spec) hc

end Stratum

namespace LocalSystem

variable (S : LocalSystem j v)

def FlatSection (u : RealSpace k → Space j → S.State) :=
  ∀ x p, related U x p → u x p ∈ S.fiber p ∧ ∃ W, IsOpen W ∧ p ∈ W ∧ ∃ g, S.Section W g ∧
    ∀ᶠ y in 𝓝 (x,p), related U y.1 y.2 → u y.1 y.2 = g y.2

theorem FlatSection.single {U : Set (RealSpace (k+(j+j)))} {u : RealSpace k → Space j → S.State}
    (h : S.FlatSection U u) (he : ∀ x p, related U x p → S.value p (u x p) = f x) : S.stratum.Single U f := by
  intro x p hx
  refine ⟨u x p,(h x p hx).1,fun γ δ hγ hδ hg hd hm => ?_⟩
  refine ⟨fun t => u (γ t) (δ t),fun t => (h _ _ (hm t)).1,congrArg₂ u hg hd,?_,he _ _ (hm 1)⟩
  intro t
  obtain ⟨W,hW,ht,g,hg',hh⟩ := (h _ _ (hm t)).2
  exact ⟨W,hW,ht,g,hg',((hγ.prodMk hδ).continuousAt.eventually hh).mono fun i hv => hv (hm i)⟩

theorem ProjectiveFrames.graph {S : LocalSystem j v} (h : S.ProjectiveFrames)
    {U : Set (RealSpace (k+(j+j)))} {f : RealSpace k → Space v} (hU : Described (· ∈ U))
    (hB : ∀ x p, related U x p → p ∈ S.base) (hf : S.stratum.Single U f) : Def Leaves (Bundle.graph U f) :=
  hf.definable hU hB h.covered

end LocalSystem

end Single

end
end SharpPeriods.Bundle
