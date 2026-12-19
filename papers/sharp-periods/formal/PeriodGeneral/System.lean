module

public import PeriodBundle.Theorem
public import PeriodGeneral.Readout

@[expose] public section

/-!
# Semialgebraic tests for implicit patches
-/

namespace SharpPeriods.General

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## An étale presentation of a pairing on a stratum
-/

section Chart

open SharpLN.LN Boxes AlgebraicChart Descent Volumes Cycles Stokes.Description Matrix
open Converse (Def Scalar)
open SharpPeriods.Bundle (related Semi)

variable {j v k d : ℕ}

/-- The patch maps into the ambient space of the stratum.
The equations act on the coordinate vector before evaluation
of the pairing. The map need not be injective. -/
structure Chart (j v : ℕ) where
  n : ℕ
  a : ℕ
  r : ℕ
  chart : Affine n a
  equation : LocalCoeffs n a r
  map : Fin j → Fraction (n+a)
  regular : ∀ x ∈ chart.part, ∀ i, (map i).regular x
  pairing : Fin v → Fin r → Fraction (n+a)

namespace Chart

variable (P : Chart j v)

abbrev width (k : ℕ) := Descent.size k P.n P.a

def base (x : Space (P.n+P.a)) : Space j := fun i => (P.map i).value x

def value (x : Space (P.n+P.a)) (c : Space P.r) := values P.pairing x *ᵥ c

theorem continuous {x : Space (P.n+P.a)} (hx : x ∈ P.chart.part) : ContinuousAt P.base x :=
  continuousAt_pi.mpr fun i => ((P.map i).analytic (P.regular x hx i)).continuousAt

def incidence (U : Set (RealSpace (k+(j+j)))) : Set (RealSpace (P.width k)) :=
  {w | Grid.join w ∈ P.chart.part ∧ related U (initial w) (P.base (Grid.join w))}

theorem test {U : Set (RealSpace (k+(j+j)))} (hq : Semialgebraic P.chart) (hu : Described (· ∈ U)) :
    Described (· ∈ P.incidence U) := by
  have hx := Tuple.copy (Copy.left k ((P.n+P.a)+(P.n+P.a)))
  have hy := Bundle.join_poly (Tuple.copy (Copy.refl (P.width k)))
  exact (Etale.base_test P.chart hq).both (Semi.pull hu hx (fun i => Semi.fraction hy (P.map i)))

def read (z : RealSpace ((P.width k+d)+(P.r+P.r))) : RealSpace ((k+d)+(v+v)) :=
  let t : RealSpace (P.width k+d) := initial z
  let x : RealSpace (P.width k) := initial t
  Fin.append (Fin.append (initial x) (suffix t)) (Grid.split (P.value (Grid.join x) (Grid.join z)))

theorem read_at (x : RealSpace (P.width k)) (y : RealSpace d) (u : Space P.r) :
    P.read (Fin.append (Fin.append x y) (Grid.split u)) =
      Fin.append (Fin.append (initial x) y) (Grid.split (P.value (Grid.join x) u)) := by
  simp only [read,initial_append,suffix_append,Grid.join_split]

theorem read_scalar (i : Fin ((k+d)+(v+v))) : Scalar (fun z => P.read (k := k) (d := d) z i) := by
  have hw := Copy.left (P.width k+d) (P.r+P.r)
  have ht := (Copy.left (P.width k) d).comp hw
  have hx := (Copy.left k ((P.n+P.a)+(P.n+P.a))).comp ht
  have hy := (Copy.right (P.width k) d).comp hw
  have hu := Bundle.join_poly (Tuple.copy ht)
  have hc := Bundle.join_poly (Tuple.copy (Copy.refl ((P.width k+d)+(P.r+P.r))))
  have hv := Semi.action hu (fun z => Semi.of_poly (hc z)) P.pairing
  unfold read
  induction i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    exact Scalar.poly (Tuple.copy (hx.append hy) i)
  | right i =>
    simp only [Fin.append_right]
    exact Semi.split hv i

theorem image (U : Set (RealSpace (k+(j+j)))) :
    initial '' P.incidence U = {x : RealSpace k | ∃ y ∈ P.base '' P.chart.part, related U x y} := by
  ext x
  constructor
  · rintro ⟨w,⟨hy,hx⟩,rfl⟩; exact ⟨_,⟨_,hy,rfl⟩,hx⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,hx⟩
    refine ⟨Fin.append x (Grid.split y),?_,initial_append ..⟩
    simpa only [incidence,mem_ofPred_eq,initial_append,Grid.join_split] using And.intro hy hx

end Chart

end Chart

/-!
## Transport on a finite atlas of algebraic strata
-/

section Transport

open SharpLN.LN Boxes AlgebraicChart Descent Volumes Cycles Stokes.Description Continuation
open Converse (Def)
open SharpPeriods.Bundle (Stratum related domain)

variable {j v k d : ℕ} (P : Chart j v) (S : Stratum j v)

structure Coordinates where
  vec : Space (P.n+P.a) → S.State → Horizontal.Vector P.r
  pairing : ∀ x ∈ P.chart.part, ∀ c ∈ S.fiber (P.base x), P.value x (vec x c) = S.value (P.base x) c
  horizontal : ∀ (γ : unitInterval → Space (P.n+P.a)) (w : unitInterval → S.State), Continuous γ →
    (∀ t, γ t ∈ P.chart.part) → (∀ t, w t ∈ S.fiber (P.base (γ t))) → S.travel (P.base ∘ γ) w →
    Germs P.chart P.equation γ (fun t => vec (γ t) (w t))

/-- An ordinary algebraic atlas or a logarithmic cover of a
compactification suffices. These options may be chosen separately
on different strata. -/
def Covered := ∃ (L : Type) (_ : Finite L) (p : L → Chart j v),
  (∀ i, Admissible (p i).chart (p i).equation ∧ Nonempty (Coordinates (p i) S)) ∧
    S.base ⊆ ⋃ i, (p i).base '' (p i).chart.part

def Certified := Covered S ∨ Bundle.Covered S.base S.HasCoordinates

variable {P S} {U : Set (RealSpace (k+(j+j)))}
  {E : Set (RealSpace ((k+d)+(v+v)))} {V : RealSpace k → RealSpace d → Prop}

theorem Coordinates.continued (F : Coordinates P S) (hs : S.Period U E V) :
    Descent.Continued P.chart P.equation (P.incidence U) (P.read ⁻¹' E) V := by
  intro x hx
  obtain ⟨c,_,hc⟩ := hs _ _ hx.2
  refine ⟨F.vec (Grid.join x) c,fun y γ hγ => ?_⟩
  let a : unitInterval → RealSpace k := fun t => initial (γ t)
  let b : unitInterval → Space (P.n+P.a) := fun t => Grid.join (γ t)
  have ha : Continuous a := continuous_pi fun i => (continuous_apply _).comp γ.continuous
  have hb : Continuous b := Grid.join_continuous.comp γ.continuous
  have hp : Continuous (P.base ∘ b) := continuous_iff_continuousAt.mpr fun t => by
    have ht : ContinuousAt P.base (b t) := P.continuous (hγ t).1
    exact ht.comp hb.continuousAt
  obtain ⟨w,hw,h₀,ht,hv⟩ := hc a (P.base ∘ b) ha hp (by simp [a]) (by simp [b]) (fun t => (hγ t).2)
  refine ⟨fun t => F.vec (b t) (w t),F.horizontal b w hb (fun t => (hγ t).1) hw ht,by simp [b,h₀],fun z => ?_⟩
  have he := F.pairing (b 1) (hγ 1).1 (w 1) (hw 1)
  simp only [b,Path.target] at he
  simpa only [Bundle.read,mem_preimage,Chart.read_at,a,b,Function.comp_apply,Path.target,he] using hv z

theorem Covered.definable (h : Covered S) (hU : Described (· ∈ U))
    (hb : ∀ x p, related U x p → p ∈ S.base) (he : Def Leaves E) (hs : S.Period U E V) :
    Def Leaves (outputs (domain U) V) := by
  obtain ⟨L,_,p,hp,hc⟩ := h
  have hi : domain U = ⋃ i, initial '' (p i).incidence U := by
    ext x
    simp only [mem_iUnion,Chart.image,domain,mem_ofPred_eq]
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hc (hb x z hz))
      exact ⟨i,z,hi,hz⟩
    · rintro ⟨_,z,_,hz⟩; exact ⟨z,hz⟩
  refine Continuation.cover (fun i => (p i).incidence U) (fun _ => initial) (fun _ => Copy.left ..) hi fun i => ?_
  obtain ⟨a,⟨b⟩⟩ := hp i
  exact a.continued ((p i).test a.signs hU) (fun _ hx => hx.1) (Bundle.pull_def (p i).read_scalar he) (b.continued hs)

theorem Certified.definable (h : Certified S) (hU : Described (· ∈ U))
    (hb : ∀ x p, related U x p → p ∈ S.base) (he : Def Leaves E) (hs : S.Period U E V) :
    Def Leaves (outputs (domain U) V) :=
  h.elim (fun p => p.definable hU hb he hs) (fun p => hs.definable hU hb he p)

theorem Certified.graph (h : Certified S) (hU : Described (· ∈ U))
    (hb : ∀ x p, related U x p → p ∈ S.base) {f : RealSpace k → Space v} (hf : S.Single U f) :
    Def Leaves (Bundle.graph U f) :=
  h.definable hU hb (Def.signs Leaves (Bundle.output_test k v).choose_spec) hf.period

end Transport

/-!
## Local sections in an algebraic frame
-/

section Germ

open SharpLN.LN Boxes AlgebraicChart Descent Volumes Cycles Stokes.Description Continuation
open Converse (Def)
open SharpPeriods.Bundle (Stratum related domain)

variable {j v k d : ℕ}

/-- An embedded stratum with local equations in finite algebraic
frames. No equation in an ambient normal direction is required. -/
structure System (j v : ℕ) where
  base : Set (Space j)
  State : Type
  fiber : Space j → Set State
  value : Space j → State → Space v
  Label : Type
  [finite : Finite Label]
  chart : Label → Chart j v
  covers : base ⊆ ⋃ i, (chart i).base '' (chart i).chart.part
  vec : ∀ i, Space ((chart i).n+(chart i).a) → State → Horizontal.Vector (chart i).r
  pairing : ∀ i, ∀ x ∈ (chart i).chart.part, ∀ u ∈ fiber ((chart i).base x),
    (chart i).value x (vec i x u) = value ((chart i).base x) u

attribute [instance] System.finite

namespace System

variable (S : System j v)

def Section (U : Set (Space j)) (f : Space j → S.State) :=
  ∀ i, ∀ x ∈ (S.chart i).chart.part, (S.chart i).base x ∈ U →
    ∃ V, IsOpen V ∧ x ∈ V ∧ ∃ X, Solves (S.chart i).chart (S.chart i).equation V X ∧
      ∀ y ∈ (S.chart i).chart.part ∩ V, (S.chart i).base y ∈ U →
        S.vec i y (f ((S.chart i).base y)) = X y

def travel (γ : unitInterval → Space j) (w : unitInterval → S.State) :=
  ∀ t, ∃ U, IsOpen U ∧ γ t ∈ U ∧ ∃ f, S.Section U f ∧ ∀ᶠ i in 𝓝 t, w i = f (γ i)

def stratum : Stratum j v := ⟨S.base,S.State,S.fiber,S.value,S.travel⟩

def coordinates (i : S.Label) : Coordinates (S.chart i) S.stratum where
  vec := S.vec i
  pairing := S.pairing i
  horizontal γ w hγ hg _ h := by
    intro t
    obtain ⟨U,hU,ht,f,hf,he⟩ := h t
    obtain ⟨V,hV,hv,X,hX,h⟩ := hf i _ (hg t) ht
    have hc := (S.chart i).continuous (hg t)
    refine ⟨V,hV,hv,X,hX,?_⟩
    filter_upwards [hγ.continuousAt (hV.mem_nhds hv),(hc.comp hγ.continuousAt) (hU.mem_nhds ht),he] with p h₁ h₂ h₃
    exact h₃.symm ▸ h _ ⟨hg p,h₁⟩ h₂

def Arithmetic := ∀ i, Admissible (S.chart i).chart (S.chart i).equation

theorem Arithmetic.certified {S : System j v} (h : S.Arithmetic) : Certified S.stratum :=
  .inl ⟨S.Label,inferInstance,S.chart,fun i => ⟨h i,⟨S.coordinates i⟩⟩,S.covers⟩

def FlatSection (U : Set (RealSpace (k+(j+j)))) (u : RealSpace k → Space j → S.State) :=
  ∀ x p, related U x p → u x p ∈ S.fiber p ∧ ∃ W, IsOpen W ∧ p ∈ W ∧ ∃ g, S.Section W g ∧
    ∀ᶠ y in 𝓝 (x,p), related U y.1 y.2 → u y.1 y.2 = g y.2

variable {S} {U : Set (RealSpace (k+(j+j)))} {u : RealSpace k → Space j → S.State} {f : RealSpace k → Space v}

theorem FlatSection.single (h : S.FlatSection U u) (he : ∀ x p, related U x p → S.value p (u x p) = f x) :
    S.stratum.Single U f := by
  intro x p hx
  refine ⟨u x p,(h x p hx).1,fun γ δ hγ hδ hg hd hm => ?_⟩
  refine ⟨fun t => u (γ t) (δ t),fun t => (h _ _ (hm t)).1,congrArg₂ u hg hd,?_,he _ _ (hm 1)⟩
  intro t
  obtain ⟨W,hW,ht,g,hg',hh⟩ := (h _ _ (hm t)).2
  exact ⟨W,hW,ht,g,hg',((hγ.prodMk hδ).continuousAt.eventually hh).mono fun i hv => hv (hm i)⟩

theorem Arithmetic.flat_graph (h : S.Arithmetic) (hu : S.FlatSection U u)
    (he : ∀ x p, related U x p → S.value p (u x p) = f x)
    (hU : Described (· ∈ U)) (hb : ∀ x p, related U x p → p ∈ S.base) : Def Leaves (Bundle.graph U f) :=
  h.certified.graph hU hb (hu.single he)

end System

end Germ

/-!
## Pairings on a finite stratification
-/

section Assembly

open SharpLN SharpLN.LN SharpLN.Filtration Boxes AlgebraicChart Stokes.Description Volumes
open SharpPeriods.Bundle (related Stratum domain)
open Continuation (outputs)
open Converse (Def)

variable {j v k d : ℕ} (X : Set (RealSpace k)) (V : RealSpace k → RealSpace d → Prop)

/-- A finite union of transported presentations. Dimensions,
base embeddings, frames, and readouts may change by stratum. -/
structure Piece where
  j : ℕ
  v : ℕ
  stratum : Stratum j v
  valid : Certified stratum
  cut : Set (RealSpace (k+(j+j)))
  test : Described (· ∈ cut)
  in_base : ∀ x p, related cut x p → p ∈ stratum.base
  readout : Set (RealSpace ((k+d)+(v+v)))
  definable : Def Leaves readout
  transported : stratum.Period cut readout V

def Presented := ∃ (ι : Type) (_ : Finite ι) (P : ι → Piece V), X = ⋃ i, domain (P i).cut

theorem Presented.definable {X : Set (RealSpace k)} {V : RealSpace k → RealSpace d → Prop} (h : Presented X V) :
    Def Leaves (outputs X V) := by
  obtain ⟨_,_,P,he⟩ := h
  exact outputs_union he (fun i => (P i).valid.definable (P i).test (P i).in_base (P i).definable (P i).transported)

def Periods (f : RealSpace k → Space v) := Presented X (fun x z => z = Grid.split (f x))

theorem Periods.graph {X : Set (RealSpace k)} {f : RealSpace k → Space v} (h : Periods X f) :
    Def Leaves (Cycles.mapGraph X (Grid.split ∘ f)) := Presented.definable h

theorem periods {ι : Type} [Finite ι] {n : ι → ℕ} (S : (i : ι) → Stratum (n i) v)
    (U : (i : ι) → Set (RealSpace (k+(n i+n i)))) {f : RealSpace k → Space v}
    (h : ∀ i, Certified (S i)) (hs : ∀ i, Described (· ∈ U i)) (hb : ∀ i x p, related (U i) x p → p ∈ (S i).base)
    (hf : ∀ i, (S i).Single (U i) f) (he : X = ⋃ i, domain (U i)) : Periods X f :=
  ⟨ι,inferInstance,fun i => ⟨_,_,S i,h i,U i,hs i,hb i,Bundle.outputEquals k v,
    Def.signs Leaves (Bundle.output_test k v).choose_spec,(hf i).period⟩,he⟩

end Assembly

/-!
## Semialgebraic tests for implicit patches
-/

section Test

open SharpLN.LN Boxes AlgebraicChart Stokes.Description

variable {n a : ℕ} {A : Affine n a}

theorem semialgebraic (h : Described (fun x : RealSpace (Descent.size 0 n a) => Grid.join x ∈ A.domain)) :
    Semialgebraic A := by
  have hx := Bundle.join_poly (Tuple.copy (Volumes.Copy.refl (Descent.size 0 n a)))
  exact h.both (Described.all (fun i : Fin a =>
    (Bundle.complex_poly hx (A.eqs (i.natAdd n))).eqv (Cyclic.CP.const 0)))

end Test

end
end SharpPeriods.General
