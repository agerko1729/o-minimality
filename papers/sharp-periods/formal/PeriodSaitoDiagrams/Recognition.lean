module

public import PeriodSaitoDiagrams.Injections
public import PeriodSaitoDiagrams.Surjections

@[expose] public section

/-!
# Construction and uniqueness from one-sided presentations by known mixed fibers
-/

noncomputable section

namespace SharpPeriods.SaitoDiagrams

open Set Function Filter CategoryTheory AlgebraicGeometry GeometricPeriods
open Schemes (Space Point)
open DeligneStrata (Structure W F)
open DeligneSystems (slot index weights flags depth Span Layers At lo hi Flat Identifies Realized Admissible travel space lattice)
open DeligneDescentFlags (joint)
open DeligneMorphism (Parallel)
open RationalHodge (Agrees)
open DeligneEffective (Effective)
open MixedComparison (V)
open scoped Classical Topology Schemes
set_option autoImplicit false
variable {S : Space} [Smooth S.hom] {P : Pair S} {M : Structure P} {d l : ℕ} {x y : Point S}
open MixedProducts (Generates Separates)
open BoundaryProjection (Map)
open SaitoPolarizations (Ordinary Column Ready All Preserved)
open DeligneDescentFlags (Maps)
open scoped BigOperators
variable {ι κ : Type} [Fintype ι] [Fintype κ] {Q : ι → Pair S} {R : κ → Pair S}
  {N : ∀i,Structure (Q i)} {H : ∀j,Structure (R j)}
  (f : ∀i,Map (Q i) P) (g : ∀j,Map P (R j))


open DeligneStrata (Variation)
def Consequences (M : Structure P) (N : ∀i,Structure (Q i)) :=
  (∀d l,(∀i,Span (N i) d l) → Span M d l) ∧
  (∀ (d l : ℕ) (s t : ι → ℕ),Span M d l →
    ((∀i,Realized (N i) (s i) (t i)) → Realized M d l) ∧
    ((∀i,Admissible (N i) (s i) (t i)) → Admissible M d l)) ∧
  ((∀i,Variation (N i)) → (∀i,(Q i).degree≤P.degree) → Variation M)

def Induced (M : Structure P) (H : ∀j,Structure (R j)) :=
  Tests g M H ∧ (∀X, (∀j,Maps (g j) X (H j)) → X=M) ∧ Consequences M H ∧
    ∀x k,(M x).W k=(⨅j,((H j x).W k).comap ((g j).field x)) ∧ (M x).F k=(⨅j,((H j x).F k).comap ((g j).field x))

def Generated (N : ∀i,Structure (Q i)) (M : Structure P) :=
  Lifts f N M ∧ (∀X, (∀i,Maps (f i) (N i) X) → X=M) ∧ Consequences M N ∧
    ∀x k,(M x).W k=(⨆i,((N i x).W k).map ((f i).field x)) ∧ (M x).F k=(⨆i,((N i x).F k).map ((f i).field x))

def Kernel (N : ∀i,Structure (Q i)) := ∀x,(MixedSubobjects.ofMixed (MixedProducts.mixed (fun i => N i x))).Sub
    (MixedProducts.combine (left f x)).ker
def Image (H : ∀j,Structure (R j)) := ∀x,(MixedSubobjects.ofMixed (MixedProducts.mixed (fun j => H j x))).Sub
    (MixedProducts.collect (right g x)).range

theorem generated (u : Lifts f N M) : Generated f N M :=
  ⟨u,u.unique,⟨fun _ _ => u.span,fun _ _ _ _ a => ⟨u.from_family a,u.accepts a⟩,u.variation⟩,
    fun x => MixedProducts.push _ (u.gives x) (fun i => u.maps i x)⟩

theorem induced (u : Tests g M H) : Induced g M H :=
  ⟨u,u.unique,⟨fun _ _ => u.span,fun _ _ _ _ a => ⟨u.from_family a,u.accepts a⟩,u.variation⟩,
    fun x => MixedProducts.pull _ (u.gives x) (fun i => u.maps i x)⟩

theorem incoming (u : Spans f) :
    (∃! M,Generated f N M) ↔ (∀i,SaitoPresentations.Rational (f i)) ∧ Kernel f N := by
  constructor
  · rintro ⟨_,⟨s,_⟩,_⟩
    exact ⟨fun i x => (s.maps i x).rational,fun x =>
      (MixedSubobjects.mixed (MixedProducts.incoming _ (fun i => s.maps i x))).kernel⟩
  rintro ⟨r,v⟩
  have e (x) := (SaitoPresentations.quotient (P.lattice.full x)
    (MixedProducts.to_rat _ (P.lattice.full x) (fun i => r i x)) ((MixedProducts.onto _).mpr (u x))).mp (v x)
  choose X h _ using e
  have a : Lifts f N X := ⟨u,fun i x => MixedProducts.from_incoming _ (h x) i⟩
  exact ⟨X,generated f a,fun _ w => a.unique _ w.1.maps⟩

theorem outgoing (u : Detects g) :
    (∃! M,Induced g M H) ↔ (∀j,SaitoPresentations.Rational (g j)) ∧ Image g H := by
  constructor
  · rintro ⟨_,⟨s,_⟩,_⟩
    exact ⟨fun i x => (s.maps i x).rational,fun x =>
      (MixedSubobjects.mixed (MixedProducts.out _ (fun i => s.maps i x))).range⟩
  rintro ⟨r,v⟩
  have e (x) := (SaitoPresentations.sub (P.lattice.full x)
    (MixedProducts.from_rat _ (fun j => (R j).lattice.full x) (fun j => r j x)) ((MixedProducts.into _).mpr (u x))).mp (v x)
  choose X h _ using e
  have a : Tests g X H := ⟨u,fun j x => MixedProducts.from_out _ (h x) j⟩
  exact ⟨X,induced g a,fun _ w => a.unique _ w.1.maps⟩


end SharpPeriods.SaitoDiagrams
