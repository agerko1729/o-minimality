module

public import PeriodSaitoPolarizations

@[expose] public section

/-!
# Generating and separating families of flat rational Betti arrows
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



abbrev left (x : Point S) := fun i => (f i).field x
abbrev right (x : Point S) := fun i => (g i).field x
def Spans := ∀x,Generates (left f x)
def Detects := ∀x,Separates (right g x)
def Composes (N : ∀i,Structure (Q i)) (H : ∀j,Structure (R j)) :=
  ∀x i j,(N i x).Maps (H j x) (((g j).field x).comp ((f i).field x))

structure Lifts (N : ∀i,Structure (Q i)) (M : Structure P) : Prop where
  gives : Spans f
  maps : ∀i,Maps (f i) (N i) M

structure Tests (M : Structure P) (H : ∀j,Structure (R j)) : Prop where
  gives : Detects g
  maps : ∀j,Maps (g j) M (H j)

theorem criterion (s : Spans f) (t : Detects g) (a : ∀i,SaitoPresentations.Rational (f i))
    (b : ∀i,SaitoPresentations.Rational (g i)) :
    (∃! M,Lifts f N M ∧ Tests g M H) ↔ Composes f g N H := by
  constructor
  · rintro ⟨M,⟨u,v⟩,_⟩ x i j;exact MixedProducts.compose (u.maps i x) (v.maps j x)
  intro w
  have z (x) := (MixedProducts.verified (fun i => N i x) (fun j => H j x) (left f x) (right g x) (P.lattice.full x)
    (fun i => a i x) (fun i => b i x) (s x) (t x)).mpr (w x)
  choose M m _ using z
  exact ⟨M,⟨⟨s,fun i x => (m x).lifting i⟩,⟨t,fun j x => (m x).testing j⟩⟩,
    fun X y => funext fun x => (m x).generated _ (fun i => y.1.maps i x)⟩

variable {f g}
theorem Lifts.unique (a : Lifts f N M) (Z : Structure P) (w : ∀i,Maps (f i) (N i) Z) : Z=M :=
  funext fun x => MixedProducts.push_unique (left f x) (a.gives x) (fun i => a.maps i x) _ (fun i => w i x)

theorem Tests.unique (a : Tests g M H) (Z : Structure P) (w : ∀j,Maps (g j) Z (H j)) : Z=M :=
  funext fun x => MixedProducts.pull_unique (right g x) (a.gives x) (fun i => a.maps i x) _ (fun i => w i x)


end SharpPeriods.SaitoDiagrams
