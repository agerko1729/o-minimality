module

public import PeriodSaitoDiagrams.Parallel

@[expose] public section

/-!
# Admissibility of arbitrary jointly generated rational systems with specified mixed stalks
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


variable {f g} (a : Lifts f N M) (b : Tests g M H)
  (u : ∀i,Ordinary (N i)) (w : ∀j,Ordinary (H j))

namespace Lifts
variable {s : ℤ} (D : PerversePeriods.Realization P s) (n p : ℤ)
open MixedProducts (mixed combine layers)
open DeligneSubquotient (Has Both)
variable {r t : ι → ℕ}
include a
theorem from_family (e : Span M d l) (u : ∀j,Realized (N j) (r j) (t j)) : Realized M d l := by
  let w j := (SaitoPolarizations.reads (u j)).1
  let v := a.ordinary w _ (funext e.2)
  exact SaitoPolarizations.constructs v e (a.columns w v fun j => SaitoPolarizations.columns (w j) (u j))

theorem accepts (e : Span M d l) (u : ∀j,Admissible (N j) (r j) (t j)) : Admissible M d l :=
  SaitoJoint.intrinsic M N univ isOpen_univ dense_univ
    (fun x _ => .inr ⟨left f x,a.gives x,fun i => a.maps i x⟩)
    (a.from_family e (fun i => DeligneSubquotient.realizes (u i))) u

theorem realizes (e : ∀j,Realized (N j) d l) : Realized M d l :=
  a.from_family (a.span fun j => (SaitoPolarizations.reads (e j)).2) e

theorem admissible (e : ∀j,Admissible (N j) d l) : Admissible M d l :=
  a.accepts (a.span fun j => (SaitoPolarizations.reads (DeligneSubquotient.realizes (e j))).2) e

theorem has (c : ∀j,(Q j).degree≤P.degree) (e : ∀j,Has (N j) d l) : Has M d l :=
  ⟨a.variation (fun i => (e i).1) c,a.realizes (fun i => (e i).2)⟩

theorem both (c : ∀j,(Q j).degree≤P.degree) (e : ∀j,Both (N j) d l) : Both M d l :=
  ⟨a.variation (fun i => (e i).1) c,a.admissible (fun i => (e i).2)⟩
end Lifts


end SharpPeriods.SaitoDiagrams
