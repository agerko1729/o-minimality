module

public import PeriodSaitoPresentations.Linear

@[expose] public section

/-!
# Unique variation and boundary admissibility from a rational Betti presentation
-/

noncomputable section

namespace SharpPeriods.SaitoPresentations

open Set Function AlgebraicGeometry GeometricPeriods DeligneGeometry
open MixedSubobjects (ofMixed)
open DeligneStrata (Structure Variation)
open DeligneSystems (Realized Admissible Identifies index)
open DeligneSubquotient (Has Both)
open DeligneDescentFlags (Maps)
open BoundaryProjection (Map)
open DeligneInjection (Into)
open SaitoExact (RationalMap pull push)
open scoped Schemes Classical
set_option autoImplicit false
variable {S : Schemes.Space} [Smooth S.hom] {P Q R : Pair S}
  {M : Structure P} {N : Structure Q} {B : Structure R} {d l t m : ℕ}


variable (f : Map P Q)
def Rational := ∀x,RationalMap (f.field x) (P.lattice.carrier x) (Q.lattice.carrier x)
def Image (N : Structure Q) := ∀x,(ofMixed (N x)).Sub (f.field x).range
def Relations (M : Structure P) := ∀x,(ofMixed (M x)).Sub (f.field x).ker

structure Embedded (M : Structure P) (N : Structure Q) : Prop where
  maps : Maps f M N
  formula : ∀x,(M x).W=pull (f.field x) (N x).W ∧ (M x).F=pull (f.field x) (N x).F
  unique : ∀M',Maps f M' N → M'=M
  variation : Q.degree≤P.degree → ∀{d l}, Has N d l → Has M d l
  boundary : Q.degree≤P.degree → ∀{d l}, Both N d l → Both M d l

structure Generated (M : Structure P) (N : Structure Q) : Prop where
  maps : Maps f M N
  formula : ∀x,(N x).W=push (f.field x) (M x).W ∧ (N x).F=push (f.field x) (M x).F
  unique : ∀N',Maps f M N' → N'=N
  variation : P.degree≤Q.degree → ∀{d l}, Has M d l → Has N d l
  boundary : P.degree≤Q.degree → ∀{d l}, Both M d l → Both N d l

theorem embedded (e : Into f) (s : Maps f M N) : Embedded f M N := by
  refine ⟨s,fun x => induced (s x) (e x),?_,fun a _ _ h => DeligneSubquotient.sub ⟨e,s⟩ a h,
    fun a _ _ h => DeligneSubquotient.subBoth ⟨e,s⟩ a h⟩
  intro U h
  funext x
  exact ((sub (M x).full (s x).rational (e x)).mp (MixedSubobjects.mixed (s x)).range).unique (h x) (s x)

theorem generated (e : f.Onto) (s : Maps f M N) : Generated f M N := by
  refine ⟨s,fun x => projected (s x) (e x),?_,fun a _ _ h => DeligneSubquotient.quotient ⟨e,s⟩ a h,
    fun a _ _ h => DeligneSubquotient.quotientBoth ⟨e,s⟩ a h⟩
  intro U h
  funext x
  exact ((quotient (N x).full (s x).rational (e x)).mp (MixedSubobjects.mixed (s x)).kernel).unique (h x) (s x)

theorem embedding (e : Into f) : (∃M,Embedded f M N) ↔ Rational f ∧ Image f N := by
  constructor
  · rintro ⟨M,h⟩
    exact ⟨fun x => (h.maps x).rational, fun x => (MixedSubobjects.mixed (h.maps x)).range⟩
  rintro ⟨p,v⟩
  choose X s _ using fun x => (sub (P.lattice.full x) (p x) (e x)).mp (v x)
  exact ⟨X,embedded f e s⟩

theorem generation (e : f.Onto) : (∃N,Generated f M N) ↔ Rational f ∧ Relations f M := by
  constructor
  · rintro ⟨N,h⟩
    exact ⟨fun x => (h.maps x).rational,fun x => (MixedSubobjects.mixed (h.maps x)).kernel⟩
  rintro ⟨p,v⟩
  choose Y s _ using fun x => (quotient (Q.lattice.full x) (p x) (e x)).mp (v x)
  exact ⟨Y,generated f e s⟩


end SharpPeriods.SaitoPresentations
