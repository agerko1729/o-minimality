module

public import PeriodSaitoDiagrams.Polarized

@[expose] public section

/-!
# Variation and admissibility on the whole base from jointly injective Betti arrows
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

namespace Tests
variable {s : ℤ} (D : PerversePeriods.Realization P s) (n p : ℤ)

open DeligneStrata (Variation)
open DeligneSubquotient (Has Both)
variable {r t : κ → ℕ}
include b
theorem from_family (e : Span M d l) (u : ∀j,Realized (H j) (r j) (t j)) : Realized M d l := by
  let w j := (SaitoPolarizations.reads (u j)).1
  let v := b.ordinary w _ (funext e.2)
  exact SaitoPolarizations.constructs v e (b.columns w v fun j => SaitoPolarizations.columns (w j) (u j))

theorem accepts (e : Span M d l) (u : ∀j,Admissible (H j) (r j) (t j)) : Admissible M d l :=
  SaitoJoint.intrinsic M H univ isOpen_univ dense_univ
    (fun x _ => .inl ⟨right g x,b.gives x,fun i => b.maps i x⟩)
    (b.from_family e (fun i => DeligneSubquotient.realizes (u i))) u

theorem realizes (e : ∀j,Realized (H j) d l) : Realized M d l :=
  b.from_family (b.span fun j => (SaitoPolarizations.reads (e j)).2) e

theorem admissible (e : ∀j,Admissible (H j) d l) : Admissible M d l :=
  b.accepts (b.span fun j => (SaitoPolarizations.reads (DeligneSubquotient.realizes (e j))).2) e

theorem variation (h : ∀j,Variation (H j)) (c : ∀j,(R j).degree≤P.degree) : Variation M := by
  have w (i) : Ordinary (H i) := ⟨(h i).effective,
    fun n => ((h i).accepted _ (PerversePeriods.canonical (R i) 0) 0 (fun _ => n) monotone_const).parallel 0,
    fun s D => ((h i).accepted s D 0 (fun _ => 0) monotone_const).filtered,
    fun s D n p => ((h i).joint s D n p).1⟩
  have e : W M P.degree=⊤ := b.top _ fun i x =>
    top_unique (((h i).top x).ge.trans ((H i x).up (Nat.cast_le.mpr (c i))))
  have v := b.ordinary w _ e
  refine ⟨v.effective,congrFun e,?_,fun _ D _ k m => SaitoPolarizations.conditions v D k m⟩
  intro s D n p
  refine ⟨v.joint s D n p,transverse g D _ _ (fun i => joint (H i) n p) (fun i => joint (H i) n (p-1))
    (v.joint _ D n p) (v.joint _ D n (p-1)) (fun x => inf_le_inf_left _ ((M x).down (by omega)))
    (fun x z => (b.part _ _ x z).mp) (fun x z => (b.part _ _ x z).mpr) ?_⟩
  intro i
  have t := (h i).joint _ (PerversePeriods.canonical (R i) 0) n
  exact ⟨(t _).1,(t _).1,(t _).2⟩

theorem has (c : ∀j,(R j).degree≤P.degree) (e : ∀j,Has (H j) d l) : Has M d l :=
  ⟨b.variation (fun i => (e i).1) c,b.realizes (fun i => (e i).2)⟩

theorem both (c : ∀j,(R j).degree≤P.degree) (e : ∀j,Both (H j) d l) : Both M d l :=
  ⟨b.variation (fun i => (e i).1) c,b.admissible (fun i => (e i).2)⟩

end Tests


end SharpPeriods.SaitoDiagrams
