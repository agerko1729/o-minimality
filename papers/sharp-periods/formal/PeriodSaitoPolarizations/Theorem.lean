module

public import PeriodSaitoPolarizations.Assembly

@[expose] public section

/-!
# Intrinsic criterion and independence of the effective weight interval
-/

noncomputable section

namespace SharpPeriods.SaitoPolarizations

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


theorem criterion : Realized M d l ↔ Span M d l ∧ ∃v:Ordinary M,All v := by
  constructor
  · intro s
    obtain ⟨v,t⟩ := reads s
    exact ⟨t,v,columns v s⟩
  rintro ⟨t,v,g⟩
  exact constructs v t g

variable {a b : ℕ}
theorem other (s : Realized M d l) (r : Span M a b) : Realized M a b :=
  criterion.mpr ⟨r,(criterion.mp s).2⟩

theorem boundary (s : Admissible M d l) (r : Span M a b) : Admissible M a b := by
  apply SaitoPresentations.into M M (other (DeligneSubquotient.realizes s) r) s
  exact fun _ => ⟨LinearMap.id,⟨fun _ t => RationalHodge.integral _ t,fun _ _ h => h,fun _ _ h => h⟩,injective_id⟩

structure Claims : Prop where
  criterion : ∀ {S : Space} [Smooth S.hom] {P : Pair S} (M : Structure P) (d l : ℕ),
    Realized M d l ↔ Span M d l ∧ ∃v:Ordinary M,All v
  boundary : ∀ {S : Space} [Smooth S.hom] {P : Pair S} {M : Structure P} {d l a b : ℕ},
    Admissible M d l → (Admissible M a b ↔ Span M a b)
  primitive : ∀ {S : Space} [Smooth S.hom] {P : Pair S} {M : Structure P} (v : Ordinary M)
    {a b : ℤ} {n : ℕ} (B : Forms M a b), Preserved v B → Scaled B n →
    ∃ C : Column M a b n,Preserved v (pairing C) ∧ ∀x,DeligneMinimal.Minimal (integers M a b x) (C x).H.B

theorem verified : Claims := ⟨fun _ _ _ => criterion,fun h =>
  ⟨fun s => (reads (DeligneSubquotient.realizes s)).2,boundary h⟩,@normalize⟩


end SharpPeriods.SaitoPolarizations
