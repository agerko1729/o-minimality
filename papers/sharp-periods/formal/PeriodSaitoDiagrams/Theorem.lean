module

public import PeriodSaitoDiagrams.Recognition

@[expose] public section

/-!
# When a geometric Betti diagram determines both mixed filtrations and admissibility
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



theorem image (u : Spans f) (v : Detects g) (a : ∀i,SaitoPresentations.Rational (f i))
    (b : ∀j,SaitoPresentations.Rational (g j)) :
    (∃! M,Generated f N M ∧ Induced g M H) ↔ Composes f g N H := by
  constructor
  · rintro ⟨M,⟨w,t⟩,_⟩ x i j
    exact MixedProducts.compose (w.1.maps i x) (t.1.maps j x)
  intro s
  obtain ⟨M,⟨r,t⟩,p⟩ := (criterion f g u v a b).mpr s
  exact ⟨M,⟨generated f r,induced g t⟩,fun _ k => p _ ⟨k.1.1,k.2.1⟩⟩

structure Claims : Prop where
  incoming : ∀ {S : Space} [Smooth S.hom] {P : Pair S} {ι : Type} [Fintype ι] {Q : ι → Pair S}
    {N : ∀i,Structure (Q i)} (f : ∀i,Map (Q i) P),Spans f →
    ((∃! M,Generated f N M) ↔ (∀i,SaitoPresentations.Rational (f i)) ∧ Kernel f N)
  outgoing : ∀ {S : Space} [Smooth S.hom] {P : Pair S} {κ : Type} [Fintype κ] {R : κ → Pair S}
    {H : ∀j,Structure (R j)} (g : ∀j,Map P (R j)),Detects g →
    ((∃! M,Induced g M H) ↔ (∀j,SaitoPresentations.Rational (g j)) ∧ Image g H)
  image : ∀ {S : Space} [Smooth S.hom] {P : Pair S} {ι κ : Type} [Fintype ι] [Fintype κ]
    {Q : ι → Pair S} {R : κ → Pair S} {N : ∀i,Structure (Q i)} {H : ∀j,Structure (R j)}
    (f : ∀i,Map (Q i) P) (g : ∀j,Map P (R j)),Spans f → Detects g → (∀i,SaitoPresentations.Rational (f i)) →
      (∀j,SaitoPresentations.Rational (g j)) → ((∃! M,Generated f N M ∧ Induced g M H) ↔ Composes f g N H)

theorem verified : Claims := ⟨@incoming,@outgoing,@image⟩


end SharpPeriods.SaitoDiagrams
