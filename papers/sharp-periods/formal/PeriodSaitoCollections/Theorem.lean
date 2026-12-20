module

public import PeriodSaitoCollections.Maps

@[expose] public section

/-!
# Simultaneous comparison of all three limit filtrations
-/

noncomputable section

namespace SharpPeriods.SaitoCollections

open Set Function Module
open DeligneGeometry (Mixed)
open MixedSubobjects (ofMixed)
open Hodge (Full Vec intVector)
open SaitoExact (RationalMap)
open RationalHodge (Rational fractions conjugate)
open scoped BigOperators Classical
set_option autoImplicit false
variable {ι : Type} [Fintype ι] {V : ι → Type} [∀i,AddCommGroup (V i)] [∀i,Module ℂ (V i)]
  {L : (i : ι) → Set (V i)}
  {E : Type} [AddCommGroup E] [Module ℂ E] {K : Set E}
open MixedProducts (space lattice Spaces layers flag Flags mixed To From collect combine Generates Separates component)
open SaitoExact (Data Limit Maps)
open KashiwaraGlue (Relative Bounded)
open FiltrationDegree (weight degree rank reverse)
open KashiwaraNumbers (dim)



def Claims : Prop := ∀ {ι : Type} [Fintype ι] {V : ι → Type} [∀i,AddCommGroup (V i)] [∀i,Module ℂ (V i)]
  [∀i,FiniteDimensional ℂ (V i)] {L : (i : ι) → Set (V i)} {E : Type} [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {K : Set E} (D : ∀i,Data (L i)) (T : Data K) (X : ∀i,Mixed (L i)),
  (∀i,Limit (D i) (X i)) → Limit (data D) (mixed X) ∧
    (∀p:To V E,(∀i,Maps (p i) (D i) T) → Generates p → ∃! Y, Forward D T p X Y) ∧
    (∀q:From E V,(∀i,Maps (q i) T (D i)) → Separates q → ∃! Y, Backward D T q X Y)

theorem verified : Claims := fun D T X h =>
  ⟨limit D X h,fun p s u => push D T p X s u h,fun q s u => pull D T q X s u h⟩


end SharpPeriods.SaitoCollections
