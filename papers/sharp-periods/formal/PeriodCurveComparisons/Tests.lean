module

public import PeriodCurveComparisons.Functor

@[expose] public section

/-!
# The joint image test for a one-sided comparison
-/

noncomputable section

namespace SharpPeriods.CurveComparisons

open Set Function CategoryTheory AlgebraicGeometry
open Schemes (Space Point along)
open DeligneMarked (Mark arrow)
open DeligneClosedSupports (Algebraic)
open DeligneCurveDimension (Small curves)
open DeligneExceptional (pair)
open DeligneGeometry (Mixed)
open RelativeBetti (pull)
open SaitoExact (RationalMap)
open MixedProducts (Generates Separates)
open DeligneEffective (Effective)
open DeligneGradedPolarization (All)
open scoped Schemes Classical Topology
set_option autoImplicit false

open MixedProducts (collect combine)
open MixedSubobjects (ofMixed)
variable {k : ℕ} {S : Theory k} {A : Site} {n : ℕ}

def Image (f:Fin n → To S A) :=
  (ofMixed (MixedProducts.mixed (fun i => S.mixed (f i).1))).Sub (collect (fun i => (f i).2.betti k)).range
def Kernel (f:Fin n → From S A) :=
  (ofMixed (MixedProducts.mixed (fun i => S.mixed (f i).1))).Sub (combine (fun i => (f i).2.betti k)).ker

theorem by_image (f:Fin n → To S A) (u:Separates (fun i => (f i).2.betti k)) (s:Image f) :
    ∃X:A.Data k,∀i,X.Maps (S.mixed (f i).1) ((f i).2.betti k) := by
  let g := fun i => (f i).2.betti k
  have r := MixedProducts.from_rat g (fun i => (S.mixed (f i).1).full) (fun i => (f i).2.rational k)
  obtain ⟨X,b,_⟩ := (SaitoPresentations.sub (A.closed.full k) r ((MixedProducts.into g).mpr u)).mp s
  exact ⟨X,MixedProducts.from_out g b⟩

theorem by_kernel (f:Fin n → From S A) (u:Generates (fun i => (f i).2.betti k)) (s:Kernel f) :
    ∃X:A.Data k,∀i,(S.mixed (f i).1).Maps X ((f i).2.betti k) := by
  let g := fun i => (f i).2.betti k
  have r := MixedProducts.to_rat g (A.closed.full k) (fun i => (f i).2.rational k)
  obtain ⟨X,b,_⟩ := (SaitoPresentations.quotient (A.closed.full k) r ((MixedProducts.onto g).mpr u)).mp s
  exact ⟨X,MixedProducts.from_incoming g b⟩


end SharpPeriods.CurveComparisons
