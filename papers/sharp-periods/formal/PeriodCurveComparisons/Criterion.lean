module

public import PeriodCurveComparisons.Tests

@[expose] public section

/-!
# Finite substructure tests are necessary and sufficient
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

variable {k : ℕ} {S : Theory k} {A : Site}
def Images (S : Theory k) (A : Site) := ∀n (f:Fin n → To S A),Image f
def Kernels (S : Theory k) (A : Site) := ∀n (f:Fin n → From S A),Kernel f

theorem criterion (d : Detected S A) : (∃! X,Agrees S A X) ↔ Images S A := by
  constructor
  · rintro ⟨X,t,_⟩ n f
    exact (MixedSubobjects.mixed (MixedProducts.out _ (fun i => t.2 (f i)))).range
  intro s
  obtain ⟨n,f,u⟩ := d.finite
  obtain ⟨X,t⟩ := by_image f u (s n f)
  have q : Sends S A X := by
    intro g
    let h : Fin (n+1) → To S A := Fin.cons g f
    have v : Separates (fun i => (h i).2.betti k) := by
      apply bot_unique
      rw [←u]
      exact le_iInf fun i => iInf_le (fun j => ((h j).2.betti k).ker) i.succ
    obtain ⟨Z,z⟩ := by_image h v (s _ h)
    have e : Z=X := MixedProducts.pull_unique _ u t Z (fun i => z i.succ)
    rw [←e]; exact z 0
  have c := from_tests d q
  exact ⟨X,⟨c.2.2.2,q⟩,fun _ a => c.1 _ a.2⟩

theorem quotient (d : Spanned S A) : (∃! X,Agrees S A X) ↔ Kernels S A := by
  constructor
  · rintro ⟨X,t,_⟩ n f
    exact (MixedSubobjects.mixed (MixedProducts.incoming _ (fun i => t.1 (f i)) )).kernel
  intro s
  obtain ⟨n,f,u⟩ := d.finite
  obtain ⟨X,t⟩ := by_kernel f u (s n f)
  have q : Receives S A X := by
    intro g
    let h : Fin (n+1) → From S A := Fin.cons g f
    have v : Generates (fun i => (h i).2.betti k) := by
      apply top_unique
      rw [←u]
      exact iSup_le fun i => le_iSup (fun j => ((h j).2.betti k).range) i.succ
    obtain ⟨Z,z⟩ := by_kernel h v (s _ h)
    have e : Z=X := MixedProducts.push_unique _ u t Z (fun i => z i.succ)
    rw [←e]; exact z 0
  have c := from_sources d q
  exact ⟨X,⟨q,c.2.2.2⟩,fun _ a => c.1 _ a.1⟩


end SharpPeriods.CurveComparisons
