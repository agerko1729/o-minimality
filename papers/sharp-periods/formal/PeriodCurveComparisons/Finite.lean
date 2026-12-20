module

public import PeriodCurveComparisons.Theory

@[expose] public section

/-!
# Finite witnesses for generation and separation by all regular maps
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


theorem extract {D : Type} [CompleteLattice D] [WellFoundedGT D] {I : Type*} (g : I → D) :
    ∃n : ℕ,∃f : Fin n → I,(⨆i,g (f i))=⨆i,g i := by
  let W : Set D := {x | ∃n : ℕ,∃f:Fin n → I,(⨆i,g (f i))=x}
  have w : W.Nonempty := ⟨_,0,Fin.elim0,rfl⟩
  obtain ⟨_,⟨n,f,rfl⟩,p⟩ := wellFounded_gt.has_min W w
  refine ⟨n,f,le_antisymm (iSup_le fun i => le_iSup g (f i)) (iSup_le fun i => ?_)⟩
  let h : Fin (n+1) → I := Fin.cons i f
  let U := ⨆j,g (h j)
  have t : (⨆j,g (f j)) ≤ U := iSup_le fun j => le_iSup (fun m => g (h m)) j.succ
  have b : (⨆j,g (f j))=U := t.eq_or_lt.resolve_right (p U ⟨n+1,h,rfl⟩)
  rw [b]
  exact le_iSup (fun m => g (h m)) 0

instance (A : Site) (k : ℕ) : FiniteDimensional ℂ (A.H k) :=
  let t := A.closed.full k
  t.choose_spec.choose.finiteDimensional

variable {k : ℕ} {S : Theory k} {A B : Site} {Z : A.Data k} {Y : B.Data k}

theorem Spanned.finite (h : Spanned S A) : ∃n:ℕ,∃f:Fin n → From S A,Generates (fun i => (f i).2.betti k) := by
  obtain ⟨n,f,a⟩ := extract (fun i:From S A => (i.2.betti k).range)
  exact ⟨n,f,a.trans h⟩

theorem Detected.finite (h : Detected S A) : ∃n:ℕ,∃f:Fin n → To S A,Separates (fun i => (f i).2.betti k) := by
  obtain ⟨n,f,a⟩ := extract (fun i:To S A => OrderDual.toDual (i.2.betti k).ker)
  exact ⟨n,f,a.trans h⟩


end SharpPeriods.CurveComparisons
