module

public import PeriodAlgebraicBundleTransport.Probe

@[expose] public section

/-! # Algebraic and analytic variation of the de Rham comparison on finite diagrams -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTransport

open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleRealization AlgebraicBundleCut
open scoped AffineRings Topology
def Claims : Prop :=
  AlgebraicBundleRealization.Claims ∧
  ∀ (K : Type) [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K]
    (G : Diagram.Shape) (S : Rings K G) [∀i,Algebra.Smooth K (S.R i)] (k : ℕ)
    (A : Ready S k) (O : Set (Pt K)), IsOpen O → ∀ b : Section S k, Parallel S O k b →
    FreeConnection.Solves A.D (connection A) (FreeConnection.read ⁻¹' O)
      (fun x => A.row (FreeConnection.read x) (b (FreeConnection.read x)))

theorem verified : Claims := by
  refine ⟨AlgebraicBundleRealization.verified,?_⟩
  intro K _ _ _ G S _ k A O hO b h
  exact solves A O hO b h

end SharpPeriods.AlgebraicBundleTransport
