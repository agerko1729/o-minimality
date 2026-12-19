module

public import PeriodSchemes.Forms
public import PeriodCech.Evaluate
public import PeriodWitness.Theorem

@[expose] public section

/-!
# Sharp period graph bounds on scheme charts
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open SharpLN.LN Cycles Boxes
open SharpLN.Delineation (ListBound)
open SharpLN SharpLN.Filtration

attribute [local irreducible] Counts.upper periodFormat

/-- An unscaled degree in the new sharp filtration. The
intermediate filtration has the original CAD exponent. -/
theorem sharp_cech (j : ℕ) (hj : j+581 ≤ 2^20) : Conclusion (Cech.Given j) periodFormat :=
  Cech.periods Witness.integrals_verified hj

theorem priced {a b l N r j : ℕ} (Z : Branch b a l N r) (P : Cech.Presentation a Z.Space N j)
    (he : Z.pairing = P.pairing) (hu : ∀ y ∈ Z.domain, suffix y ∈ P.used) :
    Z.Price (Counts.upper (j+581) N) ∧ ∀ L, Converse.Integrals L → Converse.Def L Z.graph := by
  have h := Cech.Presentation.given P he hu
  exact ⟨h.price Witness.integrals_verified le_rfl,fun _ hL => h.definable hL⟩

/-- A finite list of regular changes, an algebraic boundary and
a local cocycle suffice to compute the branch on the original
complex scheme, with the format independent of its class and
of the branch degree. -/
theorem chart_periods {X Y : Space} {m : ℕ} {C : Cover X m} (E : Schemes.Frame C)
    {K : Type} [CommRing K] [Algebra ℂ K] (p : X ⟶ affine K) (B : AffineRings.Affine K)
    (f : Y ⟶ X) [IsClosedImmersion f.left] {U : Set B.Ambient} {k N j : ℕ}
    (h : (E.complex p B f).Bounded U k N j) (Ω : E.Forms p B f U)
    (hb : Ω.Bounded k N j) (hr : ∀ t ∈ U, Ω.Regular t k) (hc : ∀ t ∈ U, Cech.Closed Ω t k)
    {b l r : ℕ} {I : Type} {W : Set (RealSpace (b+B.dim))} {label : RealSpace (b+B.dim) → I}
    {s : Finset (SharpLN.SmoothSA.Pol (b+B.dim+r))} (v : RealSpace (b+B.dim) → ℂ)
    (out : Fin l → ℂ →L[ℝ] ℝ) (hn : b+B.dim+2 ≤ N) (hl : l ≤ 2)
    (hs : CutDomain s W label) (hW : ∀ y ∈ W, suffix y ∈ U)
    (hv : (E.presentation p B f h Ω hb hr hc).pairing.Continuation W label v) :
    let A := Counts.upper (j+595) N
    let Z := branchGraph W (fun z w => w = fun i => out i (v z))
    Psi (b+l) Z A ((A+3)*(testBudget s+A+2)^cadExponent (b+B.dim+r)) ∧
      ∀ L, Converse.Integrals L → Converse.Def L Z := by
  let P := E.presentation p B f h Ω hb hr hc
  let Z : Branch b B.dim l N r := {
    dimension := hn, coordinates := hl, Label := I, label := label, domain := W,
    tests := s, cuts := hs, slots := ∅, subdivision := ⟨by simp,by simp⟩,
    Space := Point X, pairing := P.pairing, out := out, scalar := v, continued := hv }
  exact priced Z P rfl hW
end SharpPeriods.Schemes
