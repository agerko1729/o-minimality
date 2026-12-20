module

public import PeriodGeometricDiagram.Equation

@[expose] public section

/-!
# Transferring the period equation from characters to scheme points
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricDiagram

open AlgebraicBundleDiagram AlgebraicBundleSheet
open scoped AffineRings Schemes

variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
  (B : Rings K G) (k : ℕ)

open FreeConnection

theorem read_spec (u : Pt K) : read (spec K u) = u := (Schemes.affineHomeo K).symm_apply_apply u

def cast {u v : Pt K} (h : u = v) : cycles B k u ≃ₗ[ℂ] cycles B k v :=
  LinearEquiv.cast (R := ℂ) (M := cycles B k) h

theorem equiv {u v x y : Pt K} (γ : Path u v) (δ : Path x y) (hx : u = x) (hy : v = y)
    (h : ∀ t, γ t = δ t) (a : cycles B k u) (b : cycles B k v) :
    Travel B k γ a b ↔ Travel B k δ (cast B k hx a) (cast B k hy b) := by
  subst x
  subst y
  have he := Path.ext (funext h)
  subst δ
  rfl

variable (c : ∀ s : Schemes.Point (space K), cycles B k (read s))

def fromChar (u : Pt K) := cast B k (read_spec u) (c (spec K u))

theorem from_read (s : Schemes.Point (space K)) : fromChar B k c (read s) = c s := by
  have h (x y : Schemes.Point (space K)) (e : x=y) : cast B k (congrArg read e) (c x) = c y := by
    subst y;rfl
  exact h _ _ (spec_read s)

variable {B k} [Algebra.Smooth ℂ K] [∀ i,Algebra.Smooth K (B.R i)]
  (A : AlgebraicBundleCut.Ready B k) (F : FormalConnection.Flat K (Fin A.r → K))

def CharacterEquation : Prop :=
  ∀ (O : Set (Pt K)), IsOpen O → ∀ b : ∀ u, cycles B k u,
    (∀ x y (γ : Path x y), (∀ t, γ t ∈ O) → Travel B k γ (b x) (b y)) →
      Solves A.D F (read ⁻¹' O) (fun s => A.row (read s) (b (read s)))

theorem equation (h : CharacterEquation A F) : Equation A F := by
  intro O ho a ha
  have ht := @h ((spec K) ⁻¹' O) (ho.preimage (spec K).continuous) (fromChar B k a) (by
    intro x y γ hγ
    let δ := γ.map (spec K).continuous
    exact (equiv B k (δ.map continuous_read) γ (read_spec x) (read_spec y) (fun t => read_spec (γ t)) (a (spec K x)) (a (spec K y))).mp
      (ha δ hγ))
  have he : read ⁻¹' ((spec K) ⁻¹' O) = O := by ext x; simp only [mem_preimage,spec_read]
  intro l q t
  simpa only [he,from_read] using @ht l q t

end SharpPeriods.GeometricDiagram
