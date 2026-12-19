module

public import PeriodSmoothBase.System

@[expose] public section

/-!
# Local variation of the actual periods of a scheme pair

The coordinate neighborhoods exist around any smooth complex
point. They work for every relative degree, every parallel
Betti section and every class in a finite stable submodule.
-/

noncomputable section
set_option autoImplicit false

open SharpPeriods.AffineRings SharpPeriods.FormalConnection
open Set Filter
open scoped Classical Topology

namespace SharpPeriods.Variation.Concrete

open Schemes CategoryTheory AlgebraicGeometry Matrix

variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {s : base K} {W : Set (base K)}
    {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
    (A : Regions C f) (p : X ⟶ Schemes.affine K)
    (E : Layout (A.covering p).cochains) [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]


theorem verified (hs : SmoothAt s) (hW : W ∈ 𝓝 s) :
    ∃ N : Neighborhood s W,
      (∀ (k : ℕ) (β : Betti p f k), TravelsOn p f k N.region β → ∀ z : A.Cohomology p k,
        Localization.FiniteOrbit (gauss (A.covering p) k) z → Computes N A p E β z) ∧
      (∀ (k r : ℕ) (e : Module.Basis (Fin r) K (A.Cohomology p k)),
        ∃ R, Horizontal.Fundamental N.patch.domain (operator N A p e) R ∧ Propagates N A p E e R ∧
          ∀ T : Cycles.Transport.Product (points p f) W, T.Joint →
            ∀ c, Evaluates N A p E e c (fun x => R x *ᵥ vector A p E e s c)) := by
  obtain ⟨N⟩ := local_chart hs hW
  refine ⟨N,fun _ β h _ hz => computes N A p E β h hz,fun _ _ e => ?_⟩
  obtain ⟨R,hR,he⟩ := fundamental N A p E e
  exact ⟨R,hR,he,fun T hT c => identifies N A p E e T hT c (hR.apply _) (by simp [hR.2.2])⟩

end SharpPeriods.Variation.Concrete
