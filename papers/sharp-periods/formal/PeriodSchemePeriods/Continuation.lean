module

public import PeriodSchemePeriods.Supply
public import PeriodSchemePeriods.Period

@[expose] public section

/-!
# Continuation in the actual scheme fibers
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open Cycles Cycles.Transport SharpLN.LN Boxes

namespace Regions

variable {X Y : Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X} (A : Regions C f)
  {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
  (p : X ⟶ affine K)
  (E : AffineRings.Layout (A.covering p).cochains) {k : ℕ} (z : A.Cohomology p k)

theorem send_value {s : Point (affine K)} {t : E.base.Ambient} (he : atSlot s E.base = t) (x : betti p f s k) :
    (A.pairing p E z).value t (sendClass E.base p f k s he x) = A.period p E z s x := by
  subst t
  rfl

variable {b : ℕ} {U : Set (RealSpace (b+E.base.dim))} (h : Used E.base U)
  {I : Type} (l : RealSpace (b+E.base.dim) → I) (v : RealSpace (b+E.base.dim) → ℂ)

/-- The classes and paths here are on the actual scheme
fibers and their complex base. -/
def Continued :=
  ∀ x : U, ∃ c : betti p f (h.point x) k, ∀ (y : U) (γ : Path x y),
    (∀ i, l (γ i).val = l x.val) →
      ∃ d : betti p f (h.point y) k, Travels p f k (γ.map h.continuous) c d ∧ A.period p E z (h.point y) d = v y.val

theorem continuation (hv : A.Continued p E z h l v) : (A.pairing p E z).Continuation U l v := by
  intro x hx
  let x' : U := ⟨x,hx⟩
  obtain ⟨c,hc⟩ := hv x'
  refine ⟨sendClass E.base p f k _ (h.slot x') c,fun y γ hγ => ?_⟩
  have hy : y ∈ U := γ.target ▸ (hγ 1).1
  let y' : U := ⟨y,hy⟩
  let δ : Path x' y' := {
    toFun := fun i => ⟨γ i,(hγ i).1⟩
    continuous_toFun := γ.continuous.subtype_mk _
    source' := Subtype.ext γ.source
    target' := Subtype.ext γ.target }
  obtain ⟨d,hd,he⟩ := hc y' δ (fun i => (hγ i).2)
  refine ⟨sendClass E.base p f k _ (h.slot y') d,?_,(A.send_value p E z (h.slot y') d).trans he⟩
  exact (send_travels E.base p f k (h.slot x') (h.slot y') (δ.map h.continuous) (γ.map continuous_suffix)
    (fun i => h.slot (δ i)) c d).mp hd

theorem flat (c : ∀ x : U, betti p f (h.point x) k)
    (hc : ∀ (x y : U) (γ : Path x y), (∀ i, l (γ i).val = l x.val) →
      Travels p f k (γ.map h.continuous) (c x) (c y))
    (he : ∀ x : U, A.period p E z (h.point x) (c x) = v x.val) : A.Continued p E z h l v :=
  fun x => ⟨c x,fun y γ hγ => ⟨c y,hc x y γ hγ,he y⟩⟩

end Regions
end SharpPeriods.Schemes
