module

public import PeriodSchemePeriods.CoverMap
public import PeriodSchemes.Canonical
public import PeriodSchemes.Transport

@[expose] public section

/-!
# Regular pushforward in relative Betti homology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open Cycles.Transport

namespace CoverMap

variable {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {X Y Z W : Space}
  {p : X ⟶ affine K} {f : Y ⟶ X} {C : Cover X m}
  {q : Z ⟶ affine L} {g : W ⟶ Z} {D : Cover Z m} {u : K →ₐ[ℂ] L}
  (h : CoverMap p f C q g D u)
  (s : Point (affine L))

abbrev target := along (specMap u) s

def fiberMorphism : fiber q s ⟶ fiber p (target (u := u) s) :=
  toFiber _ _ (inclusion q s ≫ h.proj) (by
    rw [Category.assoc,h.slot,← Category.assoc,fiber_constant,from_constant])

theorem comm : h.fiberMorphism s ≫ inclusion p (target (u := u) s) = inclusion q s ≫ h.proj :=
  toFiber_fac _ _ _ _

theorem applies (x : Point (fiber q s)) :
    along (inclusion p (target (u := u) s)) (along (h.fiberMorphism s) x) = along h.proj (along (inclusion q s) x) := by
  unfold along
  rw [Category.assoc,Category.assoc,h.comm]

theorem marked {x : Point Z} (hx : x ∈ range (along g)) : along h.proj x ∈ range (along f) := by
  obtain ⟨y,rfl⟩ := hx
  refine ⟨along h.rel y,?_⟩
  unfold along
  rw [Category.assoc,Category.assoc,h.pair]

theorem toPair : MapsTo (along (h.fiberMorphism s)) (range (along (fiberMap q s g)))
    (range (along (fiberMap p (target (u := u) s) f))) := by
  intro x hx
  rw [fiber_mem,h.applies]
  exact h.marked ((fiber_mem _ _ _ _).mp hx)

def onPair : actual q g s ⟶ actual p f (target (u := u) s) :=
  ofMap ⟨_,continuous_along (h.fiberMorphism s)⟩ (h.toPair s)

def push (k : ℕ) : betti q g s k →ₗ[ℂ] betti p f (target (u := u) s) k :=
  ((singular k).map (h.onPair s)).hom

end CoverMap
end SharpPeriods.Schemes
