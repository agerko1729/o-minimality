module

public import PeriodLocalPeriods.Patch
public import PeriodSchemes.Identification

@[expose] public section

/-!
# Linear identification and transport on the actual fibers
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

open Cycles.Transport
variable {S X Y : Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X) (U : Patch S)
  (t : U.parameter) (k : ℕ)

def compare : betti (U.projection p) (U.mark p f) t k ≃ₗ[ℂ] betti p f (U.base t) k := by
  let e := rebase p f k U.enter t
  let h := ((singular k).map (Canonical.comparison p f U.enter t).hom).hom
  have he : (h : _ → _) = e := funext (fun x => (Canonical.rebase_eq _ _ _ _ k x).symm)
  exact LinearEquiv.ofBijective h (by rw [he]; exact e.bijective)

theorem compare_eq (x : betti (U.projection p) (U.mark p f) t k) :
    compare p f U t k x = rebase p f k U.enter t x :=
  (Canonical.rebase_eq _ _ _ _ k x).symm

theorem travel {s : U.parameter} (γ : Path s t)
    (x : betti (U.projection p) (U.mark p f) s k) (y : betti (U.projection p) (U.mark p f) t k) :
    Travels (U.projection p) (U.mark p f) k γ x y ↔
      Travels p f k (γ.map U.continuous) (compare p f U s k x) (compare p f U t k y) := by
  rw [compare_eq,compare_eq]
  exact base_travels p f k U.enter γ x y

namespace Atlas

variable {p f U k} (A : Atlas p f U) (z : A.Classes k)

def value (s : U.parameter) : betti p f (U.base s) k →ₗ[ℂ] ℂ :=
  (A.regions.period (U.projection p) A.layout z s).comp (compare p f U s k).symm.toLinearMap

theorem value_eq (s : U.parameter) (x : betti (U.projection p) (U.mark p f) s k) :
    A.value z s (compare p f U s k x) = A.regions.period (U.projection p) A.layout z s x := by
  exact congrArg (A.regions.period (U.projection p) A.layout z s) ((compare p f U s k).symm_apply_apply x)

end Atlas
end SharpPeriods.LocalPeriods
