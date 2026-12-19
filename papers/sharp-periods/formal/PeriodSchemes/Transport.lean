module

public import PeriodSchemes.ClosedPoint
public import PeriodSchemes.Continuous
public import PeriodSchemes.FiberMap

@[expose] public section

/-!
# Transport on the actual Betti homology of relative fibers
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open Cycles.Transport

variable {X Y S : Space} (p : X ⟶ S) (f : Y ⟶ X) (s : Point S)

abbrev actual := pair (range (along (fiberMap p s f)))

abbrev betti (k : ℕ) := (singular k).obj (actual p f s)

variable [IsClosedImmersion s.left]

def pointIso : actual p f s ≅ (points p f).fiber s :=
  ofHomeomorph (fiberHomeo p s) (fiber_mem p s f)

def identify (k : ℕ) : betti p f s k ≃ (singular k).obj ((points p f).fiber s) :=
  ((forget (ModuleCat ℂ)).mapIso ((singular k).mapIso (pointIso p f s))).toEquiv

variable {s} {t : Point S} [IsClosedImmersion t.left] (k : ℕ) (γ : Path s t)

def Travels (c : betti p f s k) (d : betti p f t k) : Prop :=
  (points p f).Travels γ (singular k) (identify p f s k c) (identify p f t k d)

variable {T : Space} (u : T ⟶ S) (w : Point T)
  [IsClosedImmersion w.left] [IsClosedImmersion (along u w).left]

def rebase : betti (pr₂ p u) (pullMap p u f) w k ≃ betti p f (along u w) k :=
  ((identify _ _ _ _).trans ((geometric p f u).equiv k w)).trans (identify _ _ _ _).symm

variable {w} {w' : Point T} [IsClosedImmersion w'.left] [IsClosedImmersion (along u w').left]

theorem base_travels (δ : Path w w') (c : betti (pr₂ p u) (pullMap p u f) w k)
    (d : betti (pr₂ p u) (pullMap p u f) w' k) :
    Travels _ _ k δ c d ↔ Travels p f k (δ.map (continuous_along u)) (rebase p f k u w c) (rebase p f k u w' d) := by
  simp only [Travels,rebase,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact (geometric p f u).travels _ k _ _
end SharpPeriods.Schemes
