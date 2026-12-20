module

public import PeriodGeometricStrata.Family

@[expose] public section

/-!
# Linearity and change of coordinates for homology over a path
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricStrata

open scoped Schemes
open Schemes
variable {S X Y T : Schemes.Space} [LocallyOfFiniteType S.hom]
  (p : X ⟶ S) (i : Y ⟶ X) (k : ℕ) {s t : Point S}

def move (e : s = t) : betti p i s k ≃ₗ[ℂ] betti p i t k :=
  LinearEquiv.cast (M := fun x => ↥(betti p i x k)) e

theorem travel_congr {s' t' : Point S} (γ : Path s t) (δ : Path s' t')
    (hs : s = s') (ht : t = t') (h : ∀ z, γ z = δ z)
    (b : betti p i s k) (c : betti p i t k) :
    Schemes.Travels p i k γ b c ↔ Schemes.Travels p i k δ (move p i k hs b) (move p i k ht c) := by
  subst s'
  subst t'
  have e := Path.ext (funext h)
  subst δ
  rfl

variable [LocallyOfFiniteType T.hom] (u : T ⟶ S) (w : Point T)

def lin : betti (pr₂ p u) (pullMap p u i) w k ≃ₗ[ℂ] betti p i (along u w) k :=
  let H := Cycles.Transport.singular k
  ((H.mapIso (pointIso _ _ w)).toLinearEquiv.trans ((geometric p i u).betti k w).toLinearEquiv).trans
    (H.mapIso (pointIso p i (along u w))).symm.toLinearEquiv

theorem lin_apply (c) : lin p i k u w c = rebase p i k u w c := rfl

end SharpPeriods.GeometricStrata
