module

public import PeriodHodgeCurves.Cover
public import PeriodHodgeFlags

@[expose] public section

/-!
# Definability follows from a meromorphic boundary test
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeCurves

open RationalEtale RationalFunctions HodgeCoordinates
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R}
  {ι : Type} (p : Pt R → ι → ℂ)

open Boxes Volumes
open AffineRings (CPoly)
open RationalSections (D)
open SharpLN.LN (RealSpace)

theorem defined [IsNoetherianRing R] (h : Regular p) (hp : Nonzero p) (E : AffineRings.Affine R) :
    Defined p E := by
  obtain ⟨s,hs,meet⟩ := cover p h hp
  choose a k he ha using fun r : s => hs r.prop
  intro i j
  let g (r : s) := fun x : Pt R => x (a r i) / x (a r j)
  have eq (x : Pt R) (r : s) (hr : x r.val ≠ 0) : ratio p i j x = g r x :=
    equal_ratio p hp (ha r x) (k:=k r) (by rwa [he r]) i j
  have u (r : s) : D (fun w : RealSpace (2+E.dim) =>
      E.value r.val (suffix w) ≠ 0 ∧ w ∈ RationalSections.Graph E (g r)) := by
    have t := ((E.polynomial r.val).copy (Copy.right 2 E.dim)).eqv (CPoly.const 0)
    exact (D.signs t).neg.both (HodgeFlags.fraction E _ _)
  refine D.iff' (Converse.Def.any u) fun w => ?_
  constructor
  · rintro ⟨r,hr,x,hx,hv⟩
    rw [← hx,E.value_store] at hr
    exact ⟨x,hx,(eq x r hr).trans hv⟩
  rintro ⟨x,hx,hv⟩
  obtain ⟨r,hr⟩ := meet x
  exact ⟨r,by rwa [← hx,E.value_store],x,hx,(eq x r hr).symm.trans hv⟩

theorem criterion [Algebra.Smooth ℂ R] [Fintype ι] {d : Fin n → Derivation ℂ R R}
    (ht : Variation.Coordinates t d) (E : AffineRings.Affine R) (h : Holomorphic p t)
    (hp : Nonzero p) (T : Table t) :
    (Regular p ↔ Extends p T) ∧ (Defined p E ↔ Extends p T) := by
  have := Algebra.FiniteType.isNoetherianRing ℂ R
  have a := fun v => defined p v hp E
  have b := fun v => extend p (E:=E) v h T
  have c := regular p ht h T
  exact ⟨⟨fun v => b (a v),c⟩,⟨b,fun v => a (c v)⟩⟩

end SharpPeriods.HodgeCurves
