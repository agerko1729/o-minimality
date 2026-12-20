module

public import PeriodMarkedScheme.Presentation

@[expose] public section

/-!
# Projection, affine coordinates and uniqueness of the character
-/

noncomputable section

namespace SharpPeriods.MarkedScheme

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)


@[simp] theorem spec (x : Character B) : atPt (specMap x)=x := (affineHomeo B).symm_apply_apply x

theorem along {A : Type} [CommRing A] [Algebra ℂ A] (f : A →ₐ[ℂ] B) (x : Pt B) :
    atPt (Schemes.along (specMap f) x)=(atPt x).comp f :=
  Schemes.spec_inj (by simp [Schemes.along,atPt])

variable (P)
def base (x : Pt P.Ring) : Pt B := Schemes.along (projection P) x
def coord (x : Pt P.Ring) := atPt x P.t

theorem project (x : Pt P.Ring) (a : B) : atPt (base P x) a=atPt x (P.c a) := by
  rw [base,along];rfl

theorem inside (x : Pt P.Ring) (i : Fin n) : coord P x≠atPt (base P x) (P.a i) := by
  have h := ((P.unit i).map (atPt x)).ne_zero
  rw [map_sub,← project] at h
  exact sub_ne_zero.mp h

theorem unique {u v : Pt P.Ring} (p : base P u=base P v) (q : coord P u=coord P v) : u=v := by
  apply (affineHomeo _).symm.injective
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers P.den)
  refine Polynomial.ringHom_ext (fun b => ?_) q
  change atPt u (P.lift (Polynomial.C b))=atPt v (P.lift (Polynomial.C b))
  rw [P.constant,← project,← project,p]


end SharpPeriods.MarkedScheme
