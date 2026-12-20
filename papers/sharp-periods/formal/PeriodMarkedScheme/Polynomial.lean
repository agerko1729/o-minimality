module

public import PeriodMarkedScheme.Characters
public import PeriodBettiModel.Joint

@[expose] public section

/-!
# Continuous evaluation on the total space of the moving line
-/

noncomputable section

namespace SharpPeriods.MarkedScheme

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)


open Polynomial (aevalTower)
abbrev Input := BettiModel.Graph (model M).space

def poly (z : Input M) := aevalTower (atPt z.val.1) z.val.2

theorem poly_c (z : Input M) (a : B) : poly M z (Polynomial.C a)=atPt z.val.1 a := by simp [poly]
theorem poly_x (z : Input M) : poly M z Polynomial.X=z.val.2 := by simp [poly]

theorem poly_continuous : Continuous (poly M) := by
  refine (AffineRings.continuous_iff _).mpr fun p => ?_
  induction p using Polynomial.induction_on' with
  | add p q h k =>
    simp only [map_add]
    exact h.add k
  | monomial a b =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,poly_c,poly_x]
    exact ((continuous b).comp (continuous_fst.comp continuous_subtype_val)).mul
      ((continuous_snd.comp continuous_subtype_val).pow a)

def window (z : Input M) : Schemes.window P.den := ⟨poly M z,by
  change poly M z (∏ i,P.factor i)≠0
  rw [map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [Poles.factor,map_sub,poly_x,poly_c]
  exact sub_ne_zero.mpr (z.property i)⟩

def lift (z : Input M) : Pt P.Ring := specMap (Schemes.extend P.den (window M z))
theorem lift_continuous : Continuous (lift M) :=
  (affineHomeo _).continuous_toFun.comp
    ((Schemes.continuous_extend P.den).comp ((poly_continuous M).subtype_mk _))

theorem value (z : Input M) (a : Polynomial B) :
    atPt (lift M z) (P.lift a)=poly M z a := by
  rw [lift,spec]
  exact Schemes.extend_localize P.den (window M z) a

theorem coord_lift (z : Input M) : coord P (lift M z)=z.val.2 := (value M z Polynomial.X).trans (poly_x M z)
theorem base_lift (z : Input M) : base P (lift M z)=z.val.1 := by
  apply (affineHomeo B).symm.injective
  apply AlgHom.ext
  intro a
  change atPt (base P (lift M z)) a=atPt z.val.1 a
  rw [project,← P.constant,value,poly_c]


end SharpPeriods.MarkedScheme
