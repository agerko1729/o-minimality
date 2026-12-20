module

public import PeriodCurveTest.Trait
public import PeriodCurveTest.Change
public import PeriodCurveTest.Derivatives

@[expose] public section

/-!
# Euler operators relative to a parameter of arbitrary positive order
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

namespace Trait

variable {k S L : Type} [Field k] [CommRing S] [Field L] [Algebra k L] [Algebra S L] (T : Trait k S L)

local notation "φ" => algebraMap S L

theorem logarithm (u : Sˣ) (e : ℕ) :
    ∃ v : S, T.diff.op (φ ((u:S)*T.t^e)) = φ ((e:S) + T.t*v) * φ ((u:S)*T.t^e) := by
  obtain ⟨z,hz⟩ := T.regular u
  have he : T.diff.op (φ (T.t^e)) = φ ((e:S)*T.t^e) := by
    cases e with
    | zero => simp [T.diff.one]
    | succ n => rw [map_mul,map_pow,map_natCast,T.diff.power,T.parameter]; push_cast;ring
  refine ⟨z*(↑u⁻¹:S),?_⟩
  rw [map_mul,T.diff.product,hz,he,← map_mul,← map_mul,← map_add,← map_mul,← map_mul]
  congr 1
  linear_combination -(T.t*z*T.t^e) * Units.inv_mul u

variable [CharZero k] [Algebra k S] [IsScalarTower k S L]

def rational := (algebraMap k S).comp (Rat.castHom k)

/-- Normalization by a nonzero element vanishing at the place. -/
structure Parameter (z : S) where
  degree : ℕ
  positive : 0 < degree
  unit : Sˣ
  order : z = (unit:S)*T.t^degree
  factor : S
  residue : T.t ∣ factor - rational (k := k) (S := S) (degree:ℚ)⁻¹
  normalized : φ factor * T.diff.op (φ z) = φ z

omit [IsScalarTower k S L] in
theorem parameter_exists [IsDomain S] [IsDiscreteValuationRing S] {z : S} (hn : z ≠ 0) (hu : ¬ IsUnit z) :
    Nonempty (T.Parameter z) := by
  obtain ⟨e,u,he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn T.prime
  have hp : 0 < e := Nat.pos_of_ne_zero fun h => hu (by rw [he,h,pow_zero,mul_one]; exact u.isUnit)
  obtain ⟨v,hv⟩ := T.logarithm u e
  let d := (e:S) + T.t*v
  let a := rational (k := k) (S := S) (e:ℚ)⁻¹
  have ha : (e:S) * a = 1 := by
    rw [← map_natCast (rational (k := k) (S := S)),← map_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'),map_one]
  have hw : IsUnit d := by
    have hx : IsUnit (d + T.t*(-v)) := by
      rw [show d + T.t * (-v) = (e:S) by dsimp [d];ring]
      exact isUnit_of_dvd_one ⟨_,ha.symm⟩
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hx).resolve_right
      (fun h => T.prime.not_isUnit (isUnit_of_dvd_unit (dvd_mul_right _ _) h))
  let c := (↑hw.unit⁻¹:S)
  have hc : c*d = 1 := by rw [← hw.unit_spec]; exact Units.inv_mul hw.unit
  refine ⟨⟨e,hp,u,he,c,⟨-(c*v*a),?_⟩,?_⟩⟩
  · change c - a = _
    change c * ((e:S) + T.t*v) = 1 at hc
    linear_combination a * hc - c * ha
  · rw [he,hv,← mul_assoc,← map_mul,hc,map_one,one_mul]

namespace Parameter

variable {T} {z : S} (P : T.Parameter z) {r : ℕ} (A : Matrix (Fin r) (Fin r) L)

def diff := scale T.diff (φ P.factor)

def euler : EulerOp S (Row L r) where
  t := z
  constants := (T.euler A).constants
  op :=
    { toFun x := P.factor • T.operator A x
      map_zero' := by rw [map_zero,smul_zero]
      map_add' _ _ := by rw [map_add,smul_add] }
  linear b x := by
    change P.factor • (T.euler A).op ((T.euler A).constants b • x) = _
    rw [(T.euler A).linear,smul_comm]
    rfl
  shift x := by
    change P.factor • T.operator A (z • x) = z • x + z • P.factor • T.operator A x
    rw [← IsScalarTower.algebraMap_smul L z,T.product,smul_add,← IsScalarTower.algebraMap_smul L P.factor,
      smul_smul,P.normalized]
    simp only [IsScalarTower.algebraMap_smul]
    rw [smul_comm P.factor]

theorem change : Change (T.euler A) (P.euler A) P.degree :=
  ⟨P.positive,⟨P.unit,P.order⟩,⟨P.factor,P.residue,fun _ => rfl⟩⟩

end Parameter
end Trait

end SharpPeriods.CurveTest
