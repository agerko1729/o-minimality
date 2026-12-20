module

public import PeriodCurveTest.Projection
public import PeriodCurveTest.Conjugates
public import PeriodCurveTest.Family
public import PeriodCurveTest.Parameter

@[expose] public section

/-!
# Regular singularity and rational exponents after restriction of scalars
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open Descent Matrix

section Scalar

variable {k S L : Type} [Field k] [CharZero k] [CommRing S] [Field L]
  [Algebra k S] [Algebra k L] [Algebra S L] [IsScalarTower k S L]
  {T : Trait k S L} {z : S} (P : T.Parameter z) {r : ℕ}
  (A : Matrix (Fin r) (Fin r) L)

theorem Trait.Parameter.acts (x : Row L r) :
    (P.euler A).op x = acts P.diff (algebraMap S L P.factor • A) x := by
  funext j
  change P.factor • (T.diff.op (x j) + ∑ i, x i * A i j) =
    algebraMap S L P.factor * T.diff.op (x j) + ∑ i, x i * (algebraMap S L P.factor * A i j)
  rw [Algebra.smul_def,mul_add,Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => mul_left_comm ..)

end Scalar

section Descend

variable {K F R S H L M J : Type} [Field K] [Field F] [Field H] [Field L]
  [Algebra K F] [Algebra K L] [Module.Finite K F] [Algebra.IsSeparable K F]
  [CommRing R] [IsDomain R] [Algebra R H] [IsDiscreteValuationRing R] [IsFractionRing R H]
  [CommRing S] [IsDomain S] [Algebra S L] [IsDiscreteValuationRing S] [IsFractionRing S L]
  [Algebra R S] [Algebra R L] [IsScalarTower R S L] [Fintype J]
  [AddCommGroup M] [Module K M] [Module F M] [IsScalarTower K F M]
  {n m r : ℕ}

def liftRows (g : H →ₐ[R] L) : Row H m →ₗ[R] Row L m where
  toFun x i := g (x i)
  map_add' x y := by ext i; exact map_add g _ _
  map_smul' c x := by ext i; exact map_smul g.toLinearMap c (x i)

variable {D : Calculus K (Fin n)} {U : Calculus F (Fin n)} (h : Extends U D) (B : Connection U M)
  (V : Basis K M m) (W : Basis F M r) (f : J → F →ₐ[K] L)
  (hf : Function.Injective f) (hd : Fintype.card J = Module.finrank K F)
  (g : H →ₐ[R] L) (E : EulerOp R (Row H m)) (ht : Irreducible E.t)
  {k : Type} [Field k] [CharZero k] [Algebra k S] [Algebra k L] [IsScalarTower k S L]
  (T : Trait k S L) (P : T.Parameter (algebraMap R S E.t))
  (v : Fin n → L) (A : J → Matrix (Fin r) (Fin r) L)

include hf hd ht in
/-- Restriction of scalars is tested after splitting a separable
extension into its conjugate factors. The ground field of the
curve may contain new constants. -/
theorem restriction
    (hb : ∀ y, P.diff.op (algebraMap K L y) = ∑ i, v i * algebraMap K L (D.diff i y))
    (he : ∀ x, liftRows g (E.op x) =
      acts P.diff (pullMatrix (algebraMap K L) v ((B.restrict h).matrix V)) (liftRows g x))
    (ha : ∀ j, algebraMap S L P.factor • A j = pullMatrix (f j).toRingHom v (B.matrix W))
    (hw : ∀ j, Nearby.Regular (T.euler (A j))) : Nearby.Regular E := by
  let C := conjugates V W f
  obtain ⟨Z,hZ⟩ := recovery V W f hf hd
  let w := (C.restrictScalars R).comp (liftRows g)
  refine descend E (fun j => P.euler (A j)) g w Z (fun x i => congrFun (hZ (liftRows g x)) i)
    ht T.prime P.positive P.order (fun _ => rfl) ?_ (fun j => (P.change _).regular (hw j))
  intro j x
  let U := (rows V W).map (f j)
  change liftRows g (E.op x) ᵥ* U = (P.euler (A j)).op (liftRows g x ᵥ* U)
  rw [he,P.acts,ha]
  exact (acts_map P.diff U _ _ (transition V W (f j) B h P.diff v (chain (f j) h P.diff v hb)) _).symm

end Descend

end SharpPeriods.CurveTest
