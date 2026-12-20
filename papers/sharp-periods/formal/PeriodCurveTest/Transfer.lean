module

public import PeriodCurveTest.Restriction
public import PeriodCurveTest.Lifts
public import PeriodCurveTest.Uniqueness
public import PeriodCurveTest.Presentation

@[expose] public section

/-!
# Curve tests on the original coefficients imply tameness on transverse pullbacks
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open Descent

variable {k R H G F : Type} [Field k] [CommRing R] [Field H] [CharZero H] [Algebra k H] [Algebra R H]
  [Field G] [Field F] [Algebra G F]
  {T : Trait k R H} {b : G →+* H} {c : ℂ →+* k} {p : Finset ℂ}

theorem Lifts.derivative (L : Lifts T b c p F) {t : R} (h : t = T.t)
    (P : L.curve.Parameter (algebraMap R L.S t)) (x : H) :
    P.diff.op (L.g x) = L.g (T.diff.op x) := by
  subst t
  refine unique_curve L.g.toRingHom T.diff P.diff T.finite ?_ ?_ x
  · intro z
    obtain ⟨w,hw⟩ := L.contains z
    change algebraMap L.S L.L P.factor * L.curve.diff.op (L.g (algebraMap k H z)) = L.g (T.diff.op (algebraMap k H z))
    rw [hw,L.curve.scalar,T.scalar,map_zero,mul_zero]
  · change P.diff.op (L.g (algebraMap R H T.t)) = L.g (T.diff.op (algebraMap R H T.t))
    rw [T.parameter,L.g.commutes,IsScalarTower.algebraMap_apply R L.S L.L]
    exact P.normalized

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R H]
  [Module.Finite G F] [Algebra.IsSeparable G F]
  {M A : Type} [AddCommGroup M] [Module G M] [Module F M] [IsScalarTower G F M]
  [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  {n m r : ℕ} {D : Calculus G (Fin n)} {U : Calculus F (Fin n)}
  (B : Connection U M) (h : Extends U D) (V : Basis G M m) (W : Basis F M r)
  (u : Fin n → A) (Y : Fin n → Matrix (Fin r) (Fin r) A) (f : A →+* F)
  (β : ℂ →+* G) (x : Fin n → G)

theorem transfer (hs : Test u Y)
    (hf : ∀ z, f (algebraMap ℂ A z) = algebraMap G F (β z))
    (hu : ∀ i, f (u i) = algebraMap G F (x i)) (hy : ∀ i a b, f (Y i a b) = B.matrix W i a b)
    (T : Trait k R H) (b : G →+* H) (c : ℂ →+* k) (hk : Cardinal.mk k ≤ Cardinal.mk ℂ)
    (hβ : ∀ z, b (β z) = algebraMap k H (c z))
    (v : Fin n → H) (hv : ∀ i, T.diff.op (b (x i)) = v i)
    (hb : ∀ y, T.diff.op (b y) = ∑ i, v i * b (D.diff i y))
    (E : EulerOp R (Row H m)) (ht : E.t = T.t)
    (he : ∀ y, E.op y = acts T.diff (pullMatrix b v ((B.restrict h).matrix V)) y) : Nearby.Regular E := by
  obtain ⟨p,hp⟩ := hs.specialize
  let L := (lifts (F := F) T b c p E.constants hk).some
  let P : L.curve.Parameter (algebraMap R L.S E.t) := ht.symm ▸ L.change
  have hd := L.derivative ht P
  let f' := fun j => (L.f j).toRingHom.comp f
  let Z := fun j => L.curve.matrix u Y (f' j)
  let v' := fun i => L.g (v i)
  refine restriction h B V W L.f L.injective L.degree L.g E (ht.symm ▸ T.prime) L.curve P v' Z ?_ ?_ ?_ ?_
  · intro y
    simp only [L.extends_base,hd,hb,map_sum,map_mul]
    rfl
  · intro y
    rw [he]
    funext a
    change L.g (T.diff.op (y a) + ∑ j, y j * pullMatrix b v ((B.restrict h).matrix V) j a) =
      P.diff.op (L.g (y a)) + ∑ j, L.g (y j) * pullMatrix (algebraMap G L.L) v' ((B.restrict h).matrix V) j a
    simp only [hd,map_add,pullMatrix_apply,map_sum,map_mul,L.extends_base]
    rfl
  · intro j
    have hh (i : Fin n) : P.diff.op (f' j (u i)) = v' i := by
      change P.diff.op (L.f j (f (u i))) = L.g (v i)
      rw [hu,(L.f j).commutes,L.extends_base,hd,hv]
    ext a d
    rw [pullMatrix_apply]
    change algebraMap L.S L.L P.factor * (∑ i, L.curve.diff.op (f' j (u i)) * f' j (Y i a d)) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc]
    change P.diff.op (f' j (u i)) * L.f j (f (Y i a d)) = v' i * L.f j (B.matrix W i a d)
    rw [hh,hy]
  · intro j
    apply hp L.S L.L L.curve (f' j)
    intro z hz
    change L.f j (f (algebraMap ℂ A z)) = _
    rw [hf,(L.f j).commutes,L.extends_base,hβ,L.fixed _ hz]

end SharpPeriods.CurveTest
