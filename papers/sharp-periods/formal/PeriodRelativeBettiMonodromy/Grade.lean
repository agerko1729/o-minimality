module

public import PeriodRelativeBettiMonodromy.Bound

@[expose] public section

/-!
# Transport on each weight quotient satisfies the same identity
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Monodromy

open scoped BigOperators

open CategoryTheory AlgebraicGeometry GeometricPeriods Module
open scoped Schemes

variable {V : Type} [AddCommGroup V] [Module ℂ V] {T U : Submodule ℂ V}
  {f : V ≃ₗ[ℂ] V} {k n : ℕ}

theorem Killed.grade (h : Killed f k n) (ht : RationalHodge.Agrees f T T)
    (hu : RationalHodge.Agrees f U U) : Killed (RationalHodge.map f ht hu) k n := by
  let g := RationalHodge.restrict f hu
  let A := RationalHodge.low T U
  have he : Killed g k n := sub g f U.subtype.toAddMonoidHom (fun _ => rfl) Subtype.val_injective h
  exact quotient g _ A.mkQ.toAddMonoidHom (fun _ => rfl) A.mkQ_surjective he

open Matrix Exponential

theorem Killed.refine (h : Killed f k n) (hk : 0 < k) {L : Set V} (hL : Hodge.Full L)
    (hi : ∀ v ∈ L, f v ∈ L) : Killed f (exponent (finrank ℂ V)) (finrank ℂ V) := by
  obtain ⟨r,b,rfl⟩ := hL
  rw [← b.finrank_eq,finrank_fin_fun]
  let g := (b.trans f).trans b.symm
  let T := LinearMap.toMatrixAlgEquiv' g.toLinearMap
  have he (v) : f (b v) = b (T *ᵥ v) := by
    rw [show T *ᵥ v = g v from LinearMap.toMatrix'_mulVec _ _]
    exact (b.apply_symm_apply _).symm
  have hg : Killed g k n :=
    sub _ _ b.toLinearMap.toAddMonoidHom (fun _ => b.apply_symm_apply _) b.injective h
  have hq : QuasiUnipotent T := by
    refine ⟨k,hk.ne',n,?_⟩
    simpa only [map_pow,map_sub,map_one,map_zero] using congrArg LinearMap.toMatrixAlgEquiv' hg
  have ha (j : Fin r) : ∃ a : Fin r → ℤ, T.col j = Hodge.intVector a := by
    have hj : Hodge.intVector (Pi.single j 1) = Pi.single j 1 := by
      ext i
      simp [Hodge.intVector,Pi.single_apply]
    obtain ⟨a,ha⟩ := hi (b (Pi.single j 1)) ⟨Pi.single j 1,congrArg b hj⟩
    rw [he,mulVec_single_one] at ha
    exact ⟨a,b.injective ha.symm⟩
  choose a ha using ha
  have ht : Hodge.IntegralMatrix T := by
    refine ⟨1,fun i j => a j i,isUnit_one,?_⟩
    rw [mul_one,one_mul]
    ext i j
    exact congrFun (ha j) i
  exact from_matrix f b he (uniform hq ht)

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {s : Schemes.Point S}
  {l : ℕ} {depth : Fin l → ℕ} {z : MixedComparison.Data P depth} (w : RationalHodge.Weights z)
  {γ : Path s s}

theorem Bound.weights (h : Bound P γ) (i : Fin l) :
    Killed (RationalHodge.act γ 1 γ.target w i) (exponent (rank P s)) (rank P s) :=
  h.cohomology.grade (RationalHodge.moves γ 1 γ.target w i.castSucc) (RationalHodge.moves γ 1 γ.target w i.succ)

theorem Bound.graded (h : Bound P γ) (r : RationalHodge.RationalData z) (i : Fin l) :
    Killed (RationalHodge.act γ 1 γ.target w i)
      (exponent (finrank ℂ (z.1.grade s i))) (finrank ℂ (z.1.grade s i)) :=
  (h.weights w i).refine (positive _) (RationalHodge.full w r s i)
    (fun a => (RationalHodge.preserves_integral γ 1 γ.target w i a).mpr)

end SharpPeriods.RelativeBetti.Monodromy
