module

public import PeriodRelativeBettiMonodromy.Places
public import PeriodRelativeBettiMonodromy.Grade
public import PeriodRelativeBettiMonodromy.Rational
public import PeriodRelativeBettiMonodromy.Torsion

@[expose] public section

/-!
# Uniform local monodromy on actual homology, rational sheaves, and weight quotients
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Monodromy

open scoped BigOperators

open Set Filter Function CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods Module
open scoped Topology Schemes

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) {s : Schemes.Point S} (γ : Path s s)

structure Conclusion : Prop where
  homology : Bound P γ
  complex : Killed (forms P γ) (exponent (rank P s)) (rank P s)
  dimension : rank P s = finrank ℚ (Coefficients.stalk P s)
  rational : Killed (moveQ P γ) (exponent (rank P s)) (rank P s)
  singular : Killed (cohomMove P γ) (exponent (rank P s)) (rank P s)
  free : ∀ x, ((monodromyZ P γ ^ exponent (rank P s) - 1) ^ rank P s) x ∈ Universal.tor (integers P s)
  integral : (monodromyZ P γ ^ periodZ P s - 1) ^ (rank P s + 1) = 0
  graded : ∀ {l : ℕ} {depth : Fin l → ℕ} {z : MixedComparison.Data P depth}
    (w : RationalHodge.Weights z) (_ : RationalHodge.RationalData z) (i : Fin l),
    Killed (RationalHodge.act γ 1 γ.target w i)
      (exponent (finrank ℂ (z.1.grade s i))) (finrank ℂ (z.1.grade s i))

variable {P γ}

theorem Bound.conclusion (h : Bound P γ) : Conclusion P γ :=
  ⟨h,h.cohomology,rank_stalk P _,h.rational,h.singularQ,by simpa only [one_mul] using h.torsion 1,
    h.integral,fun w r i => h.graded w r i⟩

variable (P)

theorem geometric {c : ℝ} (f : C(punctured c,Schemes.Point S)) (h : Geometric f)
    {a : punctured c} (δ : Path a a) : Conclusion P (δ.map f.continuous) :=
  (puncture P f h δ).conclusion

structure Claims : Prop where
  orders : ∀ r, 0 < exponent r ∧ ∀ n, exponent r ∣ n ↔ ∀ d : ℕ, 0 < d → d.totient ≤ r → d ∣ n
  loops : ∀ (S : Schemes.Space) [Smooth S.hom] (P : Pair S) (c : ℝ)
    (f : C(punctured c,Schemes.Point S)), Geometric f → ∀ (a : punctured c) (γ : Path a a),
    Conclusion P (γ.map f.continuous)
  fields : ∀ (S : Schemes.Space) [Smooth S.hom] (P : Pair S)
    (R L : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
    [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]
    (T : CurveTest.Trait ℂ R L) (p : FieldPoint S L),
    ∃ (V : CurveTest.Expansion T) (U : Op S) (h : p.center ∈ U.val), ∀ᶠ c in atBot, Realized P T p V U h c
  paths : ∀ (S : Schemes.Space) [Smooth S.hom] (P : Pair S) (s t : Schemes.Point S) (γ : Path s t)
    (a : Coefficients.stalk P s) (b : Coefficients.stalk P t), moveQ P γ a = b ↔
    ∃ v : cohom ℚ (P.space.bundle.pull γ) P.degree,
      restrictQ P.space P.degree γ 0 γ.source v = Coefficients.fiber P s a ∧
      restrictQ P.space P.degree γ 1 γ.target v = Coefficients.fiber P t b
  integers : ∀ (S : Schemes.Space) [Smooth S.hom] (P : Pair S) (s t : Schemes.Point S) (γ : Path s t)
    (a : integers P s) (b : integers P t), moveZ P.degree P.space P.stable γ a = b ↔
    into P.degree P.space γ 0 γ.source a = into P.degree P.space γ 1 γ.target b

theorem verified : Claims where
  orders r := ⟨positive r,fun _ => ⟨fun h _ hd ht => (controls hd ht).trans h,exponent_dvd⟩⟩
  loops _ _ P _ f h _ γ := geometric P f h γ
  fields _ _ P _ _ _ _ _ _ _ _ _ _ _ T p := place P T p
  paths _ _ P _ _ γ a b := move_iff P γ a b
  integers _ _ P _ _ γ a b := integer_iff P.degree P.space P.stable γ a b

end SharpPeriods.RelativeBetti.Monodromy
