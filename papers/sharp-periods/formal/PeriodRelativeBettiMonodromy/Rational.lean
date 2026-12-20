module

public import PeriodRelativeBettiMonodromy.Endpoint

@[expose] public section

/-!
# Monodromy on the rational derived image and singular cohomology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Monodromy

open scoped BigOperators

open CategoryTheory HomologicalComplex Function Module GeometricPeriods AlgebraicGeometry
open scoped Schemes
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) {s t : Schemes.Point S} (γ : Path s t)

def scalar (x : Schemes.Point S) : Coefficients.stalk P x →ₗ[ℚ] P.space.V P.degree x :=
  (Coefficients.spanQ P x).subtype.comp (Coefficients.atFiber P x).toLinearMap

theorem injective (x : Schemes.Point S) : Injective (scalar P x) :=
  Subtype.val_injective.comp (Coefficients.atFiber P x).injective

theorem mapsQ : (Coefficients.spanQ P s).map ((forms P γ).restrictScalars ℚ).toLinearMap = Coefficients.spanQ P t := by
  let _ := finite_fibers P.p P.i P.degree s
  let _ := finite_fibers P.p P.i P.degree t
  have he (v : P.space.V P.degree s) :
      forms P γ v ∈ Coefficients.spanQ P t ↔ v ∈ Coefficients.spanQ P s :=
    (Coefficients.values_iff _ _ _).trans
      ((RationalHodge.agrees_fractions _ (RationalHodge.lattice P γ 1 γ.target) v).trans
        (Coefficients.values_iff _ _ _).symm)
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (he w).mpr hw
  intro hv
  obtain ⟨w,rfl⟩ := (forms P γ).surjective v
  exact ⟨w,(he w).mp hv,rfl⟩

def moveQ : Coefficients.stalk P s ≃ₗ[ℚ] Coefficients.stalk P t :=
  ((Coefficients.atFiber P s).trans (((forms P γ).restrictScalars ℚ).ofSubmodules _ _ (mapsQ P γ))).trans
    (Coefficients.atFiber P t).symm

theorem move_value (a : Coefficients.stalk P s) : scalar P t (moveQ P γ a) = forms P γ (scalar P s a) :=
  congrArg Subtype.val ((Coefficients.atFiber P t).apply_symm_apply _)

theorem move_iff (a : Coefficients.stalk P s) (b : Coefficients.stalk P t) :
    moveQ P γ a = b ↔ ∃ v : cohom ℚ (P.space.bundle.pull γ) P.degree,
      restrictQ P.space P.degree γ 0 γ.source v = Coefficients.fiber P s a ∧
      restrictQ P.space P.degree γ 1 γ.target v = Coefficients.fiber P t b := by
  rw [← travelsQ _ _ P.stable, Coefficients.representative, Coefficients.representative]
  change _ ↔ forms P γ (scalar P s a) = scalar P t b
  rw [← move_value,(injective P t).eq_iff]

def cohomMove : cohom ℚ (P.space.pair s) P.degree ≃ₗ[ℚ] cohom ℚ (P.space.pair t) P.degree :=
  ((Coefficients.fiber P s).symm.trans (moveQ P γ)).trans (Coefficients.fiber P t)

theorem cohom_iff (a : cohom ℚ (P.space.pair s) P.degree) (b : cohom ℚ (P.space.pair t) P.degree) :
    cohomMove P γ a = b ↔ ∃ v : cohom ℚ (P.space.bundle.pull γ) P.degree,
      restrictQ P.space P.degree γ 0 γ.source v = a ∧ restrictQ P.space P.degree γ 1 γ.target v = b := by
  obtain ⟨u,rfl⟩ := (Coefficients.fiber P s).surjective a
  obtain ⟨w,rfl⟩ := (Coefficients.fiber P t).surjective b
  rw [cohomMove,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    (Coefficients.fiber P t).injective.eq_iff,move_iff]

theorem rank_stalk (x : Schemes.Point S) : rank P x = finrank ℚ (Coefficients.stalk P x) := by
  let _ := finite_fibers P.p P.i P.degree x
  obtain ⟨r,A,B,_⟩ := Scalar.basis (P.space.pair x) P.degree
  rw [(Coefficients.fiber P x).finrank_eq, (Scalar.identify ℚ _ _).finrank_eq, finrank_eq_card_basis A]
  change finrank ℂ (P.cycles x) = _
  rw [← Subspace.dual_finrank_eq]
  exact finrank_eq_card_basis B

variable {P} {γ : Path s s}

theorem Bound.rational (h : Bound P γ) : Killed (moveQ P γ) (exponent (rank P s)) (rank P s) :=
  sub _ _ (scalar P s).toAddMonoidHom (move_value P γ) (injective P s) h.cohomology

theorem Bound.singularQ (h : Bound P γ) : Killed (cohomMove P γ) (exponent (rank P s)) (rank P s) := by
  apply quotient _ _ (Coefficients.fiber P s).toLinearMap.toAddMonoidHom _ (Coefficients.fiber P s).surjective h.rational
  intro v
  exact congrArg (fun a => Coefficients.fiber P s (moveQ P γ a)) ((Coefficients.fiber P s).symm_apply_apply v).symm

end SharpPeriods.RelativeBetti.Monodromy
