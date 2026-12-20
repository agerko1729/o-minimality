module

public import PeriodRelativeBettiRational.Cochain

@[expose] public section

/-!
# Change of coefficients is a quasi-isomorphism on finite homology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Rational

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite Module

theorem iso_of_basis {V : ModQ} {W : ModC} (f : exc.obj V ⟶ W) {r : ℕ}
    (A : Basis (Fin r) ℚ V) (B : Basis (Fin r) ℂ W) (h : ∀ i, f (u _ (A i)) = B i) :
    IsIso f := by
  let g := ModuleCat.ofHom (B.constr ℂ (fun i => u _ (A i)))
  have hg (i) : g (B i) = u _ (A i) := B.constr_basis ℂ _ i
  refine ⟨⟨g,?_,?_⟩⟩
  · apply (scalarAdj.homEquiv V _).injective
    refine ModuleCat.hom_ext (A.ext fun i => ?_)
    change g (f (u _ (A i))) = u _ (A i)
    rw [h,hg]
  refine ModuleCat.hom_ext (B.ext fun i => ?_)
  change f (g (B i)) = B i
  rw [hg,h]

variable (P : TopPair.{0}) (k : ℕ) [Module.Finite ℤ (HZ P k)]

theorem coef_iso : IsIso (coefHomology P k) := by
  obtain ⟨r,A,B,h⟩ := Scalar.basis P k
  refine iso_of_basis _ (A.map (Scalar.identify ℚ P k).symm) (B.map (Scalar.identify ℂ P k).symm) ?_
  intro i
  apply (Scalar.identify ℂ P k).injective
  rw [coef_eval]
  change Scalar.embedding P k (Scalar.identify ℚ P k ((Scalar.identify ℚ P k).symm (A i))) =
    Scalar.identify ℂ P k ((Scalar.identify ℂ P k).symm (B i))
  rw [LinearEquiv.apply_symm_apply]
  exact (h i).1.trans ((Scalar.identify ℂ P k).apply_symm_apply _).symm

theorem coef_quasiAt : QuasiIsoAt (coef P) k := by
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
  let _ := coef_iso P k
  let e : (extendN.obj (cochains ℚ P)).homology k ≅ exc.obj (cohom ℚ P k) :=
    ((cochains ℚ P).sc k).mapHomologyIso exc
  exact IsIso.of_isIso_fac_left (show e.inv ≫ homologyMap (coef P) k = coefHomology P k from rfl)

theorem coef_quasi [∀ k, Module.Finite ℤ (HZ P k)] : QuasiIso (coef P) :=
  ⟨fun n => coef_quasiAt P n⟩

end SharpPeriods.RelativeBetti.Rational
