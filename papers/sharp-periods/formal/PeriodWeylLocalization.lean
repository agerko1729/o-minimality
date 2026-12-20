module

public import PeriodWeylLocalization.Localized

@[expose] public section

/-!
# Arithmeticity of the principal localization of a Weyl module
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.WeylLocalization

open SpecializationCenter AlgebraicBundleGrowth AlgebraicBundleShear WeylExtension


/-- The sheared graph followed by two coordinate operations gives
the ordinary localization, with its differential structure. -/
structure Claims : Prop where
  localization : ∀ (K M : Type) [Field K] [AddCommGroup M] [Module K M] (n : ℕ)
    (P : Weyl K n M) (f : Poly K n),
    letI := overPoly P
    letI := overPoly (localized P f)
    IsLocalizedModule (Submonoid.powers f) (arrow P f) ∧
      AlgebraicBundlePush.Linear P (localized P f) (canonical P f)
  derivative : ∀ (K M : Type) [Field K] [AddCommGroup M] [Module K M] (n : ℕ)
    (P : Weyl K n M) (f : Poly K n) (i : Fin n) (v : M) (j : ℕ),
    (localized P f).d i (stage P f j v) = stage P f j (P.d i v) -
      (j+1 : K) • stage P f (j+1) (pos P (MvPolynomial.pderiv i f) v)
  criterion : ∀ (K M : Type) [Field K] [AddCommGroup M] [Module K M] (n : ℕ)
    (P : Weyl K n M) (f : Poly K n), Criterion P → Criterion (localized P f)

theorem verified : Claims where
  localization _ _ _ _ _ _ P f := ⟨isLocalized P f,equivariant P f⟩
  derivative _ _ _ _ _ _ P f i v j := stage_d P f j i v
  criterion _ _ _ _ _ _ := criterion

end SharpPeriods.WeylLocalization
