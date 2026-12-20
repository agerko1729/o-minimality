module

public import PeriodGeometricAffine
public import PeriodGeometricComparison
public import PeriodGeometricDiagram
public import PeriodGeometricDirect
public import PeriodGeometricEvaluation
public import PeriodGeometricExtension
public import PeriodGeometricGlobal
public import PeriodGeometricGlue
public import PeriodGeometricIntegrals
public import PeriodGeometricLanguage
public import PeriodGeometricPeriods
public import PeriodGeometricProducts
public import PeriodGeometricScalar
public import PeriodGeometricSingle
public import PeriodGeometricSphere
public import PeriodGeometricStrata
public import PeriodMixedLanguage
public import PeriodRelativeBettiRealization

@[expose] public section

/-! # Scalar period graphs and the sharp filtration -/

namespace SharpPeriods.GeometricResults

structure Generators : Prop where
  geometricAffine : GeometricAffine.Claims
  geometricComparison : GeometricComparison.Claims
  geometricEvaluation : GeometricEvaluation.Claims
  geometricExtension : GeometricExtension.Claims
  geometricGlobal : GeometricGlobal.Claims
  geometricGlue : GeometricGlue.Claims
  geometricIntegrals : GeometricIntegrals.Claims
  geometricLanguage : GeometricLanguage.Claims
  geometricProducts : GeometricProducts.Claims
  geometricScalar : GeometricScalar.Claims
  mixedLanguage : MixedLanguage.Claims
  relativeBettiRealization : PerversePeriods.Claims

theorem generators : Generators where
  geometricAffine := GeometricAffine.verified
  geometricComparison := GeometricComparison.verified
  geometricEvaluation := GeometricEvaluation.verified
  geometricExtension := GeometricExtension.verified
  geometricGlobal := GeometricGlobal.verified
  geometricGlue := GeometricGlue.verified
  geometricIntegrals := GeometricIntegrals.verified
  geometricLanguage := GeometricLanguage.verified
  geometricProducts := GeometricProducts.verified
  geometricScalar := GeometricScalar.verified
  mixedLanguage := MixedLanguage.verified
  relativeBettiRealization := PerversePeriods.verified

end SharpPeriods.GeometricResults
