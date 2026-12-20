module

public import PeriodAdmissibleBetti
public import PeriodAdmissibleGraded
public import PeriodAdmissibleLog
public import PeriodAdmissibleOperator
public import PeriodAdmissibleScalars
public import PeriodAdmissibleTate
public import PeriodAdmissibleWeights
public import PeriodKashiwaraBetti
public import PeriodKashiwaraDisc
public import PeriodKashiwaraGlue
public import PeriodKashiwaraLimit
public import PeriodKashiwaraNumbers
public import PeriodKashiwaraPrimitive
public import PeriodKashiwaraRank
public import PeriodKashiwaraTate
public import PeriodKashiwaraWeights
public import PeriodMonodromyDegree
public import PeriodMonodromyHom
public import PeriodPrimitiveBetti
public import PeriodPrimitiveDisc
public import PeriodPrimitiveHermitian
public import PeriodPrimitiveQuotient
public import PeriodPrimitiveStructure
public import PeriodSchmidCoordinates
public import PeriodSchmidDisc
public import PeriodSchmidFrames
public import PeriodSchmidGeometric
public import PeriodSchmidMatrix
public import PeriodSchmidNorm
public import PeriodSchmidOrbit
public import PeriodSchmidPrimitive
public import PeriodSchmidPure
public import PeriodSchmidScale
public import PeriodSchmidSplit

@[expose] public section

/-!
# Limits
-/

namespace SharpPeriods.SaitoResults

structure Limits : Prop where
  admissibleBetti : AdmissibleBetti.Claims
  admissibleGraded : AdmissibleGraded.Claims
  admissibleLog : AdmissibleLog.Claims
  admissibleOperator : AdmissibleOperator.Claims
  admissibleScalars : AdmissibleScalars.Claims
  admissibleTate : AdmissibleTate.Claims
  admissibleWeights : AdmissibleWeights.Claims
  kashiwaraBetti : KashiwaraBetti.Claims
  kashiwaraDisc : KashiwaraDisc.Claims
  kashiwaraGlue : KashiwaraGlue.Claims
  kashiwaraLimit : KashiwaraLimit.Claims
  kashiwaraNumbers : KashiwaraNumbers.Claims
  kashiwaraPrimitive : KashiwaraPrimitive.Claims
  kashiwaraRank : KashiwaraRank.Claims
  kashiwaraTate : KashiwaraTate.Claims
  kashiwaraWeights : KashiwaraWeights.Claims
  monodromyDegree : MonodromyDegree.Claims
  monodromyHom : MonodromyHom.Claims
  primitiveBetti : PrimitiveBetti.Claims
  primitiveDisc : PrimitiveDisc.Claims
  primitiveHermitian : PrimitiveHermitian.Claims
  primitiveQuotient : PrimitiveQuotient.Claims
  primitiveStructure : PrimitiveStructure.Claims
  schmidCoordinates : SchmidCoordinates.Claims
  schmidDisc : SchmidDisc.Claims
  schmidFrames : SchmidFrames.Claims
  schmidGeometric : SchmidGeometric.Claims
  schmidMatrix : SchmidMatrix.Claims
  schmidNorm : SchmidNorm.Claims
  schmidOrbit : SchmidOrbit.Claims
  schmidPrimitive : SchmidPrimitive.Claims
  schmidPure : SchmidPure.Claims
  schmidScale : SchmidScale.Claims
  schmidSplit : SchmidSplit.Claims

theorem limits : Limits where
  admissibleBetti := AdmissibleBetti.verified
  admissibleGraded := AdmissibleGraded.verified
  admissibleLog := AdmissibleLog.verified
  admissibleOperator := AdmissibleOperator.verified
  admissibleScalars := AdmissibleScalars.verified
  admissibleTate := AdmissibleTate.verified
  admissibleWeights := AdmissibleWeights.verified
  kashiwaraBetti := KashiwaraBetti.verified
  kashiwaraDisc := KashiwaraDisc.verified
  kashiwaraGlue := KashiwaraGlue.verified
  kashiwaraLimit := KashiwaraLimit.verified
  kashiwaraNumbers := KashiwaraNumbers.verified
  kashiwaraPrimitive := KashiwaraPrimitive.verified
  kashiwaraRank := KashiwaraRank.verified
  kashiwaraTate := KashiwaraTate.verified
  kashiwaraWeights := KashiwaraWeights.verified
  monodromyDegree := MonodromyDegree.verified
  monodromyHom := MonodromyHom.verified
  primitiveBetti := PrimitiveBetti.verified
  primitiveDisc := PrimitiveDisc.verified
  primitiveHermitian := PrimitiveHermitian.verified
  primitiveQuotient := PrimitiveQuotient.verified
  primitiveStructure := PrimitiveStructure.verified
  schmidCoordinates := SchmidCoordinates.verified
  schmidDisc := SchmidDisc.verified
  schmidFrames := SchmidFrames.verified
  schmidGeometric := SchmidGeometric.verified
  schmidMatrix := SchmidMatrix.verified
  schmidNorm := SchmidNorm.verified
  schmidOrbit := SchmidOrbit.verified
  schmidPrimitive := SchmidPrimitive.verified
  schmidPure := SchmidPure.verified
  schmidScale := SchmidScale.verified
  schmidSplit := SchmidSplit.verified

end SharpPeriods.SaitoResults
