module

public import PeriodGeometricPeriods.Image
public import PeriodAnalyticDR.Resolution

@[expose] public section

/-!
# From a fiberwise comparison to the shifted relative derived image
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricPeriods

open scoped Schemes
open AlgebraicBundle HodgeComparison HodgeSheaf

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

theorem Pair.system : (P.space.rule P.degree).System :=
  RelativeBetti.Local.system P.space P.degree P.stable (RelativeBetti.contracts_scheme S).joins

abbrev Pair.equivalence := RelativeBetti.Local.localSystem P.p P.i P.degree P.stable

variable {M : S.left.Modules} [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    (F : Connection M) (C : Comparison P.germs F) (d : ℤ)

def Image.ofComparison : Image P :=
  ⟨M,F,d,AnalyticDR.realize F d (P.equivalence ≪≫ Rule.ofFiber C.toDR C.flat)⟩

theorem Image.identify_ofComparison :
    (Image.ofComparison P F C d).identify = C := by
  let e := P.equivalence
  let t : (P.space.rule P.degree).sheaf ≅ (HodgeSheaf.solutions F).sheaf :=
    Rule.ofFiber C.toDR C.flat
  have h : (Image.ofComparison P F C d).identify.toDR = C.toDR := by
    change P.system.onFiber (solutions_system F)
      (e.symm ≪≫ AnalyticDR.sheafIso F (AnalyticDR.realize F d (e ≪≫ t))) = _
    rw [AnalyticDR.sheafIso_realize]
    have w : e.symm ≪≫ (e ≪≫ t) = t := Iso.ext (e.inv_hom_id_assoc _)
    rw [w]
    exact funext fun x => Rule.onFiber_ofFiber (A := P.space.rule P.degree)
      (B := HodgeSheaf.solutions F) C.toDR C.flat P.system (solutions_system F) x
  change (show Comparison P.germs F from (Image.ofComparison P F C d).identify) = C
  generalize (Image.ofComparison P F C d).identify = H at h ⊢
  cases H
  cases C
  cases h
  rfl

theorem Image.period_ofComparison {O : S.left.Opens} (a : Γ(M,O)) (x : Schemes.Point S) (b : P.cycles x) :
    (Image.ofComparison P F C d).period a x b = C.sectionClass a x b := by
  exact congrArg (fun t : Comparison P.germs F => t.sectionClass a x b)
    (Image.identify_ofComparison P F C d)

end SharpPeriods.GeometricPeriods
