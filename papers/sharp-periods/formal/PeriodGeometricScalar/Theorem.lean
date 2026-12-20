module

public import PeriodGeometricScalar.Definable
public import PeriodGeometricComparison

@[expose] public section

/-!
# Sharpness for the expansion by scalar periods alone
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricScalar

open GeometricPeriods AlgebraicBundle Volumes Stokes.Description
open SharpLN.LN SharpLN.Filtration Converse
open scoped Schemes

/-- The ordered real field with parameters and the graphs of single
complex-valued geometric periods on semialgebraic domains. -/
def periods := language GeometricComparison.regular

theorem minimal (L : Assignment) (R : Selection) :
    Included (language R) L ↔ Reads R L := by
  constructor
  · intro h S hs P D hD j W hw a b f hb hf
    exact h _ _ (reads R D hD W hw a b f hb hf)
  exact fun h => (inclusion R).trans (general h)

theorem choice {R : Selection} (h : GeometricComparison.Choice R) : language R = periods := by
  have e {n : ℕ} (X : Set (RealSpace n)) : Graph R n X ↔ Graph GeometricComparison.regular n X := by
    constructor
    · rintro ⟨D,hD,W,a,f,hb⟩
      exact .scalar D (h.regular hD) W a f hb
    intro hg
    cases hg with
    | scalar D hD W a f hb =>
      obtain ⟨E,hE⟩ := h.complete hD
      obtain ⟨m,hm,_⟩ := GeometricComparison.verified.comparison E D (h.regular hE) hD
      refine .scalar E hE W (m.hom.app _ a) f fun x => ?_
      obtain ⟨b,hh⟩ := hb x
      refine ⟨b,fun y γ c hc => funext fun i => ?_⟩
      exact (hm.1.1 _ a _ y.prop.1 c).trans (congrFun (hh y γ c hc) i)
  funext n X F d
  exact propext (and_congr_right fun _ => and_congr_right fun _ => e X)

theorem scope : Common.Scope periods :=
  (GeometricComparison.scope GeometricDirect.gaussManin).of_equivalent (converse _) (inclusion _)

structure Claims : Prop where
  flat : ∀ (L : Assignment) (R : Selection), Included (language R) L ↔ Reads R L
  equivalent : ∀ (R : Selection) n (X : Set (RealSpace n)), Def (language R) X ↔ Def (strata R) X
  choice : ∀ {R : Selection}, GeometricComparison.Choice R → language R = periods
  sharp : LocalPeriods.LocalClass.Conclusion periods

theorem verified : Claims := ⟨minimal,same,choice,LocalPeriods.LocalClass.conclusion scope⟩

end SharpPeriods.GeometricScalar
