module

public import PeriodRelativeBettiRealization

@[expose] public section

/-!
# Scalar geometric periods with the perverse shift equal to the stratum dimension
-/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.GeometricLanguage

open GeometricPeriods SharpLN.LN SharpLN.Filtration Converse
variable {S : Schemes.Space} [Smooth S.hom]

def Stratum (S : Schemes.Space) (d : ℕ) := CompactSpace S.left ∧ SmoothOfRelativeDimension d S.hom

/-- The only realization used to generate periods is the one constructed
from the pair. The perverse cohomology degree is k + dim S. -/
def canonical : Selection := fun {S _ P} D =>
  ∃ d : ℕ, Stratum S d ∧ (PerversePeriods.canonical P d).image = D

abbrev periods := GeometricScalar.language canonical

/-- Independence of the choice of realization uses only regularity on
the indicated strata and availability of at least one realization per pair.
Neither property has to be supplied for the canonical language. -/
structure Choice (R : Selection) : Prop where
  strata : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {D : Image P}, R D → ∃ d, Stratum S d
  regular : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {D : Image P}, R D → AlgebraicBundle.RegularSingular D.F
  exists_image : ∀ {S : Schemes.Space} [Smooth S.hom] {d : ℕ}, Stratum S d → ∀ P : Pair S, ∃ D : Image P, R D

theorem constructed : Choice canonical where
  strata := by rintro _ _ _ _ ⟨d,h,_⟩; exact ⟨d,h⟩
  regular := by rintro _ _ P _ ⟨d,_,rfl⟩; exact (PerversePeriods.canonical P d).regular
  exists_image := fun h P => ⟨_,_,h,rfl⟩

theorem realized : Choice PerversePeriods.all where
  strata := by rintro _ _ _ _ ⟨h,d,k,_⟩; exact ⟨d,h,k⟩
  regular := PerversePeriods.all_choice.regular
  exists_image := by
    intro S _ d h P
    exact ⟨_,h.1,d,h.2,PerversePeriods.canonical P d,rfl⟩

variable {R T : Selection}

theorem replace (h : Choice R) (g : Choice T) {n : ℕ} {X : Set (RealSpace n)}
    (e : GeometricScalar.Graph R n X) : GeometricScalar.Graph T n X := by
  cases e with
  | scalar D hD W a f hb =>
    obtain ⟨d,hs⟩ := h.strata hD
    obtain ⟨E,hE⟩ := g.exists_image hs _
    obtain ⟨m,hm,_⟩ := GeometricComparison.verified.comparison E D (g.regular hE) (h.regular hD)
    refine .scalar E hE W (m.hom.app _ a) f fun x => ?_
    obtain ⟨b,hh⟩ := hb x
    refine ⟨b,fun y γ c hc => funext fun i => ?_⟩
    exact (hm.1.1 _ a _ y.prop.1 c).trans (congrFun (hh y γ c hc) i)

/-- Equality of the individual scalar graph predicates. -/
theorem same (h : Choice R) : GeometricScalar.language R = periods := by
  funext n X F d
  exact propext (and_congr_right fun _ => and_congr_right fun _ => ⟨replace h constructed,replace constructed h⟩)

theorem perverse : periods = PerversePeriods.periods := (same realized).symm

end SharpPeriods.GeometricLanguage
