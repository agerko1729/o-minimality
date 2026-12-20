module

public import PeriodGeometricProducts.Reduction

@[expose] public section

/-!
# Independence from admitting singular pairs and changing the regular realization
-/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.GeometricProducts

open GeometricPeriods SharpLN.LN SharpLN.Filtration Converse

/-- Only the smooth absolute families in the smaller language need
be realized. Additional regular realizations are unrestricted. -/
structure Sufficient (R : Selection) : Prop where
  regular : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {D : Image P},
    R D → GeometricComparison.regular D
  realizes : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {D : Image P},
    selection D → ∃ E : Image P, R E

theorem sufficient : Sufficient selection :=
  ⟨fun h => GeometricLanguage.constructed.regular h.1,fun h => ⟨_,h⟩⟩

variable {R : Selection} (h : Sufficient R)

include h

theorem Sufficient.upper : Included (GeometricScalar.language R) GeometricScalar.periods := by
  have e : Included GeometricScalar.periods GeometricScalar.periods := fun _ _ a => a
  refine of_atoms fun _ _ _ _ z => ?_
  cases z.2.2 with
  | scalar D hD W a f hb => exact e.atom ⟨rfl,rfl,.scalar D (h.regular hD) W a f hb⟩

theorem Sufficient.lower : Included periods (GeometricScalar.language R) := by
  have e : Included (GeometricScalar.language R) (GeometricScalar.language R) := fun _ _ a => a
  refine of_atoms fun _ _ _ _ z => ?_
  cases z.2.2 with
  | scalar D hD W a f hb =>
    obtain ⟨E,hE⟩ := h.realizes hD
    obtain ⟨m,hm,_⟩ := GeometricComparison.verified.comparison E D (h.regular hE) (sufficient.regular hD)
    refine e.atom ⟨rfl,rfl,.scalar E hE W (m.hom.app _ a) f fun x => ?_⟩
    obtain ⟨b,hh⟩ := hb x
    exact ⟨b,fun y γ c hc => funext fun j =>
      (hm.1.1 _ a _ y.prop.1 c).trans (congrFun (hh y γ c hc) j)⟩

theorem Sufficient.full : Included GeometricScalar.periods (GeometricScalar.language R) := by
  apply Included.trans _ h.lower
  rw [← GeometricGlobal.eq_scalar 0]
  exact (GeometricIntegrals.verified.least 0 periods).mpr spheres.primitive.integrals

theorem Sufficient.equivalent : GeometricLanguage.Equivalent (GeometricScalar.language R) := by
  have u := GeometricLanguage.verified.global 0
  rw [GeometricGlobal.eq_scalar] at u
  exact fun n X => (Iff.intro (h.upper n X) (h.full n X)).trans (u n X)

theorem Sufficient.sharp : LocalPeriods.LocalClass.Conclusion (GeometricScalar.language R) :=
  LocalPeriods.LocalClass.conclusion (GeometricScalar.scope.of_equivalent h.full h.upper)

end SharpPeriods.GeometricProducts
