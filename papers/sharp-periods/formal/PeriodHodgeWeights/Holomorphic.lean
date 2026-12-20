module

public import PeriodHodgeWeights.Nearby
public import PeriodRationalMorphism.Inverse
public import PeriodAlgebraicBundleExtension

@[expose] public section

/-!
# Holomorphic products of periods in étale coordinates
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeWeights

open AlgebraicBundle GeometricPeriods MixedComparison Hodge
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S}
  (D : Image P) {x y : Schemes.Point S} {r : ℕ}
open scoped AffineRings
variable {W : Flag P} (hw : RationalFlat W) (C : Chart D.M) (f g : Fin r → Fin C.r)

abbrev field (W : Flag P) := product D W C f g ∘ Op.point C.U

include hw in
theorem holomorphic : RationalSections.Holomorphic C.t (field D C f g W) := by
  intro a
  obtain ⟨u⟩ := RationalMorphism.inverse C a
  let p := Op.point C.U a
  let t := RationalEtale.coords C.t a
  let q := RationalMorphism.track C u
  have ht : Tendsto q (𝓝 t) (𝓝 p) := (Op.embedding C.U).continuous.continuousAt.tendsto.comp u.tendsto
  refine ⟨u,?_⟩
  by_cases ha : Available D W r p
  · obtain ⟨b,hb⟩ := ha
    obtain ⟨O,hO,w,hz,_,he⟩ := nearby D hw hb
    have hd (s : Fin r → Fin C.r) :
        AnalyticAt ℂ (fun z => (minor D C s (fun i => w i (q z))).det) t :=
      RationalSections.analytic_det (fun i j => (RationalMorphism.equation C u (hz i)
        (mem_of_mem_nhds hO) (s j)).1)
    apply ((hd f).mul (hd g)).congr
    filter_upwards [ht.eventually he] with z hh
    exact (product_eq D W C f g hh).symm
  apply (analyticAt_const (v := (0 : ℂ))).congr
  filter_upwards [ht.eventually (missing D hw ha)] with z hz
  exact (product_zero D W C f g hz).symm

open AlgebraicBundleExtension in
theorem approach {v : RationalEtale.Pt C.ring → ℂ} (h : RationalSections.Holomorphic C.t v) :
    Approach C.t v := by
  intro a i
  obtain ⟨u,hu⟩ := h a
  obtain ⟨p,hp⟩ := exists_seq_tendsto (𝓝[≠] (0 : ℂ))
  refine ⟨u,p,hp,?_⟩
  have hd := (axis (RationalEtale.coords C.t a) i).continuousAt.tendsto.comp
    (hp.mono_right nhdsWithin_le_nhds)
  rw [origin] at hd
  have he := hu.continuousAt.tendsto.comp hd
  simpa only [comp_def,u.center] using he

end SharpPeriods.HodgeWeights
