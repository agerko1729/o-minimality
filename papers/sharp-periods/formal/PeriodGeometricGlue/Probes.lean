module

public import PeriodGeometricGlue.Trivializations

@[expose] public section

/-!
# Lifting an analytic probe to a common free model
-/

namespace SharpPeriods.GeometricGlue

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods ApparentPeriods

set_option autoImplicit false

noncomputable section

/-!
## Testing a vector field by an analytic probe
-/

section gProbe

open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
open SharpLN.LN RationalEtale
variable {S : Schemes.Space} {n : ℕ} {p : Space n → Schemes.Point S} {x v : Space n}
abbrev Derv (U : Op S) := Derivation ℂ (Op.ring U) (Op.ring U)

theorem bigger {U V : Op S} (h : V ≤ U) (hp : Probe p x) (hx : p x ∈ Op.locus V) {δ : Derv U}
    (he : Tangent V p x v (Op.prolong U V h δ)) : Tangent U p x v δ := by
  intro a
  change Probe.rate U p x v a = _
  rw [← hp.restrict U v V h hx,Probe.rate,he,Op.related,Op.value_res U V h _ hx]

variable [Smooth S.hom]

theorem Region.direction (V : Region S) (y : Schemes.Point S) (hy : y ∈ Op.locus V.U) (δ : Derv V.U) :
    ∃ (p : Space V.n → Schemes.Point S) (x v : Space V.n), p x = y ∧ Probe p x ∧ Tangent V.U p x v δ := by
  let c := Op.char V.U hy
  obtain ⟨u⟩ := ApparentArcs.local_inverse V.hc c
  let x := coords V.t c
  let p := Op.point V.U ∘ u.g
  have e : p x = y := by rw [show p x = Op.point V.U (u.g x) from rfl,u.center,Op.point_char]
  have f (a : Op.ring V.U) : Op.value V.U a ∘ p = fun z => u.g z a :=
    funext fun z => RationalMorphism.value _ _ _
  have hp : Probe p x := by
    refine check_probe V.U _ _ (Op.mem ..) ?_ (fun a => by rw [f]; exact u.analytic a)
    rw [ContinuousAt,e,← Op.point_char V.U hy]
    exact (Op.embedding V.U).continuous.continuousAt.tendsto.comp u.tendsto
  let v := ∑ i, c (δ (V.t i)) • Pi.single i (1 : ℂ)
  refine ⟨p,x,v,e,hp,fun a => ?_⟩
  have hr (i) : fderiv ℂ (Op.value V.U a ∘ p) x (Pi.single i 1) = c (V.d i a) := by
    rw [f]
    exact u.regular V.hc i a
  have ha := congrArg (Fields.applyField a) (Fields.expand V.hc δ)
  simp only [map_sum,map_smul,smul_eq_mul] at ha
  change δ a = ∑ i, δ (V.t i) * V.d i a at ha
  simp only [v,map_sum,map_smul,hr,e,Op.value_eq _ _ hy,ha,map_mul,smul_eq_mul]
  rfl

theorem direction (U : Op S) (y : Schemes.Point S) (hy : y ∈ Op.locus U) (δ : Derv U) :
    ∃ (n : ℕ) (p : Space n → Schemes.Point S) (x v : Space n), p x = y ∧ Probe p x ∧ Tangent U p x v δ := by
  obtain ⟨V,hv,hu⟩ := Region.near (show Schemes.origin y ∈ U.val from hy)
  obtain ⟨p,x,v,rfl,hp,ht⟩ := V.direction y hv (Op.prolong U V.U hu δ)
  exact ⟨_,p,x,v,rfl,hp,bigger hu hp hv ht⟩

end gProbe

/-!
## Lifting an analytic probe to a common free model
-/

section gLift

open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
open SharpLN.LN RationalEtale
variable {S : Schemes.Space} {n : ℕ} {p : Space n → Schemes.Point S} {x v : Space n}
open FreeConnection
local instance (A : Type) [CommRing A] [Algebra ℂ A] : Algebra ℂ (Op.ring (full A)) := (Op.chart (full A)).algebra

theorem prolongFull (A : Type) [CommRing A] [Algebra ℂ A] (δ : Derivation ℂ A A) :
    ∃ ε : Derv (full A), FormalConnection.Related (fromRing (full A)) δ ε := by
  let L := Op.ring (full A)
  let f := fromRing (full A)
  let _ : Algebra A L := f.toRingHom.toAlgebra
  have : IsScalarTower ℂ A L := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  have : Algebra.Etale A L := RingHom.etale_algebraMap.mp (ApparentArcs.etale (full A))
  exact ⟨ApparentLattice.prolong A L δ,ApparentLattice.prolong_eq A L δ⟩

namespace Region
variable (V : Region S)

theorem lift_probe (hp : Probe p x) (hx : p x ∈ Op.locus V.U)
    (δ : Derv V.U) (ht : Tangent V.U p x v δ) :
    ∃ (q : Space n → Schemes.Point V.base) (ε : Derv (full V.ring)), V.place ∘ q =ᶠ[𝓝 x] p ∧
      Probe q x ∧ FormalConnection.Related (fromRing (full V.ring)) δ ε ∧ Tangent (full V.ring) q x v ε := by
  let q : Space n → Schemes.Point V.base :=
    fun z => if h : p z ∈ Op.locus V.U then (V.onto h).choose else (V.onto hx).choose
  have he : V.place ∘ q =ᶠ[𝓝 x] p := by
    filter_upwards [hp.continuous.eventually ((Op.open_locus V.U).eventually_mem hx)] with z hz
    change V.place (q z) = _
    dsimp only [q]
    erw [dite_eq_left hz]
    exact (V.onto hz).choose_spec
  have hv (a : V.ring) : Op.value (full V.ring) (fromRing (full V.ring) a) ∘ q =ᶠ[𝓝 x] Op.value V.U a ∘ p := by
    filter_upwards [he] with z hz
    change V.place (q z) = p z at hz
    rw [Function.comp_apply,Function.comp_apply,evaluate _ (at_full _),← hz,V.value]
  have hc : ContinuousAt q x := by
    have := (Op.chart V.U).opened
    exact (Schemes.along_embedding V.inclusion).isInducing.tendsto_nhds_iff.mpr (hp.continuous.congr_of_eventuallyEq he)
  have hq : Probe q x := by
    refine check_probe (full V.ring) q x (at_full _) hc fun a => ?_
    obtain ⟨b,rfl⟩ := fromRing_bijective.2 a
    exact (hp.analytic V.U hx b).congr (hv b).symm
  obtain ⟨ε,hε⟩ := prolongFull V.ring δ
  refine ⟨q,ε,he,hq,hε,fun a => ?_⟩
  obtain ⟨b,rfl⟩ := fromRing_bijective.2 a
  rw [(hv b).fderiv_eq,ht,hε]
  exact (hv (δ b)).self_of_nhds.symm
end Region

end gLift

end
end SharpPeriods.GeometricGlue
