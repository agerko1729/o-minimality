module

public import PeriodAlgebraicBundle.Chart
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

@[expose] public section

/-! # Vector fields under étale base change -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Fields

open KaehlerDifferential
open scoped TensorProduct

variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    {n : ℕ} {t : Fin n → K} {d : Fin n → Derivation ℂ K K} (c : Variation.Coordinates t d)

def applyField (x : K) : Derivation ℂ K K →ₗ[K] K where
  toFun δ := δ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include c in
theorem expand (δ : Derivation ℂ K K) : δ = ∑ i, δ (t i) • d i := by
  refine c.separates fun j => ?_
  change δ (t j) = applyField (t j) _
  rw [map_sum]
  simp only [map_smul,show ∀ i, applyField (t j) (d i) = _ from fun i => c.dual i j]
  simp

variable [Algebra K L] [IsScalarTower ℂ K L] [Algebra.FormallyEtale K L]

include c in
theorem transported :
    Variation.Coordinates (algebraMap K L ∘ t) (Variation.Localization.prolong K L ∘ d) := by
  constructor
  · intro i j
    have e := Variation.Localization.related K L (d i) (t j)
    rw [c.dual] at e
    split <;> simpa [*] using e
  let b := (c.basis.baseChange L).map (tensorKaehlerEquivOfFormallyEtale ℂ K L)
  have h (i) : b i = D ℂ L (algebraMap K L (t i)) := by
    simp only [b,Module.Basis.map_apply,Module.Basis.baseChange_apply,c.basis_apply]
    rw [← tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,LinearEquiv.apply_symm_apply]
  simpa only [comp_apply,← h] using b.span_eq

end SharpPeriods.AlgebraicBundle.Fields


end

/-! ## Restriction of vector fields to an affine open -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Op

open CategoryTheory AlgebraicGeometry

variable {X : Schemes.Space} (U V : Op X) (h : V ≤ U)

theorem etale : RingHom.Etale (res U V h).toRingHom := by
  have hu : IsAffineOpen U.val := U.property
  have hv : IsAffineOpen V.val := V.property
  have eqn : Spec.map (rho U V h) ≫ hu.fromSpec = hv.fromSpec := hu.map_fromSpec hv _
  let _ : IsOpenImmersion (Spec.map (rho U V h) ≫ hu.fromSpec) := eqn.symm ▸ inferInstanceAs (IsOpenImmersion hv.fromSpec)
  let _ := IsOpenImmersion.of_comp (Spec.map (rho U V h)) hu.fromSpec
  have e : AlgebraicGeometry.Etale (Spec.map (rho U V h)) := inferInstance
  exact (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale) (φ := rho U V h)).mp e

def prolong (δ : Derivation ℂ (ring U) (ring U)) : Derivation ℂ (ring V) (ring V) := by
  letI := (res U V h).toRingHom.toAlgebra
  letI : IsScalarTower ℂ (ring U) (ring V) := IsScalarTower.of_algebraMap_eq fun z => ((res U V h).commutes z).symm
  letI : Algebra.Etale (ring U) (ring V) := RingHom.etale_algebraMap.mp (etale U V h)
  exact Variation.Localization.prolong _ _ δ

theorem related (δ : Derivation ℂ (ring U) (ring U)) :
    FormalConnection.Related (res U V h) δ (prolong U V h δ) := by
  let _ := (res U V h).toRingHom.toAlgebra
  let _ : IsScalarTower ℂ (ring U) (ring V) := IsScalarTower.of_algebraMap_eq fun z => ((res U V h).commutes z).symm
  let _ : Algebra.Etale (ring U) (ring V) := RingHom.etale_algebraMap.mp (etale U V h)
  exact Variation.Localization.related _ _ δ

theorem coordinates {n : ℕ} {t : Fin n → ring U} {d : Fin n → Derivation ℂ (ring U) (ring U)}
    (hc : Variation.Coordinates t d) : Variation.Coordinates (res U V h ∘ t) (prolong U V h ∘ d) := by
  let _ := (res U V h).toRingHom.toAlgebra
  let _ : IsScalarTower ℂ (ring U) (ring V) := IsScalarTower.of_algebraMap_eq fun z => ((res U V h).commutes z).symm
  let _ : Algebra.Etale (ring U) (ring V) := RingHom.etale_algebraMap.mp (etale U V h)
  exact Fields.transported (L := ring V) hc

end SharpPeriods.AlgebraicBundle.Op


end

/-! ## Determining an étale derivation by its values on the base -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Fields

variable {K L E : Type} [CommRing K] [CommRing L] [Algebra ℂ L] [Algebra K L]
    [Algebra.FormallyEtale K L] [AddCommGroup E] [Module ℂ E] [Module L E]
    {g h : Derivation ℂ L E}

theorem determined (he : ∀ a, g (algebraMap K L a) = h (algebraMap K L a)) : g = h := by
  let D := g - h
  have hz (a) : D (algebraMap K L a) = 0 := sub_eq_zero.mpr (he a)
  let _ : Module K E := Module.compHom E (algebraMap K L)
  let _ : IsScalarTower K L E := ⟨fun a b x => by
    change (a • b) • x = algebraMap K L a • b • x
    rw [Algebra.smul_def,mul_smul]⟩
  let f : Derivation K L E := {
    toFun := D
    map_add' := map_add D
    map_smul' := fun a b => by
      change D (a • b) = algebraMap K L a • D b
      rw [Algebra.smul_def,D.leibniz,hz,smul_zero,add_zero]
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz }
  apply Derivation.ext
  intro x
  apply sub_eq_zero.mp
  change f x = 0
  rw [← Derivation.liftKaehlerDifferential_comp_D,Subsingleton.elim (KaehlerDifferential.D K L x) 0,map_zero]

end SharpPeriods.AlgebraicBundle.Fields


end

/-! ## Derivatives of analytic probes -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Probe

open SharpLN.LN
open scoped Schemes

variable {X : Schemes.Space} (U : Op X) {n : ℕ} {p : Space n → Schemes.Point X}
    {x : Space n} (hp : Probe p x) (v : Space n) (hx : p x ∈ Op.locus U)

def rate (p : Space n → Schemes.Point X) (x v : Space n) (a : Op.ring U) := fderiv ℂ (Op.value U a ∘ p) x v

include hp hx in
theorem product (a b : Op.ring U) : rate U p x v (a*b) =
    Op.char U hx a * rate U p x v b + Op.char U hx b * rate U p x v a := by
  have he : Op.value U (a*b) ∘ p =ᶠ[𝓝 x] (Op.value U a ∘ p) * (Op.value U b ∘ p) := by
    filter_upwards [hp.continuous ((Op.open_locus U).mem_nhds hx)] with y hy
    simp only [comp_apply,Pi.mul_apply,Op.value_eq _ _ hy,map_mul]
  unfold rate
  rw [he.fderiv_eq,fderiv_mul (hp.analytic U hx a).differentiableAt (hp.analytic U hx b).differentiableAt]
  change Op.value U a (p x) * _ + Op.value U b (p x) * _ = _
  rw [Op.value_eq U _ hx,Op.value_eq U _ hx]
  rfl

include hp hx in
theorem sum (a b : Op.ring U) : rate U p x v (a+b) = rate U p x v a + rate U p x v b := by
  have he : Op.value U (a+b) ∘ p =ᶠ[𝓝 x] (Op.value U a ∘ p) + (Op.value U b ∘ p) := by
    filter_upwards [hp.continuous ((Op.open_locus U).mem_nhds hx)] with y hy
    simp only [comp_apply,Pi.add_apply,Op.value_eq _ _ hy,map_add]
  unfold rate
  rw [he.fderiv_eq,fderiv_add (hp.analytic U hx a).differentiableAt (hp.analytic U hx b).differentiableAt]
  rfl

include hp hx in
theorem base (a : ℂ) : rate U p x v (algebraMap ℂ _ a) = 0 := by
  have he : Op.value U (algebraMap ℂ _ a) ∘ p =ᶠ[𝓝 x] (fun _ => a) := by
    filter_upwards [hp.continuous ((Op.open_locus U).mem_nhds hx)] with y hy
    rw [comp_apply,Op.value_eq _ _ hy,AlgHom.commutes]; rfl
  unfold rate
  rw [he.fderiv_eq,fderiv_const_apply]
  rfl

include hp in
theorem restrict (V : Op X) (h : V ≤ U) (hv : p x ∈ Op.locus V) (a : Op.ring U) :
    rate V p x v (Op.res U V h a) = rate U p x v a := by
  have he : Op.value V (Op.res U V h a) ∘ p =ᶠ[𝓝 x] Op.value U a ∘ p :=
    (hp.continuous.eventually ((Op.open_locus V).eventually_mem hv)).mono fun _ hy => Op.value_res U V h a hy
  rw [rate,rate,he.fderiv_eq]

end SharpPeriods.AlgebraicBundle.Probe


end

/-! ## The tangent equation respects restriction to smaller affine opens -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle
open SharpLN.LN
open scoped Schemes

variable {X : Schemes.Space} {U : Op X} {n : ℕ} {p : Space n → Schemes.Point X}
    {x v : Space n} {δ : Derivation ℂ (Op.ring U) (Op.ring U)}

theorem Tangent.zero (h : p x ∈ Op.locus U) : Tangent U p x 0 0 := by
  intro a
  rw [map_zero,Op.value_eq _ _ h]
  exact (map_zero _).symm

theorem Tangent.prolong (he : Tangent U p x v δ) (hp : Probe p x) (V : Op X) (h : V ≤ U)
    (hx : p x ∈ Op.locus V) {θ : Derivation ℂ (Op.ring V) (Op.ring V)}
    (hr : FormalConnection.Related (Op.res U V h) δ θ) : Tangent V p x v θ := by
  let _ := (Op.res U V h).toRingHom.toAlgebra
  let _ : Algebra.Etale (Op.ring U) (Op.ring V) := RingHom.etale_algebraMap.mp (Op.etale U V h)
  let ψ := Op.char V hx
  let _ := ψ.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ (Op.ring V) ℂ := IsScalarTower.of_algebraMap_eq fun z => (ψ.commutes z).symm
  let f := Variation.Coordinates.slope ψ (Probe.rate V p x v) (hp.base V v hx) (hp.sum V v hx) (hp.product V v hx)
  let g := (Algebra.linearMap (Op.ring V) ℂ).compDer θ
  have eqn : f = g := Fields.determined (K := Op.ring U) (fun a => by
    change Probe.rate V p x v (Op.res U V h a) = Op.char V hx (θ (Op.res U V h a))
    rw [hp.restrict U v V h hx,hr,← Op.value_eq V,Op.value_res U V h _ hx]
    exact he a)
  intro a
  rw [Op.value_eq _ _ hx]
  exact congrArg (fun d : Derivation ℂ (Op.ring V) ℂ => d a) eqn

end SharpPeriods.AlgebraicBundle
