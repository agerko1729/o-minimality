module

public import PeriodTransverseBetti.Divisor

@[expose] public section

/-!
# Fiber comparisons for a smooth bundle on the central fiber
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Detection of transversality on the complex zero fiber
-/

section n0det

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical

open AlgebraicGeometry GeometricPeriods TransverseSpecialization FreeConnection
open scoped AlgebraicGeometry Schemes
attribute [local instance] HasDerivedCategory.standard
variable {Y : Schemes.Space} (V : Op Y) {S : Type} [CommRing S] [Algebra ℂ S]
  (p : Op.ring V →ₐ[ℂ] S) (g : Op.ring V) (T : Divisor p g)

section
variable {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (a : R)
def normalMap : Derivation ℂ R R × R →ₗ[R] R where
  toFun y := y.1 a - y.2*a
  map_add' _ _ := by dsimp;ring
  map_smul' _ _ := by dsimp;ring

theorem differential (h : ∀x : R →ₐ[ℂ] ℂ, x a=0 → ∃d : Derivation ℂ R R, x (d a)≠0) :
    Transverse a := by
  let f := normalMap a
  have he : f.range=⊤ := by
    by_contra hn
    obtain ⟨x,θ,hθ,hx,ht⟩ := simple f.range hn
    have kill {t : R} (hh : t∈f.range) : x t=0 := by
      obtain ⟨z,hz⟩ := hθ 1
      have hv : t • z ∈ f.range := by rw [smul_eq_mul,mul_comm];exact f.range.smul_mem z hh
      have hb := ht _ hv
      rw [hx,hz,mul_one] at hb
      exact hb
    have ha := kill (show a∈f.range from ⟨(0,-1),by simp [f,normalMap]⟩)
    obtain ⟨d,hd⟩ := h x ha
    exact hd (kill ⟨(d,0),by simp [f,normalMap]⟩)
  obtain ⟨⟨d,c⟩,h⟩ := LinearMap.range_eq_top.mp he 1
  exact ⟨d,c,sub_eq_iff_eq_add.mp h⟩
end

def SimpleZeros := ∀x ∈ central V g, ∃d : Derivation ℂ (Op.ring V) (Op.ring V), Op.value V (d g) x≠0

theorem simple_iff [Smooth Y.hom] : SimpleZeros V g ↔ Transverse g := by
  constructor
  · intro h
    apply differential
    intro x hx
    have h' := Op.mem V x
    have z : Op.value V g (Op.point V x) = 0 := by rw [Op.value_eq _ _ h',Op.char_point,hx]
    obtain ⟨d,hd⟩ := h _ ⟨h',z⟩
    exact ⟨d,by rwa [Op.value_eq _ _ h',Op.char_point] at hd⟩
  rintro ⟨d,c,hc⟩ x ⟨hx,hz⟩
  refine ⟨d,?_⟩
  rw [Op.value_eq _ _ hx,hc,map_add,map_one,map_mul,←Op.value_eq V g hx,hz,mul_zero,add_zero]
  exact one_ne_zero

abbrev zeroSet := TopCat.of (central V g)
abbrev center : zeroSet V g ⟶ HodgeSheaf.Points Y := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
variable [Smooth Y.hom] (M : Y.left.Modules)
  [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
include M in
theorem normal_zero (h : SimpleZeros V g) :
    SmoothAlong (Y := HodgeSheaf.Points Y) (Op.value V g) (center V g) := by
  intro x
  obtain ⟨d,hd⟩ := h x.val x.prop
  exact ⟨regular M V g x.prop.1 d hd,x.prop.2⟩

end n0det

/-!
## Fiber comparisons for a smooth bundle on the central fiber
-/

section n0pairing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical

open scoped Topology AlgebraicGeometry Schemes
open AlgebraicGeometry HodgeComparison HodgeSheaf
variable {X : Schemes.Space} {M : X.left.Modules} [Smooth X.hom]
 [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : Connection M)
open TransverseSpecialization SpecializationRelative SpecializationPiece
attribute [local instance] HasDerivedCategory.standard
variable (V : Op X) (g : Op.ring V) (A : KM (F.affine V) g) (h : A.V 1 = ⊤)
  (x : zeroSet V g)
abbrev Test := supported A →ₛₗ[(Op.char V x.prop.1).toRingHom] ℂ

private theorem factor_test {R L B : Type} [CommRing R] [AddCommGroup L] [AddCommGroup B]
    [Module R L] [Module R B] {p : R →+* ℂ} (s : L →ₗ[R] B) (hs : Surjective s)
    (z : L →ₛₗ[p] ℂ) (e : s.ker≤z.ker) : ∃! b : B →ₛₗ[p] ℂ,∀v,b (s v)=z v := by
  let q := s.quotKerEquivOfSurjective hs
  let b := (s.ker.liftQ z e).comp q.symm.toLinearMap
  have hb (v) : b (s v)=z v := by
    change s.ker.liftQ z e (q.symm (s v))=z v
    rw [← s.quotKerEquivOfSurjective_apply_mk hs v,LinearEquiv.symm_apply_apply,Submodule.liftQ_apply]
  refine ⟨b,hb,fun a ha => LinearMap.ext fun w => ?_⟩
  obtain ⟨v,rfl⟩ := hs w
  exact (ha v).trans (hb v).symm

set_option maxHeartbeats 800000 in
theorem at_sections (t : Dual M x.val) :
    ∃! b : Test F V g A x,∀v,b (sectionMap A h v)=t.eval v := by
  have _ := SpecializationSheaf.finite M V
  have _ := SpecializationSheaf.projective M V
  let s : Op.sections V M →ₗ[Op.ring V] supported A := sectionMap A h
  let p := Op.char V x.prop.1
  let z : Op.sections V M →ₛₗ[p.toRingHom] ℂ :=
    { t.evalMap V.val with map_smul' := dual_scalar M V x.prop.1 t }
  have e : s.ker≤z.ker := by
    intro v hv
    obtain ⟨w,rfl⟩ := (kernel A h v).mp hv
    change t.eval (g • w)=0
    rw [dual_scalar M V x.prop.1,←Op.value_eq V g x.prop.1,x.prop.2,zero_mul]
  have hb := factor_test (R := Op.ring V) (L := Op.sections V M) (B := supported A) (p := p.toRingHom)
    s (onto A h) z e
  exact hb

def read (t : Dual M x.val) : Test F V g A x := (at_sections F V g A h x t).choose
theorem read_eval (t : Dual M x.val) (v) : read F V g A h x t (sectionMap A h v) = t.eval v :=
  (at_sections F V g A h x t).choose_spec.1 v
def evaluate : Dual M x.val →ₗ[ℂ] Test F V g A x where
  toFun := read F V g A h x
  map_add' s t := by
    apply LinearMap.ext
    intro w
    obtain ⟨v,rfl⟩ := onto A h w
    simp only [LinearMap.add_apply,read_eval,Dual.eq_germ _ v x.prop.1]
  map_smul' a t := by
    apply LinearMap.ext
    intro w
    obtain ⟨v,rfl⟩ := onto A h w
    simp only [LinearMap.smul_apply,read_eval,Dual.eq_germ _ v x.prop.1,RingHom.id_apply]

theorem evaluate_bijective : Bijective (evaluate F V g A h x) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro t ht
    apply detect_zero M V x.prop.1
    intro v
    rw [← read_eval F V g A h x]
    exact LinearMap.congr_fun ht _
  intro b
  let z := b.comp (sectionMap A h)
  obtain ⟨t,ht⟩ := dual_factor M V x.prop.1 z.toAddMonoidHom z.map_smulₛₗ
  refine ⟨t,LinearMap.ext fun w => ?_⟩
  obtain ⟨v,rfl⟩ := onto A h w
  exact (read_eval _ _ _ _ _ _ _ v).trans (ht v)

end n0pairing

end
end SharpPeriods.TransverseBetti
