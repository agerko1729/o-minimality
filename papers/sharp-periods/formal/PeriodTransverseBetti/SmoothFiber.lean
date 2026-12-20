module

public import PeriodTransverseBetti.Fibers
public import PeriodTransverseBetti.Products

@[expose] public section

/-!
# Algebraic nearby cycles on the zero fiber without auxiliary presentations
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Noncritical zeros define smooth effective Cartier divisors
-/

section n0split

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical

open KaehlerDifferential TransverseSpecialization
variable {R S : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R] [CommRing S] [Algebra ℂ S]
  {g : R} (hg : Transverse g)
include hg in
theorem cancels : IsRegular g := by
  have _ := SpecializationAffine.reduced (R:=R)
  obtain ⟨d,c,hc⟩ := hg
  apply isRegular_iff_mem_nonZeroDivisors.mpr
  apply mem_nonZeroDivisors_iff_left.mpr
  intro x hx
  have h := congrArg d hx
  rw [d.leibniz,hc,map_zero,smul_eq_mul,smul_eq_mul] at h
  have he : x^2=0 := by linear_combination x*h - (d x+c*x)*hx
  exact IsNilpotent.eq_zero ⟨2,he⟩

variable (p : R →ₐ[ℂ] S)
include hg in
theorem central_smooth (hp : Surjective p) (hk : RingHom.ker p = Ideal.span {g}) :
    Algebra.Smooth ℂ S := by
  let _ := p.toRingHom.toAlgebra
  have _ : IsScalarTower ℂ R S := IsScalarTower.of_algebraMap_eq (fun z => (p.commutes z).symm)
  have _ := Algebra.FiniteType.of_surjective p hp
  have _ : Algebra.FinitePresentation ℂ S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine ⟨(Algebra.FormallySmooth.iff_split_injection (R := ℂ) (P := R) (A := S) hp).mpr ?_,inferInstance⟩
  obtain ⟨d,c,hc⟩ := hg
  let I := RingHom.ker (algebraMap R S)
  have hi : I = Ideal.span {g} := hk
  let v : I := ⟨g,by rw [hi];exact Ideal.subset_span rfl⟩
  let j := I.toCotangent.comp (LinearMap.toSpanSingleton R I v)
  let b := Algebra.linearMap R S
  have bk : b.ker≤j.ker := by
    intro x hx
    change I.toCotangent (x • v) = 0
    rw [← map_zero I.toCotangent,I.toCotangent_eq]
    change x*g-0∈I^2
    rw [sub_zero,pow_two]
    exact Ideal.mul_mem_mul hx v.prop
  let q := b.quotKerEquivOfSurjective hp
  let u := (b.ker.liftQ j bk).comp q.symm.toLinearMap
  have hu (x) : u (b x) = j x := by
    change b.ker.liftQ j bk (q.symm (b x)) = j x
    rw [← b.quotKerEquivOfSurjective_apply_mk hp x,LinearEquiv.symm_apply_apply,Submodule.liftQ_apply]
  let z := TensorProduct.isBaseChange R (KaehlerDifferential ℂ R) S
  let s := (z.lift (b.comp d.liftKaehlerDifferential)).restrictScalars R
  let t := (u.comp s).comp (kerCotangentToTensor ℂ R S)
  have he : t (I.toCotangent v) = I.toCotangent v := by
    have hd := LinearMap.congr_fun (z.lift_comp (b.comp d.liftKaehlerDifferential)) (D ℂ R g)
    change s (kerCotangentToTensor ℂ R S (I.toCotangent v)) = b (d.liftKaehlerDifferential (D ℂ R g)) at hd
    have hb : b (d g) = b 1 := by
      change p (d g) = p 1
      rw [hc,map_add,map_mul,show p g = 0 from v.prop,mul_zero,add_zero]
    change u (s _) = _
    rw [hd,Derivation.liftKaehlerDifferential_comp_D,hb,hu]
    change I.toCotangent ((1:R) • v) = _
    rw [one_smul]
  refine ⟨u.comp s,LinearMap.ext fun y => ?_⟩
  obtain ⟨x,rfl⟩ := I.toCotangent_surjective y
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (hi.le x.prop)
  have hx : x = a • v := Subtype.ext (ha.trans (mul_comm _ _))
  change t (I.toCotangent x)=I.toCotangent x
  rw [hx,map_smul,map_smul,he]

end n0split

/-!
## Algebraic nearby cycles on the zero fiber without auxiliary presentations
-/

section n0fiberScheme

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical

open AlgebraicGeometry GeometricPeriods TransverseSpecialization FreeConnection
open scoped AlgebraicGeometry Schemes
attribute [local instance] HasDerivedCategory.standard
variable {Y : Schemes.Space} (V : Op Y) {S : Type} [CommRing S] [Algebra ℂ S]
  (p : Op.ring V →ₐ[ℂ] S) (g : Op.ring V) (T : Divisor p g)
variable [Smooth Y.hom]
abbrev target := (Op.ring V) ⧸ Ideal.span {g}
abbrev quotient : Op.ring V →ₐ[ℂ] target V g := Ideal.Quotient.mkₐ ℂ _
theorem detected : SimpleZeros V g ↔ Algebra.Smooth ℂ (target V g) ∧ Divisor (quotient V g) g := by
  rw [simple_iff]
  constructor
  · intro h
    exact ⟨central_smooth h (quotient V g) Ideal.Quotient.mk_surjective Ideal.mk_ker,
      ⟨Ideal.Quotient.mk_surjective,Ideal.mk_ker,cancels h⟩⟩
  rintro ⟨h,T⟩
  have _ := h
  exact T.transverse

variable (P : Pair Y) (t : SimpleZeros V g)
include t in
theorem smooth_base : Smooth (Schemes.affine (target V g)).hom := by
  have _ := ((detected V g).mp t).1
  exact GeometricDirect.affine_smooth

def OnDivisor :=
  let h := (detected V g).mp t
  letI := h.1
  letI := smooth_base V g t
  ∃p : MixedInverseImage.Stable P (embedding V (quotient V g)),
    ∀a b,Canonical V (quotient V g) g h.2 P p a b

theorem onDivisor (u : P.space.Trivializes) : OnDivisor V g P t := by
  have _ := ((detected V g).mp t).1
  have _ := smooth_base V g t
  exact ⟨local_products P _ u, fun a b => TransverseBetti.canonical _ _ _ _ _ _ a b⟩

end n0fiberScheme

end
end SharpPeriods.TransverseBetti
