module

public import PeriodPureAdjunction.Generator

@[expose] public section

/-! # Lifting the hypersurface across a square-zero thickening -/

noncomputable section

open Function Set
open scoped Classical
namespace SharpPeriods.PureAdjunction
open Polynomial PureCurve
variable {R S:Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (B:Generator ℂ R) (f:Polynomial R)

abbrev I := RingHom.ker (q f).toRingHom
abbrev Thick := R[X] ⧸ I f ^ 2
abbrev π : R[X]→ₐ[ℂ] Thick f := Ideal.Quotient.mkₐ ℂ _
abbrev lift : Thick f→ₐ[ℂ] A f := (q f).kerSquareLift

theorem lift_val (a) : lift f (π f a)=q f a:=AlgHom.kerSquareLift_mk _ _
theorem ideal_eq : I f=Ideal.span {f} := SetLike.ext fun _=>AdjoinRoot.mk_eq_zero.trans Ideal.mem_span_singleton.symm

theorem zero_iff (a) : π f a=0 ↔ f^2 ∣ a := by
  change Ideal.Quotient.mk (I f ^ 2) a=0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,ideal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton]

theorem square : π f f * π f f=0 := by rw [←map_mul,←pow_two];exact (zero_iff f _).mpr dvd_rfl

theorem multiple (a:Thick f) (h:lift f a=0) : ∃b:R[X],a=π f (f*b) := by
  obtain ⟨t,ht⟩:=Ideal.Quotient.mk_surjective a
  change π f t=a at ht
  rw [←ht,lift_val] at h
  obtain ⟨b,rfl⟩:=AdjoinRoot.mk_eq_zero.mp h
  exact ⟨b,ht.symm⟩

theorem product (a b:Thick f) (h:lift f a=0) (k:lift f b=0) : a*b=0 := by
  obtain ⟨s,rfl⟩:=multiple f a h
  obtain ⟨t,rfl⟩:=multiple f b k
  rw [map_mul,map_mul,mul_mul_mul_comm,square,zero_mul]

def perturb (D:Derivation ℂ R[X] R[X]) : R[X]→ₐ[ℂ]Thick f where
  toFun x:=π f x-π f f*π f (D x)
  map_zero' := by simp
  map_one' := by simp
  map_add' _ _ := by simp only [map_add];ring
  map_mul' x y := by
    simp only [Derivation.leibniz,smul_eq_mul,map_mul,map_add]
    linear_combination -(π f (D x)*π f (D y))*square f
  commutes' r := by rw [Derivation.map_algebraMap,map_zero,mul_zero,sub_zero,AlgHom.commutes]

theorem sufficient [Algebra.FormallySmooth ℂ R] (h:Regular B f) : Algebra.FormallySmooth ℂ (A f) := by
  have:=Algebra.FormallySmooth.comp ℂ R R[X]
  apply (Algebra.FormallySmooth.iff_split_surjection (q f) (onto f)).mpr
  obtain ⟨u,v,eq⟩:=h
  obtain ⟨a,rfl⟩:=onto f u
  obtain ⟨b,rfl⟩:=onto f v
  let L:=a • dx B + b • dy R
  have d:q f (L f)=1:=by change q f (a*dx B f+b*dy R f)=1;rw [map_add,map_mul,map_mul];exact eq
  let t:=perturb f L
  have e:t f=0:=by
    change π f f - π f f * π f (L f)=0
    rw [←mul_one_sub]
    exact product f _ _ (by rw [lift_val,q_f]) (by rw [map_sub,map_one,lift_val,d,sub_self])
  have k:I f≤RingHom.ker t.toRingHom:= (ideal_eq f).le.trans (Ideal.span_le.mpr (singleton_subset_iff.mpr e))
  refine ⟨(q f).liftOfSurjective (onto f) t k,AlgHom.ext fun x=>?_⟩
  obtain ⟨a,rfl⟩:=onto f x
  rw [AlgHom.comp_apply,AlgHom.liftOfSurjective_apply]
  change lift f (π f a - π f f * π f (L a))=q f a
  rw [map_sub,map_mul,lift_val,lift_val,q_f,zero_mul,sub_zero]

theorem smooth [Algebra.Smooth ℂ R] (h:Regular B f) : Algebra.Smooth ℂ (A f) :=
  ⟨sufficient B f h,Algebra.FinitePresentation.of_finiteType.mp (Algebra.FiniteType.trans (S:=R) inferInstance inferInstance)⟩

end SharpPeriods.PureAdjunction
