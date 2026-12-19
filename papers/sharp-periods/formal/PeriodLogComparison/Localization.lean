module

public import PeriodProper.Reverse

@[expose] public section

/-!
# Ordinary smooth presentations on principal localizations
-/

namespace SharpPeriods.LogComparison

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Adjoining an inverse in a smooth coordinate presentation
-/

section Extra

open Spread MvPolynomial
open scoped Classical

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  (P : Smooth K R) (f : R →ₐ[K] S)

namespace Extra

abbrev old := MvPolynomial (Fin P.patch.m) K
abbrev new := MvPolynomial (Fin (P.patch.m+1)) K

def includeOld : old P →+* new P := (rename Fin.succ).toRingHom

variable (b : old P) (t : S)

def chart : Fin (P.patch.m+1) → new P :=
  Fin.cons (X 0 * includeOld P b - 1) (fun i => includeOld P (P.patch.chart i))

def slots := insert (0 : Fin (P.patch.m+1)) (Fin.succ '' P.slots)

def equations := Ideal.span (chart P b '' slots P)

def evaluate : new P →+* S := eval₂Hom (algebraMap K S) (Fin.cons t (fun i => f (P.patch.poly (X i))))

theorem zero_eq : evaluate P f t (X 0) = t := by simp [evaluate]

theorem old_eq (a : old P) : evaluate P f t (includeOld P a) = f (P.patch.poly a) := by
  have he : (evaluate P f t).comp (includeOld P) = f.toRingHom.comp P.patch.poly := by
    refine ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [evaluate,includeOld,P.scalar]
    · simp [evaluate,includeOld]
  exact RingHom.congr_fun he a

theorem old_zero (a : old P) : pderiv 0 (includeOld P a) = 0 := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [includeOld]
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | mul_X a i ha =>
    rw [map_mul,pderiv_mul,ha]
    simp [includeOld,pderiv_X]

def jac := Arithmetic.jacobian (evaluate P f t) (chart P b)

theorem corner : jac P f b t 0 0 = f (P.patch.poly b) := by
  simp [jac,Arithmetic.jacobian,chart,old_zero,old_eq]

theorem below (i : Fin P.patch.m) : jac P f b t i.succ 0 = 0 := by
  simp [jac,Arithmetic.jacobian,chart,old_zero]

theorem block : (jac P f b t).submatrix Fin.succ Fin.succ =
    (Arithmetic.jacobian P.patch.poly P.patch.chart).map f := by
  funext i j
  change evaluate P f t (pderiv j.succ (chart P b i.succ)) = _
  rw [chart,Fin.cons_succ]
  change evaluate P f t (pderiv (Fin.succ j) (rename Fin.succ (P.patch.chart i))) = _
  rw [pderiv_rename (Fin.succ_injective _)]
  exact old_eq P f t _

theorem det : (jac P f b t).det = f (P.patch.poly b) * f (Arithmetic.jacobian P.patch.poly P.patch.chart).det := by
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  simp only [below,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,Fin.val_zero,pow_zero,one_mul,
    Fin.succAbove_zero,corner,block]
  exact congrArg _ (f.toRingHom.map_det _).symm

end Extra

end Extra

/-!
## The universal property of an affine localization
-/

section Universal

open Proper

variable {R S U : Type} [CommRing R] [CommRing S] [CommRing U] {f : R →+* S} {x : R}
  (h : Localized f x)

include h in
theorem extend (g : R →+* U) (hg : IsUnit (g x)) : ∃ k : S →+* U, k.comp f = g := by
  let _ := f.toAlgebra
  let _ := h.away
  exact ⟨IsLocalization.Away.lift x hg,RingHom.ext (IsLocalization.Away.lift_eq x hg)⟩

include h in
theorem unique (g k : S →+* U) (he : g.comp f = k.comp f) : g = k := by
  let _ := f.toAlgebra
  let _ := h.away
  exact IsLocalization.ringHom_ext (Submonoid.powers x) he

variable [Algebra R S] (x : R) [IsLocalization.Away x S]

theorem localized : Localized (algebraMap R S) x where
  unit := IsLocalization.Away.algebraMap_isUnit x
  lift z := by
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj x z
    exact ⟨n,a,ha.symm.trans (mul_comm ..)⟩
  kill z hz := by
    obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq x (hz.trans (map_zero (algebraMap R S)).symm)
    exact ⟨n,hn.trans (mul_zero _)⟩

end Universal

/-!
## Relations after adjoining one inverse
-/

section Kernel

open Spread MvPolynomial
open scoped Classical

namespace Extra

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  (P : Smooth K R) (f : R →ₐ[K] S) (b : old P) (t : S)
  (ht : t * f (P.patch.poly b) = 1) (hf : Proper.Localized f.toRingHom (P.patch.poly b))

theorem liftOld : ∃ g : R →+* (new P ⧸ equations P b),
    ∀ a, g (P.patch.poly a) = Ideal.Quotient.mk _ (includeOld P a) := by
  let H := (Ideal.Quotient.mk (equations P b)).comp (includeOld P)
  have he : RingHom.ker P.patch.poly ≤ RingHom.ker H := by
    rw [P.equations.kernel]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span ⟨i.succ,Or.inr ⟨i,hi,rfl⟩,by rw [chart,Fin.cons_succ]⟩
  exact ⟨P.patch.poly.liftOfSurjective P.onto ⟨H,he⟩,fun a =>
    RingHom.congr_fun (P.patch.poly.liftOfSurjective_comp P.onto ⟨H,he⟩) a⟩

include ht in
theorem vanish : equations P b ≤ RingHom.ker (evaluate P f t) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j,(rfl|⟨i,hi,rfl⟩),rfl⟩
  · change evaluate P f t (chart P b 0) = 0
    rw [chart,Fin.cons_zero,map_sub,map_one,map_mul,zero_eq,old_eq,ht,sub_self]
  · change evaluate P f t (chart P b i.succ) = 0
    rw [chart,Fin.cons_succ,old_eq,show P.patch.poly (P.patch.chart i) = 0 from P.equation hi,map_zero]

include hf ht in
theorem kernel : RingHom.ker (evaluate P f t) = equations P b := by
  let H := Ideal.Quotient.mk (equations P b)
  obtain ⟨g,hg⟩ := liftOld P b
  have he : H (X 0) * g (P.patch.poly b) = 1 := by
    have hh : H (chart P b 0) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0,Or.inl rfl,rfl⟩)
    rw [chart,Fin.cons_zero,map_sub,map_one,map_mul,sub_eq_zero] at hh
    rw [hg]; exact hh
  have hu : IsUnit (g (P.patch.poly b)) := IsUnit.of_mul_eq_one _ ((mul_comm ..).trans he)
  obtain ⟨k,hk⟩ := extend hf g hu
  have hkg (x : R) : k (f x) = g x := RingHom.congr_fun hk x
  have hv : k t = H (X 0) := hu.mul_right_cancel (by rw [he,← hkg,← map_mul,ht,map_one])
  have hp (a : old P) : (k.comp (evaluate P f t)) (includeOld P a) = H (includeOld P a) := by
    rw [RingHom.comp_apply,old_eq,hkg,hg]
  have hh : k.comp (evaluate P f t) = H := by
    refine ringHom_ext (fun c => ?_) (fun i => ?_)
    · simpa [includeOld] using hp (C c)
    cases i using Fin.cases with
    | zero => rw [RingHom.comp_apply,zero_eq,hv]
    | succ j => simpa [includeOld] using hp (X j)
  refine le_antisymm (fun a ha => ?_) (vanish P f b t ht)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change H a = 0
  rw [← hh,RingHom.comp_apply,show evaluate P f t a = 0 from ha,map_zero]

include ht hf in
theorem onto : Function.Surjective (evaluate P f t) := by
  intro y
  obtain ⟨n,x,hx⟩ := hf.lift y
  obtain ⟨a,rfl⟩ := P.onto x
  change f (P.patch.poly a) = f (P.patch.poly b)^n * y at hx
  refine ⟨X 0 ^ n * includeOld P a,?_⟩
  rw [map_mul,map_pow,zero_eq,old_eq,hx,← mul_assoc,← mul_pow,ht,one_pow,one_mul]

end Extra

end Kernel

/-!
## Ordinary smooth presentations on principal localizations
-/

section Away

open Spread MvPolynomial
open scoped Classical

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  (P : Smooth K R) (f : R →ₐ[K] S)

namespace Extra

variable (b : old P) (t : S) (ht : t * f (P.patch.poly b) = 1) (hf : Proper.Localized f.toRingHom (P.patch.poly b))

def coordinates : Gauss.Coordinates K S where
  m := P.patch.m + 1
  poly := evaluate P f t
  chart := chart P b
  unit := by change IsUnit (jac P f b t).det; rw [det]; exact hf.unit.mul (P.patch.unit.map f)
  generates T h _ := by
    refine top_unique fun a _ => ?_
    obtain ⟨x,rfl⟩ := onto P f b t ht hf a
    exact h x

def ordinary : Smooth K S where
  patch := coordinates P f b t ht hf
  scalar := eval₂Hom_C _ _
  onto := onto P f b t ht hf
  slots := slots P
  equations := ⟨onto P f b t ht hf,kernel P f b t ht hf⟩
  logarithmic := ∅

end Extra

include P in
theorem affine {q : R} (h : Proper.Localized f.toRingHom q) : ∃ U : Smooth K S, U.logarithmic = ∅ := by
  obtain ⟨b,rfl⟩ := P.onto q
  obtain ⟨t,ht⟩ := h.unit.exists_right_inv
  exact ⟨Extra.ordinary P f b t ((mul_comm ..).trans ht) h,rfl⟩

end Away

end
end SharpPeriods.LogComparison
