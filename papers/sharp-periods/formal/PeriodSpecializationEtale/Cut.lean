module

public import Mathlib.Tactic.Ring
public import PeriodSpecializationEtale.Frame

@[expose] public section

/-!
# A normal derivative gives smoothness of the principal quotient
-/

namespace SharpPeriods.SpecializationEtale

open KaehlerDifferential Function

set_option autoImplicit false

noncomputable section

/-!
## Restriction to a principal hypersurface
-/

section Cut

variable {k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

abbrev Cut (g : A) := A ⧸ Ideal.span {g}

def project (k : Type) [CommRing k] [Algebra k A] (g : A) : A →ₐ[k] Cut g :=
  Ideal.Quotient.mkₐ k (Ideal.span {g})

theorem project_surjective (g : A) : Surjective (project k g) := Ideal.Quotient.mkₐ_surjective _ _

theorem project_eq (g x : A) : project k g x = 0 ↔ g ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

@[simp] theorem project_self (g : A) : project k g g = 0 := (project_eq _ _).mpr dvd_rfl

def factor (f : A →ₐ[k] B) {g : A} (hz : f g = 0) : Cut g →ₐ[k] B :=
  Ideal.Quotient.liftₐ (Ideal.span {g}) f fun x hx => by
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul,hz,zero_mul]

theorem factor_comp (f : A →ₐ[k] B) {g : A} (hz : f g = 0) :
    (factor f hz).comp (project k g) = f := Ideal.Quotient.liftₐ_comp _ _ _

theorem factor_apply (f : A →ₐ[k] B) {g : A} (hz : f g = 0) (x : A) :
    factor f hz (project k g x) = f x := DFunLike.congr_fun (factor_comp f hz) x

variable (d : Derivation k A A) {g : A} (hd : d g = 0)

include hd in
theorem preserves (x : A) (hx : project k g x = 0) : project k g (d x) = 0 := by
  obtain ⟨y,rfl⟩ := (project_eq _ _).mp hx
  rw [d.leibniz,hd,smul_zero,add_zero,smul_eq_mul,map_mul,project_self,zero_mul]

def descend : Derivation k (Cut g) (Cut g) :=
  Derivation.liftOfSurjective (project_surjective g) (preserves d hd)

theorem descend_apply (x : A) : descend d hd (project k g x) = project k g (d x) :=
  Derivation.liftOfSurjective_apply (project_surjective g) (preserves d hd) x

end Cut

/-!
## A normal derivative gives smoothness of the principal quotient
-/

section SmoothCut

variable {k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  (d : Derivation k A A) (f : A →ₐ[k] B) (c : B) (hc : c*c = 0)

/-- Correct a lift across a square-zero ideal in the normal direction. -/
def correct : A →ₐ[k] B where
  toFun x := f x - c * f (d x)
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by rw [map_add,map_add,map_add,mul_add]; abel
  map_mul' x y := by
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul]
    have hz : (c * f (d x)) * (c * f (d y)) = 0 := by rw [mul_mul_mul_comm,hc,zero_mul]
    rw [sub_mul,mul_sub,mul_sub,hz]
    ring
  commutes' x := by rw [d.map_algebraMap,map_zero,mul_zero,sub_zero,f.commutes]

variable {g : A} (hd : d g = 1)

include hd in
theorem cut_formallySmooth [Algebra.FormallySmooth k A] : Algebra.FormallySmooth k (Cut g) := by
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro S _ _ I hI m
  let π := Ideal.Quotient.mkₐ k I
  obtain ⟨p,hp⟩ := Algebra.FormallySmooth.comp_surjective k A I hI (m.comp (project k g))
  have hz : π (p g) = 0 := by
    rw [show π (p g) = m (project k g g) from DFunLike.congr_fun hp g,project_self,map_zero]
  have hr : p g ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hz
  have hh : p g * p g = 0 := by
    have he := Ideal.mul_mem_mul hr hr
    rwa [← pow_two,hI,Ideal.mem_bot] at he
  let l := correct d p (p g) hh
  have hl : l g = 0 := by
    change p g - p g * p (d g) = 0
    rw [hd,map_one,mul_one,sub_self]
  refine ⟨factor l hl,?_⟩
  apply AlgHom.ext
  intro y
  obtain ⟨x,rfl⟩ := project_surjective (k := k) g y
  change π (factor l hl (project k g x)) = m (project k g x)
  rw [factor_apply]
  change π (p x - p g * p (d x)) = _
  rw [map_sub,map_mul,hz,zero_mul,sub_zero]
  exact DFunLike.congr_fun hp x

include hd in
theorem cut_smooth [Algebra.Smooth k A] [IsNoetherianRing k] : Algebra.Smooth k (Cut g) :=
  ⟨cut_formallySmooth d hd,Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

end SmoothCut

end
end SharpPeriods.SpecializationEtale
