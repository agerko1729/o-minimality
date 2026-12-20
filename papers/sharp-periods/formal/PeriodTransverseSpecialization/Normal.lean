module

public import PeriodTransverseSpecialization.Transverse

@[expose] public section

/-!
# Every vector field on the divisor has a tangent lift
-/

namespace SharpPeriods.TransverseSpecialization

open Set Function SpecializationRelative SpecializationPiece

set_option autoImplicit false

noncomputable section

/-!
## Transversality of a smooth effective Cartier divisor
-/

section t9normal

open KaehlerDifferential
open scoped TensorProduct
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
  [Algebra.FormallySmooth ℂ R] [Algebra.FormallySmooth ℂ S] (p : R →ₐ[ℂ] S) (g : R)

/-- It suffices for the divisor to be smooth. A global coordinate
normal to all the level sets of the function is unnecessary. -/
theorem smooth (h : Surjective p) (he : RingHom.ker p = Ideal.span {g}) (hg : IsRegular g) : Transverse g := by
  let _ := p.toRingHom.toAlgebra
  have _ : IsScalarTower ℂ R S := IsScalarTower.of_algebraMap_eq (fun z => (p.commutes z).symm)
  let I := RingHom.ker (algebraMap R S)
  have hi : I = Ideal.span {g} := he
  let v : I := ⟨g,by rw [hi];exact Ideal.subset_span rfl⟩
  let j : R →ₗ[R] I.Cotangent := I.toCotangent.comp (LinearMap.toSpanSingleton R I v)
  have hj : Surjective j := by
    intro w
    obtain ⟨x,rfl⟩ := I.toCotangent_surjective w
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (hi.le x.prop)
    exact ⟨a,congrArg I.toCotangent (Subtype.ext ((mul_comm a g).trans ha.symm))⟩
  obtain ⟨s,hs⟩ := (Algebra.FormallySmooth.iff_split_injection (R := ℂ) (P := R) (A := S) h).mp inferInstance
  let t := s.comp (TensorProduct.mk R S (KaehlerDifferential ℂ R) 1)
  obtain ⟨q,hq⟩ := Module.projective_lifting_property j t hj
  let d := q.compDer (KaehlerDifferential.D ℂ R)
  have hw : I.toCotangent (d g • v) = I.toCotangent v :=
    (LinearMap.congr_fun hq (KaehlerDifferential.D ℂ R g)).trans (LinearMap.congr_fun hs (I.toCotangent v))
  have hh : d g * g - g ∈ I^2 := I.toCotangent_eq.mp hw
  rw [hi,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hh
  obtain ⟨a,ha⟩ := hh
  exact ⟨d,a,hg.right (by linear_combination ha)⟩

end t9normal

/-!
## Every vector field on the divisor has a tangent lift
-/

section t9tangent

open FormalConnection
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
  [Algebra.FormallySmooth ℂ R] (p : R →ₐ[ℂ] S) (g : R)

theorem lifts (h : Surjective p) (hg : p g=0) (ht : Transverse g) (δ : Derivation ℂ S S) :
    ∃ d : Derivation ℂ R R, d g = 0 ∧ Related p d δ := by
  let _ := p.toRingHom.toAlgebra
  have _ : IsScalarTower ℂ R S := IsScalarTower.of_algebraMap_eq (fun z => (p.commutes z).symm)
  let f := Algebra.linearMap R S
  let v := δ.compAlgebraMap R
  obtain ⟨e,he⟩ := Module.projective_lifting_property f v.liftKaehlerDifferential h
  let r := e.compDer (KaehlerDifferential.D ℂ R)
  have hr (x) : p (r x) = δ (p x) :=
    (LinearMap.congr_fun he _).trans (v.liftKaehlerDifferential_comp_D x)
  obtain ⟨n,c,hc⟩ := ht
  refine ⟨n g • r - r g • n,?_,fun x => ?_⟩
  · simp only [Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul,mul_comm,sub_self]
  rw [Derivation.sub_apply,Derivation.smul_apply,Derivation.smul_apply,smul_eq_mul,smul_eq_mul,map_sub,
    map_mul,map_mul,hr,hr,hc,map_add,map_one,map_mul,hg,mul_zero,add_zero,one_mul,map_zero,zero_mul,sub_zero]

theorem divisible (d : Derivation ℂ R R) (h : ∀ x : R, g ∣ d x) : ∃ e : Derivation ℂ R R,d = g • e := by
  let I := Ideal.span {g}
  let u : R →ₗ[R] I := LinearMap.toSpanSingleton R I ⟨g,Ideal.subset_span rfl⟩
  have hu : Surjective u := by
    rintro ⟨x,hx⟩
    obtain ⟨z,he⟩ := Ideal.mem_span_singleton.mp hx
    exact ⟨z,Subtype.ext ((mul_comm z g).trans he.symm)⟩
  let f := d.liftKaehlerDifferential
  have hh : ⊤ ≤ Submodule.comap f I := by
    rw [← KaehlerDifferential.span_range_derivation,Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    change f (KaehlerDifferential.D ℂ R x) ∈ I
    rw [show f _ = d x from d.liftKaehlerDifferential_comp_D x]
    exact Ideal.mem_span_singleton.mpr (h x)
  obtain ⟨e,he⟩ := Module.projective_lifting_property u (f.codRestrict I (fun _ => hh Submodule.mem_top)) hu
  refine ⟨e.compDer (KaehlerDifferential.D ℂ R),Derivation.ext fun x => ?_⟩
  have eq := congrArg Subtype.val (LinearMap.congr_fun he (KaehlerDifferential.D ℂ R x))
  change e (KaehlerDifferential.D ℂ R x) * g = f _ at eq
  rw [mul_comm,show f _ = d x from d.liftKaehlerDifferential_comp_D x] at eq
  exact eq.symm

end t9tangent

end
end SharpPeriods.TransverseSpecialization
