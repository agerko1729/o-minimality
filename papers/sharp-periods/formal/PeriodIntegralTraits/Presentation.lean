module

public import PeriodIntegralModels.Theorem
public import PeriodSpecializationEtale.Theorem
public import PeriodSpecializationTraits.Theorem

@[expose] public section

/-!
# Spreading an Euler derivation on the two local rings
-/

namespace SharpPeriods.IntegralTraits

open Set Function Filter Arithmetic CurveTest

set_option autoImplicit false

noncomputable section

/-!
## Unit Jacobians in affine curve presentations
-/

section uUnit

open Variation.SmoothBase
open scoped Classical
variable {A : Type} [CommRing A] [Algebra ℂ A]

theorem unit [Algebra.FiniteType ℂ A] {x : A} (h : ∀ f : A →ₐ[ℂ] ℂ, f x ≠ 0) : IsUnit x := by
  by_contra hn
  obtain ⟨I,hI,hx⟩ := Ideal.exists_le_maximal (Ideal.span {x}) (mt Ideal.span_singleton_eq_top.mp hn)
  have := hI
  obtain ⟨f,hf⟩ := AlgebraicBundleFree.complex_quotient I
  apply h f
  change x ∈ RingHom.ker f
  rw [hf]
  exact hx (Ideal.subset_span (mem_singleton x))

theorem determinant [Algebra.FiniteType ℂ A] {n : ℕ} {u : Fin n → A} {d : Fin n → Derivation ℂ A A}
    (h : Variation.Coordinates u d) (Q : Equations A n) :
    IsUnit (Q.morphism (AlgebraicChart.jacobian (Q.system u)).det) := by
  apply unit
  intro f
  rw [← Q.eval_char]
  have hm := (AlgebraicBundle.all_points Q u h _).mpr (Q.char_solves f)
  exact (AlgebraicBundle.regular_iff _ _ _).mp hm.1

theorem curve [Nontrivial A] (t : A) (h : (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] A).toRingHom.Etale) :
    ∃ Q : Equations A 1, IsUnit (Q.morphism (AlgebraicChart.jacobian (Q.system (fun _ => t))).det) := by
  have : Algebra.Smooth ℂ (Polynomial ℂ) := Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv ℂ Unit)
  have := SpecializationEtale.Frame.smooth (Polynomial.aeval t) h
  let W := (SpecializationEtale.Frame.line ℂ).transport (Polynomial.aeval t) h
  have he (i : Unit) : W.u i = t := Polynomial.aeval_X _
  have hc : Variation.Coordinates (fun _ : Fin 1 => t) (fun _ => W.dual ()) := by
    constructor
    · intro i j
      simpa only [he,Subsingleton.elim i j,ite_true] using W.acts () ()
    rw [← W.span]
    simp only [he,range_const]
  obtain ⟨Q⟩ := smooth_equations hc
  exact ⟨Q,determinant hc Q⟩

end uUnit

/-!
## The residue and regular local algebra of a curve place
-/

section uPlace

open scoped Classical
variable {R L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
  [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]
  (T : Trait ℂ R L)

abbrev place (R L : Type) [CommRing R] [Field L] [Algebra R L] := (algebraMap R L).range

def toPlace (R L : Type) [CommRing R] [Field L] [Algebra R L] [IsFractionRing R L] :
    R ≃+* place R L := RingEquiv.ofBijective (algebraMap R L).rangeRestrict
  ⟨fun _ _ he => IsFractionRing.injective R L (congrArg Subtype.val he),by
    rintro ⟨_,y,hy⟩; exact ⟨y,Subtype.ext hy⟩⟩

def special : SpecialFiber T.diff ℂ where
  R := place R L
  t := toPlace R L T.t
  nonzero := IsFractionRing.to_map_eq_zero_iff.not.mpr T.prime.ne_zero
  parameter := T.parameter
  eval := T.expansion.some.residue.comp (toPlace R L).symm.toRingHom
  vanishes := by
    change T.expansion.some.residue ((toPlace R L).symm (toPlace R L T.t)) = 0
    rw [RingEquiv.symm_apply_apply,T.expansion.some.residue_zero]
  divides w he := by
    obtain ⟨v,rfl⟩ := (toPlace R L).surjective w
    change T.expansion.some.residue ((toPlace R L).symm (toPlace R L v)) = 0 at he
    rw [RingEquiv.symm_apply_apply,T.expansion.some.residue_zero] at he
    exact map_dvd _ he
  clears x := by
    obtain ⟨a,k,hk⟩ := SpecializationTraits.poles T x
    exact ⟨k,a,hk.symm.trans (mul_comm _ _)⟩
  transverse x := by
    obtain ⟨v,rfl⟩ := (toPlace R L).surjective x
    obtain ⟨a,ha⟩ := T.regular v
    exact ⟨toPlace R L a,ha.trans (map_mul ..)⟩

omit [IsDomain R] [IsDiscreteValuationRing R] [Algebra ℂ R] [Algebra ℂ L] [IsScalarTower ℂ R L] [IsFractionRing R L] in
theorem inv_unit {x : R} (hx : IsUnit x) : (algebraMap R L x)⁻¹ ∈ place R L := by
  obtain ⟨z,hz⟩ := hx.exists_right_inv
  exact ⟨z,eq_inv_of_mul_eq_one_right (by rw [← map_mul,hz,map_one])⟩

end uPlace

/-!
## An étale Euler presentation of the local ring of a curve
-/

section uChart

open scoped Classical
variable {R L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
  [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]
  (T : Trait ℂ R L)

theorem presentation : ∃ m : ℕ, Nonempty (Arithmetic.Presentation (C := ℂ) (m := m) T.diff (place R L)) := by
  obtain ⟨A⟩ := SpecializationTraits.chart T
  obtain ⟨Q,hQ⟩ := curve A.coordinate A.etale
  let t := fun _ : Fin 1 => A.coordinate
  let g := (algebraMap R L).comp (A.map.toRingHom.comp Q.morphism.toRingHom)
  let J := AlgebraicChart.jacobian (Q.system t)
  have eq : (Arithmetic.jacobian g (Q.system t)).det = algebraMap R L (A.map (Q.morphism J.det)) := by
    rw [show Arithmetic.jacobian g (Q.system t) = g.mapMatrix J from rfl,← RingHom.map_det]
    rfl
  have hj : IsUnit (A.map (Q.morphism J.det)) := hQ.map A.map
  refine ⟨1+Q.a,g,fun p => ⟨A.map (Q.morphism p),rfl⟩,?_,?_,Q.system t,
    eq.symm ▸ (hj.map (algebraMap R L)).ne_zero,eq.symm ▸ inv_unit hj,?_⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨a,b,hb,he⟩ := A.localizes x
    obtain ⟨p,rfl⟩ := Q.onto a
    obtain ⟨q,rfl⟩ := Q.onto b
    refine ⟨p,q,(eq_div_iff (hb.map (algebraMap R L)).ne_zero).mpr ?_,inv_unit hb⟩
    change algebraMap R L x * algebraMap R L _ = algebraMap R L _
    rw [← map_mul,he]; rfl
  · intro z
    change T.diff.op (algebraMap R L (A.map (Q.morphism (MvPolynomial.C z)))) = _
    rw [← MvPolynomial.algebraMap_eq,Q.morphism.commutes,A.map.commutes,← IsScalarTower.algebraMap_apply ℂ R L,T.scalar]
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · right
    rw [Variation.SmoothBase.Equations.system,Fin.append_left]
    have h : g (Q.repr (t i)) = algebraMap R L T.t := by
      change algebraMap R L (A.map (Q.affine.π (Q.affine.lift A.coordinate))) = _
      rw [Q.affine.lift_eq,A.parameter]
    rw [h,T.parameter]
  left
  rw [Variation.SmoothBase.Equations.system,Fin.append_right]
  change T.diff.op (algebraMap R L (A.map (Q.morphism (Q.equation i)))) = _
  rw [Q.rel,map_zero,map_zero,map_zero]

end uChart

/-!
## Spreading an Euler derivation on the two local rings
-/

section uSpread

variable {R L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
  [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]
  (T : Trait ℂ R L)
theorem spread {s u : Set L} (hs : s.Finite) (hr : s ⊆ place R L) (hu : u.Finite) :
    ∃ (A : Subring L) (B : Subring ℂ) (h : algebraMap R L T.t ∈ A),
      Generated A ∧ A ≤ place R L ∧ s ⊆ A ∧ u ⊆ away A ⟨_,h⟩ ∧
      Nonempty (Arithmetic.Model (C := B) T.diff A) := by
  let t := algebraMap R L T.t
  choose k hk using (special T).clears
  let g := fun x => t^k x * x
  let v := insert t (s ∪ g '' u)
  have he : v ⊆ place R L := insert_subset_iff.mpr
    ⟨⟨T.t,rfl⟩,union_subset hr (image_subset_iff.mpr (fun x _ => hk x))⟩
  obtain ⟨_,⟨Q⟩⟩ := presentation T
  obtain ⟨A,B,hA,hi,hv,hb⟩ := Q.spread ((hs.union (hu.image g)).insert _) he
  exact ⟨A,B,hv (mem_insert ..),hA,hi,(fun _ hx => hv (.inr (.inl hx))),
    (fun x hx => ⟨k x,hv (.inr (.inr ⟨x,hx,rfl⟩))⟩),hb⟩

end uSpread

end
end SharpPeriods.IntegralTraits
