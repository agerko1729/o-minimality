module

public import PeriodCurveTest.Selection
public import PeriodCurveTest.Normalization

@[expose] public section

/-!
# Convergent realization of a complex algebraic curve at any parameter
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open scoped Topology
open MvPolynomial HolomorphicGerm IsLocalRing

variable {R : Type} [CommRing R] [Algebra ℂ R] [IsDomain R] [IsDiscreteValuationRing R]

/-- A local parameter gives the coordinate of a convergent analytic disc.
Relations other than the square system are recovered by Nakayama. -/
theorem Model.convergent (C : Model ℂ R) {t : R} (ht : Irreducible t) :
    ∃ φ : R →ₐ[ℂ] Hol 1, φ t = coord 0 := by
  obtain ⟨n,π,hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp C.finite
  let v := C.evaluate π
  obtain ⟨ρ,hρ⟩ := C.center
  have hp : ρ t = 0 := (hρ t).mpr ((mem_maximalIdeal _).mpr ht.not_isUnit)
  let c (i : Fin n) := ρ (v (X i))
  have he (p) : eval c p = ρ (v p) := by
    induction p using MvPolynomial.induction_on with
    | C z => rw [eval_C,← algebraMap_eq,v.commutes,ρ.commutes]; rfl
    | add p q h k => rw [map_add,map_add,map_add,h,k]
    | mul_X p i h => rw [map_mul,map_mul,map_mul,h,eval_X]
  have hs (i : Fin n) : ∃ a b, IsUnit (v b) ∧
      (v (X i) - algebraMap ℂ R (c i)) * v b = t*v a := by
    obtain ⟨x,y,hy⟩ := C.digit ht (v (X i))
    have hc : c i = x := by unfold c; rw [hy,map_add,map_mul,hp,zero_mul,add_zero,ρ.commutes]; rfl
    obtain ⟨a,b,hb,h⟩ := C.quotient π hπ y
    refine ⟨a,b,hb,?_⟩
    rw [hc,hy,add_sub_cancel_left,mul_assoc,show y*v b = v a from h]
  choose a b hb ha using hs
  let D : Remainder ℂ (Fin n) := ⟨c,a,b⟩
  have hv : D.Solves v t := ⟨hb,ha⟩
  have hu (p) (h : IsUnit (v p)) : eval c p ≠ 0 := by rw [he]; exact (h.map ρ).ne_zero
  obtain ⟨w,hw,ho⟩ := D.selection (fun i => hu _ (hb i))
  have hz : coord (0 : Fin 1) ∈ (⊥ : Ideal (Hol 1)).jacobson := by
    rw [Ideal.mem_jacobson_bot]
    intro x
    rw [unit_iff,map_add,map_mul,map_one,show origin (coord (0 : Fin 1)) = 0 from rfl,zero_mul,zero_add]
    exact one_ne_zero
  have hf : ∀ p, v p = 0 → w p = 0 := D.relations hv hw ht.ne_zero hz
    (fun p h => (he p).trans (by rw [h,map_zero]))
  obtain ⟨φ,hφ⟩ := C.factor π hπ w hf (fun p h => (unit_iff _).mpr (ho p ▸ hu p h))
  change ∀ p, φ (v p) = w p at hφ
  obtain ⟨p,q,hq,eq⟩ := C.quotient π hπ t
  change t*v q = v p at eq
  obtain ⟨r,s,hh⟩ := D.divide p
  have h0 : eval D.center p = 0 := by change eval c p = 0; rw [he,← eq,map_mul,hp,zero_mul]
  rw [h0] at hh
  obtain ⟨_,hR⟩ := hh R v t hv
  obtain ⟨hS,hg⟩ := hh (Hol 1) w _ hw
  rw [map_zero,sub_zero,← eq,mul_assoc] at hR
  have hk : v q * v s = v r := mul_left_cancel₀ ht.ne_zero hR
  rw [map_zero,sub_zero,← hφ,← eq,map_mul,← hφ r,← hk,map_mul,hφ s,← mul_assoc] at hg
  exact ⟨φ,(hq.map φ).mul_right_cancel (hS.mul_right_cancel hg)⟩

variable {t : R} (ht : Irreducible t) (φ : R →ₐ[ℂ] Hol 1) (hφ : φ t = coord 0)

include ht hφ

theorem convergent_injective : Function.Injective φ := by
  apply (injective_iff_map_eq_zero φ).mpr
  intro x hx
  by_contra hn
  obtain ⟨k,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn ht
  rw [map_mul,map_pow,hφ] at hx
  exact mul_ne_zero ((u.isUnit.map φ).ne_zero) (pow_ne_zero _ (coord_ne 0)) hx

theorem convergent_order (x : R) : origin (φ x) = 0 ↔ t ∣ x := by
  constructor
  · intro hx
    rw [← Ideal.mem_span_singleton,← (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp ht,mem_maximalIdeal]
    exact fun h => ((h.map φ).map origin).ne_zero hx
  · rintro ⟨y,rfl⟩
    rw [map_mul,map_mul,hφ,show origin (coord (0 : Fin 1)) = 0 from rfl,zero_mul]

end SharpPeriods.CurveTest
