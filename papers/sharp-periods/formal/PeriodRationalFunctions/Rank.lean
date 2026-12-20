module

public import PeriodCurveComparison.Rationality

@[expose] public section

/-!
# Generic rank of a family with finitely many columns
-/

namespace SharpPeriods.RationalFunctions

open Set Function Filter

set_option autoImplicit false

noncomputable section

namespace Rank
open scoped Classical
variable {R I J : Type} [CommRing R] [IsDomain R] [Fintype J] (v : I → J → R)

abbrev L (R : Type) [CommRing R] := FractionRing R
def cast (x : J → R) : J → L R := fun i => algebraMap R (L R) (x i)
def hull := Submodule.span (L R) (range fun i => cast (v i))
def lattice := Submodule.span R (range v)

omit [Fintype J] in
theorem clear {u : J → L R} (hu : u ∈ hull v) :
    ∃ t : R, t ≠ 0 ∧ ∃ w ∈ lattice v, ∀ j, cast w j = algebraMap R (L R) t * u j := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨1,one_ne_zero,v i,Submodule.subset_span (mem_range_self _),fun _ => by simp⟩
  | zero => exact ⟨1,one_ne_zero,0,(lattice v).zero_mem,fun _ => by simp [cast]⟩
  | add x y _ _ ha hb =>
    obtain ⟨s,hs,w,hw,he⟩ := ha
    obtain ⟨t,ht,z,hz,hf⟩ := hb
    refine ⟨s*t,mul_ne_zero hs ht,t • w + s • z,
      (lattice v).add_mem ((lattice v).smul_mem t hw) ((lattice v).smul_mem s hz),fun j => ?_⟩
    simp only [cast,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_mul,map_add] at *
    rw [he,hf]
    ring
  | smul a x _ ha =>
    obtain ⟨s,hs,w,hw,he⟩ := ha
    obtain ⟨⟨b,t⟩,ht⟩ := IsLocalization.surj (nonZeroDivisors R) a
    refine ⟨s*t.val,mul_ne_zero hs (nonZeroDivisors.ne_zero t.property),b • w,(lattice v).smul_mem _ hw,fun j => ?_⟩
    simp only [cast,Pi.smul_apply,smul_eq_mul,map_mul] at *
    rw [he,← ht]
    ring

theorem null (h : hull v ≠ ⊤) : ∃ w : J → R, w ≠ 0 ∧ ∀ i, ∑ j, v i j * w j = 0 := by
  have hh : (hull v).dualAnnihilator ≠ ⊥ := mt Submodule.dualAnnihilator_eq_bot_iff.mp h
  obtain ⟨a,ha,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hh
  let b := Pi.basisFun (L R) J
  obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) (fun j => a (b j))
  have ht (j) : ∃ x : R, algebraMap R (L R) x = algebraMap R (L R) s * a (b j) := by
    rw [← Algebra.smul_def]
    exact hs j
  choose w hw using ht
  refine ⟨w,fun he => hn (b.ext fun j => ?_),fun i => ?_⟩
  · have hs' : algebraMap R (L R) s ≠ 0 := (IsLocalization.map_units (L R) s).ne_zero
    exact (mul_eq_zero.mp (by rw [← hw,he,Pi.zero_apply,map_zero])).resolve_left hs'
  apply IsFractionRing.injective R (L R)
  have h0 := (Submodule.mem_dualAnnihilator a).mp ha (cast (v i))
    (Submodule.subset_span (mem_range_self i))
  rw [← b.sum_repr (cast (v i)),map_sum] at h0
  simp only [b,Pi.basisFun_repr,map_smul,smul_eq_mul,cast] at h0
  simp only [map_zero,map_sum,map_mul,hw,mul_left_comm _ (algebraMap R (L R) s),← Finset.mul_sum]
  rw [h0,mul_zero]

theorem full (h : hull v = ⊤) :
    ∃ t : R, t ≠ 0 ∧ ∀ (f : R →+* ℂ), f t ≠ 0 →
      ∀ (x : J → ℂ), (∀ i, ∑ j, f (v i j) * x j = 0) → x = 0 := by
  let e (i : J) : J → R := Pi.single i 1
  have hp (i) : ∃ t : R, t ≠ 0 ∧ t • e i ∈ lattice v := by
    obtain ⟨t,ht,w,hw,he⟩ := clear v (u := cast (e i)) (by rw [h]; trivial)
    have : w = t • e i := funext fun j => IsFractionRing.injective R (L R) (by
      rw [Pi.smul_apply,smul_eq_mul,map_mul]; exact he j)
    exact ⟨t,ht,this ▸ hw⟩
  choose t ht he using hp
  refine ⟨∏ i, t i,Finset.prod_ne_zero_iff.mpr (fun i _ => ht i),fun f hf x hx => ?_⟩
  have hh (w : J → R) (hw : w ∈ lattice v) : ∑ j, f (w j) * x j = 0 := by
    induction hw using Submodule.span_induction with
    | mem _ h => obtain ⟨i,rfl⟩ := h; exact hx i
    | zero => simp
    | add _ _ _ _ ha hb => simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib,ha,hb,add_zero]
    | smul _ _ _ ha => simp only [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,← Finset.mul_sum,ha,mul_zero]
  funext j
  have hj := hh _ (he j)
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [e,hk]) (by simp)] at hj
  simp only [e,Pi.smul_apply,smul_eq_mul,Pi.single_eq_same,mul_one] at hj
  rw [map_prod,Finset.prod_ne_zero_iff] at hf
  exact (mul_eq_zero.mp hj).resolve_left (hf j (Finset.mem_univ _))
end Rank

end
end SharpPeriods.RationalFunctions
