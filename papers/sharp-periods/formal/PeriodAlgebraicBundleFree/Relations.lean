module

public import PeriodAlgebraicBundle.Fields
public import Mathlib.RingTheory.Filtration
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The Euler derivation on the initial forms of a local ring -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundleFree

variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} (t : Fin n → R) (d : Fin n → Derivation ℂ R R)

def radial : Derivation ℂ R R := ∑ i, t i • d i

theorem radial_apply (a : R) : radial t d a = ∑ i, t i * d i a := by
  let e : Derivation ℂ R R →ₗ[R] R := { toFun := fun f => f a, map_smul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
  change e (∑ i, t i • d i) = _
  rw [map_sum]; rfl

variable (I : Ideal R) (ht : Ideal.span (range t) = I)

include ht in
theorem sumUp {k : ℕ} (a : R) (ha : ∀ i, d i a ∈ I ^ k) : radial t d a ∈ I ^ (k+1) := by
  rw [radial_apply,pow_succ']
  exact Submodule.sum_mem _ fun i _ => Ideal.mul_mem_mul (ht ▸ Ideal.subset_span (mem_range_self i)) (ha i)

include ht in
theorem radial_mem (a : R) : radial t d a ∈ I := by
  rw [radial_apply]
  exact Submodule.sum_mem _ fun i _ => I.mul_mem_right _ (ht ▸ Ideal.subset_span (mem_range_self i))

variable (hd : ∀ i j, d i (t j) = if i = j then 1 else 0)
include ht hd

theorem cotangent {a : R} (ha : a ∈ I) : radial t d a - a ∈ I ^ 2 := by
  have h : a ∈ Submodule.span R (range t) := show a ∈ Ideal.span (range t) from ht.symm ▸ ha
  clear ha
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    simp [radial_apply,hd]
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add,add_sub_add_comm]
    exact (I^2).add_mem ha hb
  | smul a x hx h =>
    have h' : x ∈ I := ht ▸ (show x ∈ Ideal.span (range t) from hx)
    have he := Ideal.mul_mem_mul h' (radial_mem t d I ht a)
    rw [← pow_two] at he
    rw [smul_eq_mul,(radial t d).leibniz,smul_eq_mul,smul_eq_mul,add_sub_right_comm,← mul_sub]
    exact (I^2).add_mem ((I^2).mul_mem_left _ h) he

/-- On the kth graded piece, the radial field acts by multiplication by k. -/
theorem graded (k : ℕ) {a : R} (ha : a ∈ I ^ k) : radial t d a - (k:R) * a ∈ I ^ (k+1) := by
  induction k generalizing a with
  | zero => simpa using radial_mem t d I ht a
  | succ k ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      have h₁ := Ideal.mul_mem_mul (ih hx) hy
      have h₂ := Ideal.mul_mem_mul hx (cotangent t d I ht hd hy)
      rw [← pow_succ] at h₁
      rw [← pow_add] at h₂
      have he : radial t d (x*y) - ((k+1:ℕ):R) * (x*y) =
          (radial t d x - (k:R)*x) * y + x * (radial t d y - y) := by
        rw [(radial t d).leibniz,smul_eq_mul,smul_eq_mul,Nat.cast_add,Nat.cast_one]
        ring
      rw [he]
      exact (I^(k+1+1)).add_mem h₁ h₂
    intro x y hx hy
    rw [map_add,mul_add,add_sub_add_comm]
    exact (I^(k+1+1)).add_mem hx hy

theorem raise {k : ℕ} (hk : 0 < k) {a : R} (ha : a ∈ I^k) (h : ∀ i, d i a ∈ I^k) : a ∈ I^(k+1) := by
  have hf := (I^(k+1)).sub_mem (sumUp t d I ht a h) (graded t d I ht hd k ha)
  rw [sub_sub_cancel] at hf
  have hu : IsUnit (k:R) := by
    rw [← map_natCast (algebraMap ℂ R)]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hk.ne')).map _
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  have he := (I^(k+1)).mul_mem_left b hf
  rwa [← mul_assoc,mul_comm b,hb,one_mul] at he

end SharpPeriods.AlgebraicBundleFree


end

/-! ## Minimal systems of generators over a local ring -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundleFree

open IsLocalRing Submodule
variable {R M : Type} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

/-- A minimal finite family has no relation with a unit coefficient. -/
theorem minimal [Module.Finite R M] : ∃ m : ℕ, ∃ v : Fin m → M, span R (range v) = ⊤ ∧
    ∀ a : Fin m → R, (∑ i, a i • v i) = 0 → ∀ j, a j ∈ maximalIdeal R := by
  have he : ∃ n : ℕ, ∃ J : Finset M, J.card = n ∧ span R (J:Set M) = ⊤ := by
    obtain ⟨J,hJ⟩ := Module.Finite.fg_top (R := R) (M := M)
    exact ⟨_,J,rfl,hJ⟩
  obtain ⟨J,hJ,hs⟩ := Nat.find_spec he
  let e := (Fintype.equivFin J).symm
  let v := fun i => (e i).val
  have hv : range v = (J : Set M) := by
    ext x
    exact ⟨fun ⟨i,h⟩ => h ▸ (e i).property,fun h => ⟨e.symm ⟨x,h⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
  refine ⟨_,v,by rw [hv,hs],fun a ha j => ?_⟩
  rw [mem_maximalIdeal]
  intro hu
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  let K := J.erase (v j)
  let S := span R (K : Set M)
  have hk : ∑ i ∈ Finset.univ.erase j, a i • v i ∈ S := by
    refine S.sum_mem fun i hi => S.smul_mem _ (subset_span ?_)
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hi).1 (e.injective (Subtype.ext h)),(e i).property⟩
  have ht : a j • v j ∈ S := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at ha
    rw [eq_neg_of_add_eq_zero_left ha]
    exact S.neg_mem hk
  have hvj : v j ∈ S := by simpa [smul_smul,mul_comm b,hb] using S.smul_mem b ht
  have hS : S = ⊤ := top_unique (hs ▸ Submodule.span_le.mpr (by
    intro x hx
    by_cases h : x = v j
    · rwa [h]
    exact subset_span (Finset.mem_erase.mpr ⟨h,hx⟩)))
  exact Nat.find_min he (hJ ▸ Finset.card_erase_lt_of_mem (e j).property) ⟨K,rfl,hS⟩

end SharpPeriods.AlgebraicBundleFree


end

/-! ## Differentially stable relations vanish by Krull intersection -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundleFree

open IsLocalRing Submodule
variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
    {n m : ℕ} (d : Fin n → Derivation ℂ R R) (v : Fin m → M)

def Relation (a : Fin m → R) := ∑ i, a i • v i = 0

/-- A relation may be differentiated, with a correction term coming
from differentiating the generators. -/
def Stable := ∀ (a : Fin m → R), Relation v a → ∀ k,
  ∃ b : Fin m → M, ∑ i, (d k (a i) • v i + a i • b i) = 0

theorem upstairs (hg : span R (range v) = ⊤) (hs : Stable d v) (I : Ideal R)
    (h : ∀ a : Fin m → R, Relation v a → ∀ j, a j ∈ I) (a : Fin m → R) (ha : Relation v a) (k j) :
    d k (a j) ∈ I := by
  obtain ⟨b,hb⟩ := hs a ha k
  have he (i) : ∃ c : Fin m → R, ∑ t, c t • v t = b i :=
    (Submodule.mem_span_range_iff_exists_fun R).mp (hg.symm ▸ mem_top)
  choose c hc using he
  let g := fun t => ∑ i, a i * c i t
  have hu : Relation v (fun t => d k (a t) + g t) := by
    simp only [Relation,add_smul,Finset.sum_add_distrib,g,Finset.sum_smul,← smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum,hc,← Finset.sum_add_distrib]
    exact hb
  have e := h _ hu j
  have eg : g j ∈ I := I.sum_mem fun i _ => I.mul_mem_right _ (h a ha i)
  exact (I.add_mem_iff_left eg).mp e

variable [IsNoetherianRing R] [IsLocalRing R] (t : Fin n → R) (ht : Ideal.span (range t) = maximalIdeal R)
    (hd : ∀ i j, d i (t j) = if i=j then 1 else 0)

include ht hd in
theorem independent (hg : span R (range v) = ⊤) (hs : Stable d v)
    (h : ∀ a : Fin m → R, Relation v a → ∀ i, a i ∈ maximalIdeal R) : LinearIndependent R v := by
  let I := maximalIdeal R
  have H (k : ℕ) : ∀ a : Fin m → R, Relation v a → ∀ i, a i ∈ I ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases hz : k = 0
      · subst k; simpa only [zero_add,pow_one] using h
      intro a ha i
      exact raise t d I ht hd (Nat.pos_of_ne_zero hz) (ih a ha i) (fun j => upstairs d v hg hs _ ih a ha j i)
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have e : a i ∈ ⨅ k : ℕ, I ^ k := Submodule.mem_iInf _ |>.mpr fun k => H k a ha i
  rwa [I.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal.isMaximal R).ne_top,Submodule.mem_bot] at e

include ht hd in
theorem free [Module.Finite R M] (hs : ∀ m (v : Fin m → M), Stable d v) : Module.Free R M := by
  obtain ⟨m,v,hg,h⟩ := minimal (R := R) (M := M)
  exact Module.Free.of_basis (Module.Basis.mk (independent d v t ht hd hg (hs m v) h) hg.ge)

end SharpPeriods.AlgebraicBundleFree
