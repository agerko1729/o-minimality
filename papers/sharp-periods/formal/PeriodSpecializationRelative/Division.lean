module

public import PeriodSpecializationRelative.Compare

@[expose] public section

/-!
# Torsion supported on components of the zero locus
-/

namespace SharpPeriods.SpecializationRelative

open Set Function AlgebraicBundleGrowth

set_option autoImplicit false

noncomputable section

/-!
## The normal variable on finite jets
-/

section rRead

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
theorem up_zero (v : Jet M) : up R M v 0 = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ a b => simp [a,b]
  | single i m => simp

theorem up_next (v : Jet M) (j : ℕ) : up R M v (j+1) = v j := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ a b => simp [a,b]
  | single i m => simp [Finsupp.single_apply]

theorem down_at (v : Jet M) (j : ℕ) : down R M v j = ((j+1:ℕ):R) • v (j+1) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ a b => simp [a,b,smul_add]
  | single i m =>
    cases i with
    | zero => simp
    | succ i =>
      by_cases e : i = j
      · subst i; simp
      · simp [e]

theorem target_at (g : R) (v : Jet M) (j : ℕ) :
    target M g v j = g • v j - ((j+1:ℕ):R) • v (j+1) := by
  rw [multiply,Finsupp.sub_apply,Finsupp.smul_apply,down_at]

omit [Module R M] in
theorem extent (v : Jet M) : ∃ k, ∀ j ≥ k, v j = 0 := by
  refine ⟨v.support.sup id+1, fun j hj => Finsupp.notMem_support_iff.mp ?_⟩
  exact fun h => (Nat.not_succ_le_self _) (hj.trans (Finset.le_sup (f := id) h))

variable (g : R)
theorem extinct (v : Jet M) (k : ℕ) (h : ∀ j ≥ k, v j = 0) (hz : g • v = 0) :
    (target M g ^ k) v = 0 := by
  induction k generalizing v with
  | zero => exact Finsupp.ext fun j => h j (Nat.zero_le j)
  | succ k ih =>
    rw [pow_succ,Module.End.mul_apply]
    refine ih _ (fun j hj => ?_) (by rw [← map_smul,hz,map_zero])
    rw [multiply,hz,zero_sub,Finsupp.neg_apply,down_at,h _ (Nat.succ_le_succ hj),smul_zero,neg_zero]

end rRead

/-!
## Positive torsion lies in every step
-/

section rDeep

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
variable {F : FormalConnection.Flat R M} {g : R} (A : KM F g)

theorem remove_euler {a b : ℚ} (ha : 0 < a) {v : Jet M} (hv : v ∈ A.V a)
    (he : euler M g v ∈ A.V b) : v ∈ A.V b := by
  let _ := Module.compHom M (algebraMap ℂ R)
  let _ := IsScalarTower.of_compHom ℂ R M
  apply SpecializationRoots.strip ((pre A).stable b) (c := -1) _ ((pre A).interval a b hv)
  · rw [SpecializationRoots.eval,Rat.cast_neg,Rat.cast_one,neg_one_smul,sub_neg_eq_add]
    change target M g (up R M v) + v ∈ A.V b
    rwa [← weyl]
  intro hx
  linarith [hx.1]

theorem deep (k : ℕ) {a : ℚ} (ha : 0 < a) {v : Jet M} (hv : v ∈ A.V a)
    (hz : (target M g ^ k) v = 0) (b : ℚ) : v ∈ A.V b := by
  induction k generalizing a v b with
  | zero =>
    change v = 0 at hz
    rw [hz]
    exact Submodule.zero_mem _
  | succ k ih =>
    rw [pow_succ,Module.End.mul_apply] at hz
    have hm := A.d (b+1) (ih (by positivity) (A.x a hv) hz (b+1))
    rw [add_sub_cancel_right] at hm
    exact remove_euler A ha hv hm

end rDeep

/-!
## Torsion supported on components of the zero locus
-/

section rBlocked

variable {R : Type} [CommRing R] [Algebra ℂ R] {g : R}

omit [Algebra ℂ R] in
theorem no_square [IsReduced R] {r : R} (h : r * r = 0) : r = 0 :=
  (pow_eq_zero_iff (n := 2) two_ne_zero).mp (by rwa [pow_two])

theorem deriv_zero [IsReduced R] (d : Derivation ℂ R R) {r : R} (h : r * g = 0) : r * d g = 0 := by
  have t := congrArg d h
  rw [d.leibniz,map_zero,smul_eq_mul,smul_eq_mul] at t
  apply no_square
  linear_combination r * d g * t - d g * d r * h

def bounded (g : R) (k : ℕ) : Submodule R (Jet R) where
  carrier := {v | ∀ r, r*g=0 → ∀ j ≥ k,r * v j=0}
  zero_mem' _ _ _ _ := mul_zero _
  add_mem' h h' r hr j hj := by rw [Finsupp.add_apply,mul_add,h r hr j hj,h' r hr j hj,add_zero]
  smul_mem' c _ h r hr j hj := by rw [Finsupp.smul_apply,smul_eq_mul,mul_left_comm,h r hr j hj,mul_zero]

theorem bounded_stable [IsReduced R] (k : ℕ) : Stable (scalar R) g (bounded g k) := by
  have z (v : Jet R) (h : v ∈ bounded g k) (r : R) (hr : r*g=0) (j) (hj : k ≤ j+1) :
      r * target R g v j = 0 := by
    rw [target_at,smul_eq_mul,smul_eq_mul,mul_sub,← mul_assoc,hr,zero_mul,
      mul_left_comm,h r hr _ hj,mul_zero,sub_zero]
  refine ⟨fun v hv r hr j hj => z v hv r hr j (by omega),?_,?_⟩
  · intro v hv r hr j hj
    rw [euler,Module.End.mul_apply]
    cases j with
    | zero => rw [up_zero,mul_zero]
    | succ j => rw [up_next,z _ hv _ hr j hj]
  intro d v hv r hr j hj
  rw [apply_along,smul_eq_mul,mul_sub,← mul_assoc,deriv_zero d hr,zero_mul,sub_zero]
  exact deriv_zero d (hv r hr j hj)

variable (A : KM (scalar R) g)
theorem bounded_step [IsReduced R] (a : ℚ) : ∃ k,A.V a ≤ bounded g k := by
  obtain ⟨s,_,hs⟩ := A.coherent a
  let k := s.sup (fun v => v.support.sup id) + 1
  refine ⟨k,hs _ (bounded_stable k) (fun v hv r _ j hj => ?_)⟩
  have hz : v j = 0 := Finsupp.notMem_support_iff.mp fun h =>
    (Nat.not_succ_le_self _) (hj.trans ((Finset.le_sup (f := id) h).trans
      (Finset.le_sup (f := fun w => w.support.sup id) hv)))
  rw [hz,mul_zero]

theorem killed [IsReduced R] {a : ℚ} (ha : 0 < a) {v : Jet R} (hv : v ∈ A.V a)
    {r : R} (h : r*g=0) : r • v = 0 := by
  have gz (w : Jet R) : g • (r • w) = 0 := by rw [← mul_smul,mul_comm,h,zero_smul]
  obtain ⟨l,hl⟩ := extent (r • v)
  obtain ⟨k,hk⟩ := bounded_step A a
  have hp := deep A l ha ((A.V a).smul_mem r hv) (extinct g _ l hl (gz _)) (a+k)
  rw [← powers A ha k] at hp
  obtain ⟨w,hw,he⟩ := hp
  have hz : r • (r • v) = 0 := by
    rw [← he,← map_smul]
    exact extinct g _ k (hk hw r h) (gz w)
  ext j
  have hh : r * (r * v j) = 0 := DFunLike.congr_fun hz j
  change r * v j = 0
  apply no_square
  linear_combination v j * hh

end rBlocked

end
end SharpPeriods.SpecializationRelative
