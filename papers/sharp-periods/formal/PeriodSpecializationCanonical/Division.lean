module

public import PeriodSpecializationCanonical.Coherence

@[expose] public section

/-!
# Injectivity in positive indices
-/

namespace SharpPeriods.SpecializationCanonical

open Set Function AlgebraicBundleGrowth SpecializationGraded SpecializationInitial SpecializationRoots SpecializationTails SpecializationOperators

set_option autoImplicit false

noncomputable section

/-!
## Positive division by the normal coordinate
-/

section cPower

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K (n+1) M)

theorem low (c : Finset M) (j : ℤ) (hj : j ≤ 0) :
    (generated P c).V (j-1) ≤ ((generated P c).V j).map (P.x 0) := by
  let D := normal P K
  let S := hull (base P K) c
  refine iSup₂_le fun k hk => ?_
  rintro _ ⟨v,hv,rfl⟩
  let t := (-(k+1)).toNat
  have he : -(t:ℤ) = k+1 := by dsimp [t]; omega
  refine ⟨D.shift (-↑t) v,D.into S (by omega) (D.make S _ hv),?_⟩
  rw [show k= -((t+1:ℕ):ℤ) by omega,lower,lower,pow_succ']
  rfl

variable {P} (A : PreV P 0)

def Positive := ∀ a : ℚ, 0 < a → A.V (a+1) ≤ (A.V a).map (P.x 0)

theorem euler_image (a : ℚ) :
    MapsTo (SpecializationEuler.euler P 0) (A.V (a+1)) ((A.V a).map (P.x 0)) := by
  intro v hv
  refine ⟨P.d 0 v,?_,rfl⟩
  have hh := A.d _ hv
  rwa [add_sub_cancel_right] at hh

variable [CharZero K]
theorem lift {a : ℚ} (ha : 0 < a) {v : M} (hv : v ∈ A.V (a+1))
    (l : List ℚ) (hl : ∀ c ∈ l,a ≤ c)
    (he : product (SpecializationEuler.euler P 0) l v ∈ (A.V a).map (P.x 0)) :
    v ∈ (A.V a).map (P.x 0) := by
  induction l with
  | nil => exact he
  | cons c l ih =>
    rw [first,Module.End.mul_apply] at he
    have hh := euler_image A a ((A.stable (a+1)).all l hv)
    have hz : factor (SpecializationEuler.euler P 0) 0
        (product (SpecializationEuler.euler P 0) l v) ∈ (A.V a).map (P.x 0) := by
      rw [SpecializationRoots.eval,Rat.cast_zero,zero_smul,sub_zero]; exact hh
    exact ih (fun _ h => hl _ (List.mem_cons_of_mem _ h))
      (cancel (ha.trans_le (hl c (List.mem_cons_self ..))).ne hz he)

theorem positive (c : Finset M) (F : Data (generated P c)) : Positive F.normalize := by
  intro a ha v hv
  obtain ⟨j,hj⟩ := F.deep a
  obtain ⟨l,hl,h⟩ := F.narrow (a+1) (min 0 j-1)
  refine lift F.normalize ha hv l (fun d hd => by linarith [(hl d hd).2]) ?_
  exact Submodule.map_mono (((generated P c).mono (min_le_right 0 j)).trans hj)
    (low P c (min 0 j) (min_le_left ..) (h hv))

end cPower

/-!
## The rational Kashiwara–Malgrange filtration
-/

section cDef

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K (n+1) M)

/-- A global affine rational Kashiwara–Malgrange filtration along
coordinate zero, in the convention for left modules. -/
structure KM extends PreV P 0 where
  coherent : ∀ a, Generated (zero P) (V a)
  positive : Positive toPreV

variable {P}
def normalize [CharZero K] (c : Finset M) (F : Data (generated P c)) : KM P where
  toPreV := F.normalize
  coherent := finite c F
  positive := positive c F

theorem exists_filtration [CharZero K] [IsAlgClosed K] [Uncountable K] (h : P.Holonomic)
    (hc : SpecializationCenter.Criterion P) : Nonempty (KM P) := by
  obtain ⟨c,_,he,l,hl⟩ := exists_rational P h hc ∅
  exact ⟨normalize c ⟨l,hl,he⟩⟩

namespace KM
variable (A : KM P)

theorem stable (a : ℚ) : SpecializationOperators.Stable (zero P) (A.V a) := SpecializationCanonical.stable _ _
theorem noetherian (a : ℚ) : Noetherian (zero P) (A.V a) := SpecializationCanonical.noetherian P (A.coherent a)
theorem move (a : ℚ) : (A.V a).map (P.x 0) ≤ A.V (a+1) := Submodule.map_le_iff_le_comap.mpr (A.toPreV.x a)

theorem equality {a : ℚ} (ha : 0 < a) : (A.V a).map (P.x 0) = A.V (a+1) :=
  le_antisymm (A.move a) (A.positive a ha)

theorem powers {a : ℚ} (ha : 0 < a) (k : ℕ) : (A.V a).map ((P.x 0)^k) = A.V (a+k) := by
  induction k with
  | zero => simp only [pow_zero,Nat.cast_zero,add_zero]; exact Submodule.map_id _
  | succ k ih =>
    rw [pow_succ',Module.End.mul_eq_comp,Submodule.map_comp,ih,
      A.equality (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k)),Nat.cast_succ,add_assoc]
end KM

end cDef

/-!
## Injectivity in positive indices
-/

section cInject

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K (n+1) M)

theorem kernel (k : ℕ) : SpecializationOperators.Stable (zero P) ((P.x 0)^k).ker := by
  rintro f (rfl | hf) v hv
  · change ((P.x 0)^k) (P.x 0 v) = 0
    rw [← Module.End.mul_apply,← pow_succ,pow_succ',Module.End.mul_apply,LinearMap.mem_ker.mp hv,map_zero]
  obtain ⟨a,ha⟩ := translates P f hf k
  have hh := ha v
  rw [LinearMap.mem_ker.mp hv,map_zero,smul_zero,add_zero] at hh
  exact hh.symm

variable {P}
namespace KM
variable (A : KM P)

theorem torsion (a : ℚ) : ∃ k : ℕ, ∀ v ∈ A.V a, ((P.x 0)^(k+1)) v=0 → ((P.x 0)^k) v=0 := by
  let S := fun k : ℕ => A.V a ⊓ ((P.x 0)^k).ker
  have hm : Monotone S := monotone_nat_of_le_succ (fun k v hv => by
    refine ⟨hv.1,?_⟩
    change ((P.x 0)^(k+1)) v = 0
    rw [pow_succ',Module.End.mul_apply,LinearMap.mem_ker.mp hv.2,map_zero])
  have hs (k) : SpecializationOperators.Stable (zero P) (S k) :=
    fun f hf v hv => ⟨A.stable a f hf v hv.1,kernel P k f hf v hv.2⟩
  obtain ⟨k,hk⟩ := (A.noetherian a).stops S hm (fun _ => inf_le_left) hs
  exact ⟨k,fun v hv he => (hk (k+1) ⟨hv,he⟩).2⟩

variable [CharZero K]
theorem trivial {a : ℚ} (ha : 0 < a) {v : M} (hv : v ∈ A.V a) (hz : P.x 0 v = 0) : v = 0 := by
  have he : factor (SpecializationEuler.euler P 0) (-1) v = 0 := by
    have hh := sub_eq_iff_eq_add'.mp (P.dx_apply 0 0 v)
    rw [hz,map_zero,ite_eq_left rfl] at hh
    rw [SpecializationRoots.eval,Rat.cast_neg,Rat.cast_one,neg_one_smul,sub_neg_eq_add]
    exact hh.symm
  obtain ⟨k,hk⟩ := A.torsion a
  have hc : v ∈ A.V (a+k) := by
    apply strip (A.toPreV.stable (a+k)) (c := -1) _ (A.toPreV.interval a (a+k) hv)
    · rw [he]; exact Submodule.zero_mem _
    intro hx
    linarith [hx.1]
  rw [← A.powers ha k] at hc
  obtain ⟨w,hw,rfl⟩ := hc
  exact hk w hw (by rw [pow_succ']; exact hz)

theorem injective {a : ℚ} (ha : 0 < a) : Set.InjOn (P.x 0) (A.V a) := by
  intro v hv w hw he
  exact sub_eq_zero.mp (A.trivial ha ((A.V a).sub_mem hv hw) (by rw [map_sub,he,sub_self]))
end KM

end cInject

end
end SharpPeriods.SpecializationCanonical
