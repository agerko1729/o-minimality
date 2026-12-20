module

public import PeriodSpecializationInitial.Words

@[expose] public section

/-!
# Initial Frobenius relations after reduction
-/

namespace SharpPeriods.SpecializationInitial

open Set Function AlgebraicBundleGrowth SpecializationGraded SpecializationPush SpecializationTails SpecializationCenter SpecializationOperators

set_option autoImplicit false

noncomputable section

/-!
## The space of vectors satisfying one arithmetic relation
-/

section vWitness

open scoped Classical
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K n M)

def witness (s : Expr K (Symbol n)) : Submodule K M where
  carrier := {v | ∃ J : Model P, ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
    ∃ w ∈ J.L, s.op P.action p v = p • w}
  zero_mem' := by
    obtain ⟨J,_⟩ := collect P ∅ ∅ ∅
    exact ⟨J,Filter.Eventually.of_forall fun _ _ => ⟨0,J.L.zero_mem,by simp⟩⟩
  add_mem' := by
    rintro x y ⟨I,hi⟩ ⟨J,hj⟩
    obtain ⟨L,_,_,hl⟩ := collect P ∅ ∅ {I,J}
    refine ⟨L,(hi.and hj).mono fun p hp he => ?_⟩
    obtain ⟨v,hv,ev⟩ := hp.1 he
    obtain ⟨w,hw,ew⟩ := hp.2 he
    exact ⟨v+w,L.L.add_mem ((hl I (by simp)).2 hv) ((hl J (by simp)).2 hw),
      by rw [map_add,ev,ew,nsmul_add]⟩
  smul_mem' := by
    rintro a x ⟨I,hi⟩
    obtain ⟨J,ha,_,hj⟩ := collect P {a} ∅ {I}
    refine ⟨J,hi.mono fun p hp he => ?_⟩
    obtain ⟨v,hv,ev⟩ := hp he
    exact ⟨a • v,J.smul (ha a (by simp)) ((hj I (by simp)).2 hv),by rw [map_smul,ev,smul_comm]⟩

end vWitness

/-!
## Only the highest normal weight survives
-/

section vCollect

open scoped Classical
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (T : Filtration P 0)

variable {ι : Type} (I : Finset ι) (s : ι → Expr K (Symbol (n+1))) (d : ι → ℤ) (b : ℤ)
  (hw : ∀ z ∈ I, Word (degree 0) (s z) (d z)) (hd : ∀ z ∈ I, d z ≤ b)
include hw hd

theorem leading {j : ℤ} {v : M} (hv : v ∈ T.V j) {p : ℕ} (hp : 0 < p) :
    (∑ z ∈ I.filter (fun z => d z = b), (s z).op T.gr.action p) (T.mark j v) =
      T.mark (j+p*b) ((∑ z ∈ I, (s z).op P.action p) v) := by
  rw [LinearMap.sum_apply,LinearMap.sum_apply,map_sum,Finset.sum_filter]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨hm,he⟩ := evaluate T (hw z hz) p j hv
  by_cases h : d z = b
  · rw [ite_eq_left h,he,h]
  rw [ite_eq_right h]
  have hh := mul_lt_mul_of_pos_left ((hd z hz).lt_of_ne h) (show (0:ℤ) < p by exact_mod_cast hp)
  exact ((T.zero_iff (T.mono (by omega) hm)).mpr (T.mono (by omega) hm)).symm

theorem bound {R : Subring K} (c : Finset M) (hc : ∀ z ∈ I, (s z).defined R)
    (j : ℤ) {v : M} (hv : v ∈ integral P R c j) (p : ℕ) :
    (∑ z ∈ I, (s z).op P.action p) v ∈ integral P R c (j+p*b) := by
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun z hz => ?_
  have hm := bounded (hw z hz) R c (hc z hz) p j hv
  have hh := mul_le_mul_of_nonneg_left (hd z hz) (Int.natCast_nonneg p)
  exact (normal P R).mono _ (show j + p*d z ≤ j+p*b by omega) hm

end vCollect

/-!
## Initial Frobenius relations after reduction
-/

section vPass

open scoped Classical
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (T : Filtration P 0)

variable {ι : Type} (I : Finset ι) (s : ι → Expr K (Symbol (n+1))) (d : ι → ℤ) (b : ℤ)
  (hw : ∀ z ∈ I, Word (degree 0) (s z) (d z)) (hd : ∀ z ∈ I, d z ≤ b)
include hw hd

variable (B : Submodule K M) (hb : SpecializationOperators.Stable (base P K) B)
  (he : Exhaustive (standard P B hb))
include he

theorem initial (hf : (∑ z ∈ I, (s z).poly) ∈ ideal P) :
    (∑ z ∈ I.filter (fun z => d z = b), (s z).poly) ∈ ideal (standard P B hb).gr := by
  let T := standard P B hb
  obtain ⟨u,hu,hp⟩ := SpecializationPush.sum I s P.action
  have hv := (mem_ideal P u).mp (hu.symm ▸ hf)
  obtain ⟨t,ht,hu'⟩ := SpecializationPush.sum (I.filter (fun z => d z = b)) s T.gr.action
  have hh : witness T.gr t = ⊤ := by
    refine T.span _ fun j v hj => ?_
    obtain ⟨L,hl⟩ := hv v
    obtain ⟨J,hc,_,hj'⟩ := collect P (I.biUnion fun z => (s z).coeffs) ∅ {L}
    obtain ⟨c,hB,hy,hL⟩ := covers P B hb he J j hj
    have hr (z) (hz : z ∈ I) : (s z).defined J.R :=
      fun k hk => hc k (Finset.mem_biUnion.mpr ⟨z,hz,hk⟩)
    obtain ⟨G,hG⟩ := one_model T J.R J.generated c (fun x hx => (normal P K).bottom B (hB x hx))
    refine ⟨G,(hl.and (pure (P := P) c J.generated)).mono fun p hz hpr => ?_⟩
    obtain ⟨w,hw',eq⟩ := hz.1 hpr
    rw [hp p hpr.ne_zero] at eq
    have ha := hz.2 hpr (j+p*b) w (hL ((hj' L (by simp)).2 hw'))
      (eq ▸ bound I s d b hw hd c hr j hy p)
    refine ⟨T.mark (j+p*b) w,(hG _ _ ha).2,?_⟩
    rw [hu' p hpr.ne_zero,leading T I s d b hw hd hj hpr.pos,eq,map_nsmul]
  rw [← ht,mem_ideal]
  intro v
  change v ∈ witness T.gr t
  rw [hh]; trivial

end vPass

end
end SharpPeriods.SpecializationInitial
