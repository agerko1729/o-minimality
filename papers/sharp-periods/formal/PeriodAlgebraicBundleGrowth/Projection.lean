module

public import PeriodAlgebraicBundleGrowth.Weyl

@[expose] public section

/-! # The kernel of one differentiation has smaller growth degree -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrowth.Tower

variable {K M : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  {V : Tower K M} {X D : Module.End K M} (h : bracket D X = 1)

include h in
omit [CharZero K] in
theorem lowering {v : M} (hv : D v = 0) (j : ℕ) :
    D ((X^(j+1)) v) = ((j+1:ℕ):K) • (X^j) v := by
  have e := DFunLike.congr_fun (bracket_pow h j) v
  change D ((X^(j+1)) v) - (X^(j+1)) (D v) = _ at e
  rwa [hv,map_zero,sub_zero] at e

include h in
theorem kernel_power (k : ℕ) (a : Fin (k+1) → M) (ha : ∀ i, D (a i) = 0)
    (e : ∑ i, (X^i.val) (a i) = 0) : ∀ i, a i = 0 := by
  induction k with
  | zero =>
    intro j
    rw [Fin.eq_zero j]
    rw [Fin.sum_univ_succ] at e
    simpa using e
  | succ k ih =>
    rw [Fin.sum_univ_succ] at e
    let c := fun (j : Fin (k+1)) => ((j.val+1:ℕ):K) • a j.succ
    have hc (j) : D (c j) = 0 := by simp only [c,map_smul,ha,smul_zero]
    have hd := congrArg D e
    simp only [Fin.val_zero,pow_zero,Module.End.one_apply,map_add,ha,zero_add,Fin.val_succ,
      map_sum,lowering h (ha _),map_zero] at hd
    have he : ∑ j, (X^j.val) (c j) = 0 := by simpa only [c,map_smul] using hd
    have ht (j : Fin (k+1)) : a j.succ = 0 :=
      (smul_eq_zero.mp (ih c hc he j)).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    simp only [ht,map_zero,Finset.sum_const_zero,add_zero,Fin.val_zero,pow_zero,Module.End.one_apply] at e
    exact Fin.cases e ht

include h in
theorem kernel_rank (hx : V.Steps 1 X) (k t : ℕ) :
    (k+1)*(V.meet D.ker).size t ≤ V.size (t+k) := by
  let W := (V.meet D.ker).F t
  let T := V.F (t+k)
  let f : (Fin (k+1) → W) →ₗ[K] M :=
    ∑ i : Fin (k+1), (X^i.val).comp (W.subtype.comp (LinearMap.proj i))
  have he (a) : f a = ∑ i, (X^i.val) (a i : M) := by rw [show f = _ from rfl,LinearMap.sum_apply]; rfl
  have ht (a) : f a ∈ T := by
    rw [he]
    refine T.sum_mem fun i _ => (hx.pow _).mono (Nat.le_of_lt_succ i.isLt) t _ (a i).property.1
  let g := f.codRestrict T ht
  have hg : Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro a ha
    have e : f a = 0 := congrArg Subtype.val (show g a = 0 from ha)
    rw [he] at e
    have H := kernel_power h k (fun i => (a i : M)) (fun i => (a i).property.2) e
    exact funext fun i => Subtype.ext (H i)
  have hz := LinearMap.finrank_le_finrank_of_injective hg
  rw [Module.finrank_pi_fintype] at hz
  simpa [size,W,T] using hz

variable {n C : ℕ} (hv : V.Bounded (n+1) C) (hx : V.Steps 1 X)

def stepRate (n C : ℕ) := C*2^(n+1)

omit [CharZero K] in
include hv in
theorem twice (k : ℕ) : V.size (k+k+1) ≤ (k+1)*(stepRate n C*(k+1)^n) := by
  have e := hv (k+k+1)
  rw [show k+k+1+1 = 2*(k+1) by omega,mul_pow,pow_succ (k+1)] at e
  simpa only [stepRate,mul_comm,mul_left_comm,mul_assoc] using e

include h hv hx in
theorem kernel_bound : (V.meet D.ker).Bounded n (stepRate n C) := by
  intro k
  have t := ((kernel_rank h hx k k).trans (V.grows (Nat.le_succ _))).trans (twice hv k)
  exact Nat.le_of_mul_le_mul_left t (Nat.succ_pos _)

end SharpPeriods.AlgebraicBundleGrowth.Tower


end

/-! ## Averaging the dimensions in a filtered cokernel -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrowth.Tower

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {V : Tower K M} {D : Module.End K M}
  (hd : V.Steps 1 D)

include hd in
theorem step (k : ℕ) :
    (V.push D.range.mkQ).size (k+1) + V.size k ≤ V.size (k+1) + (V.meet D.ker).size k := by
  have h := V.push_sum D k
  have e := V.push_sum D.range.mkQ (k+1)
  rw [Submodule.ker_mkQ] at e
  have g : (V.push D).F k ≤ (V.meet D.range).F (k+1) := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨hd k v hv,v,rfl⟩
  have f : (V.push D).size k ≤ (V.meet D.range).size (k+1) := Submodule.finrank_mono g
  omega

include hd in
theorem telescope (k j : ℕ) :
    j * (V.push D.range.mkQ).size k + V.size k ≤ V.size (k+j) + j * (V.meet D.ker).size (k+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have s := step hd (k+j)
    have hg := (V.push D.range.mkQ).grows (show k ≤ k+j+1 by omega)
    have hk := (V.meet D.ker).grows (show k+j ≤ k+j+1 by omega)
    have hi := Nat.mul_le_mul_left j hk
    rw [← Nat.add_assoc,Nat.succ_mul,Nat.succ_mul]
    omega

variable [CharZero K] {X : Module.End K M} {n C : ℕ} (h : bracket D X = 1) (hv : V.Bounded (n+1) C)
    (hx : V.Steps 1 X)

def directRate (n C : ℕ) := stepRate n C * (1+2^n)

include h hd hv hx in
/-- The filtration inherited from the quotient drops an entire
degree. No strictness of the filtered differentiation map is needed. -/
theorem cokernel_bound : (V.push D.range.mkQ).Bounded n (directRate n C) := by
  intro k
  apply Nat.le_of_mul_le_mul_left (c := k+1) _ (Nat.succ_pos _)
  have he := telescope hd k (k+1)
  have hk := kernel_bound h hv hx (k+k+1)
  rw [show k+k+1+1 = 2*(k+1) by omega,mul_pow] at hk
  have hs := Nat.add_le_add (twice hv k) (Nat.mul_le_mul_left (k+1) hk)
  rw [← Nat.add_assoc] at he
  have hf := ((Nat.le_add_right _ _).trans he).trans hs
  simpa only [directRate,mul_add,add_mul,one_mul,mul_one,mul_assoc] using hf

end SharpPeriods.AlgebraicBundleGrowth.Tower


end

/-! ## Direct image along a coordinate projection -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrowth.Weyl

open Tower
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {n l : ℕ} (P : Weyl K n M) (e : Fin l ↪ Fin n)

def base : Weyl K l M where
  x i := P.x (e i)
  d i := P.d (e i)
  xx _ _ := P.xx _ _
  dd _ _ := P.dd _ _
  dx i j := by simp only [P.dx,e.injective.eq_iff]

theorem base_acts {V : Tower K M} (h : V.Acts P.action) : V.Acts (P.base e).action := by
  rintro (i|i)
  · exact h (.inl (e i))
  exact h (.inr (e i))

variable (D : Module.End K M)

def Invariant := ∀ i, Commute D (P.action i)

theorem invariant_ker (hc : P.Invariant D) : P.Stable D.ker := by
  intro i v hv
  change D (P.action i v) = 0
  exact (DFunLike.congr_fun (hc i).eq v).trans (by change P.action i (D v) = 0; rw [show D v = 0 from hv,map_zero])

theorem invariant_range (hc : P.Invariant D) : P.Stable D.range := by
  rintro i _ ⟨v,rfl⟩
  exact ⟨_,DFunLike.congr_fun (hc i).eq v⟩

theorem invariant_base (s : Fin n) (hs : ∀ i, s ≠ e i) : (P.base e).Invariant (P.d s) := by
  rintro (i|i)
  · apply sub_eq_zero.mp
    change bracket (P.d s) (P.x (e i)) = 0
    rw [P.dx,ite_eq_right (hs i)]
  exact P.dd _ _

variable (Q : Weyl K (n+1) M)

def tail := Q.base (Fin.succEmb n)

theorem invariant : Q.tail.Invariant (Q.d 0) := Q.invariant_base (Fin.succEmb n) 0 fun _ => Fin.succ_ne_zero _ |>.symm

/-- The two cohomology objects of the relative de Rham complex in
one variable, with their remaining coordinate operators. -/
def kernel := Q.tail.submodule (Q.d 0).ker (Q.tail.invariant_ker _ Q.invariant)

def cokernel := Q.tail.quotient (Q.d 0).range (Q.tail.invariant_range _ Q.invariant)

variable {Q} [CharZero K]

theorem Holonomic.kernel (hq : Q.Holonomic) : Q.kernel.Holonomic := by
  obtain ⟨V,C,hV,hA,hC⟩ := hq
  have h : bracket (Q.d 0) (Q.x 0) = 1 := by simp [Q.dx]
  refine ⟨V.subspace (Q.d 0).ker,stepRate n C,hV.subspace _,Q.tail.acts_submodule _ _ (Q.base_acts _ hA),?_⟩
  intro k
  rw [V.subspace_size]
  exact kernel_bound h hC (hA (.inl 0)) k

theorem Holonomic.cokernel (hq : Q.Holonomic) : Q.cokernel.Holonomic := by
  obtain ⟨V,C,hV,hA,hC⟩ := hq
  have h : bracket (Q.d 0) (Q.x 0) = 1 := by simp [Q.dx]
  refine ⟨V.push (Q.d 0).range.mkQ,directRate n C,hV.push _ (Q.d 0).range.mkQ_surjective,
    Q.tail.acts_quotient _ _ (Q.base_acts _ hA),?_⟩
  exact cokernel_bound (hA (.inr 0)) h hC (hA (.inl 0))

end SharpPeriods.AlgebraicBundleGrowth.Weyl
