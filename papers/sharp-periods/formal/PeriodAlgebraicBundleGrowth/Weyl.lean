module

public import PeriodAlgebraicBundleGrowth.Bernstein

@[expose] public section

/-! # Polynomial growth of a filtered Weyl module -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrowth

open Tower
variable (K : Type) (n : ℕ) (M : Type) [Field K] [AddCommGroup M] [Module K M]

structure Weyl where
  x : Fin n → Module.End K M
  d : Fin n → Module.End K M
  xx : ∀ i j, Commute (x i) (x j)
  dd : ∀ i j, Commute (d i) (d j)
  dx : ∀ i j, bracket (d i) (x j) = if i=j then 1 else 0

abbrev Symbol := Fin n ⊕ Fin n
variable {K n M}

def Tower.Exhausts (V : Tower K M) := ∀ v, ∃ k, v ∈ V.F k

def Tower.Bounded (V : Tower K M) (n C : ℕ) := ∀ k, V.size k ≤ C*(k+1)^n

namespace Weyl
variable (P : Weyl K n M) (V : Tower K M)

def action : Symbol n → Module.End K M := Sum.elim P.x P.d
def dual : Symbol n → Module.End K M := Sum.elim P.d (-P.x)

private theorem rev (x d : Module.End K M) : bracket (-x) d = bracket d x := by
  change (-x)*d - d*(-x) = d*x - x*d
  rw [neg_mul,mul_neg,neg_sub_neg]

theorem coordinates : Coordinates P.action P.dual := by
  rintro (i|i) (j|j)
  · simp [action,dual,P.dx]
  · simp [action,dual,bracket_zero (P.dd i j)]
  · simp [action,dual,rev,bracket_zero (P.xx j i)]
  · simp [action,dual,rev,P.dx,eq_comm]

theorem dual_steps (h : V.Acts P.action) : V.Acts P.dual := by
  rintro (i|i)
  · exact h (.inr i)
  exact (h (.inl i)).neg

theorem lower [CharZero K] (h : V.Acts P.action) (hv : V.F 0 ≠ ⊥) (k : ℕ) :
    (k+1)^n ≤ V.size (4*n*k) :=
  bernstein P.coordinates h (P.dual_steps V h) hv n (by simp [Symbol]) k

/-- Holonomicity in its polynomial-growth formulation. -/
def Holonomic := ∃ (V : Tower K M) (C : ℕ), V.Exhausts ∧ V.Acts P.action ∧ V.Bounded n C

def Stable (S : Submodule K M) := ∀ i v, v ∈ S → P.action i v ∈ S

def hull (S : Submodule K M) := sInf {T : Submodule K M | P.Stable T ∧ S ≤ T}

theorem hull_le {S T : Submodule K M} (h : P.Stable T) (he : S ≤ T) : P.hull S ≤ T :=
  sInf_le ⟨h,he⟩

theorem le_hull (S : Submodule K M) : S ≤ P.hull S := le_sInf fun _ h => h.2

theorem stable_hull (S : Submodule K M) : P.Stable (P.hull S) := by
  intro i v hv
  exact Submodule.mem_sInf.mpr fun N hN => hN.1 i _ ((P.hull_le hN.1 hN.2) hv)

def Finite := ∃ S : Submodule K M, S.FG ∧ P.hull S = ⊤

end Weyl

end SharpPeriods.AlgebraicBundleGrowth


end

/-! ## Filtered subspaces and quotients -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrowth.Tower

variable {K M N : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (V : Tower K M) (L : Submodule K M) (f : M →ₗ[K] N)

theorem rank (A : Submodule K M) [Module.Finite K A] :
    Module.finrank K (A.map f) + Module.finrank K ↥(A ⊓ f.ker) = Module.finrank K A := by
  have h := (f.comp A.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq A _,Submodule.map_comap_subtype] at h
  exact h

def shift (t : ℕ) : Tower K M where
  F k := V.F (t+k)
  mono _ _ h := V.mono (Nat.add_le_add_left h t)
  finite k := V.finite (t+k)

def meet : Tower K M where
  F k := V.F k ⊓ L
  mono _ _ h := inf_le_inf_right _ (V.mono h)
  finite k := Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp (V.finite k)).of_le inf_le_left)

def subspace : Tower K L where
  F k := (V.F k).comap L.subtype
  mono _ _ h := Submodule.comap_mono (V.mono h)
  finite k := by
    let g : (V.F k).comap L.subtype →ₗ[K] V.F k := L.subtype.restrict fun _ h => h
    exact Module.Finite.of_injective g fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : V.F k => (z : M)) h))

theorem subspace_size (k : ℕ) : (V.subspace L).size k = (V.meet L).size k := by
  change Module.finrank K ((V.F k).comap L.subtype) = Module.finrank K ↥(V.F k ⊓ L)
  rw [← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype,inf_comm]

theorem meet_le (k : ℕ) : (V.meet L).size k ≤ V.size k := Submodule.finrank_mono inf_le_left

def push : Tower K N where
  F k := (V.F k).map f
  mono _ _ h := Submodule.map_mono (V.mono h)
  finite k := Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp (V.finite k)).map f)

theorem push_le (k : ℕ) : (V.push f).size k ≤ V.size k := Submodule.finrank_map_le _ _

theorem push_sum (k : ℕ) : (V.push f).size k + (V.meet f.ker).size k = V.size k := rank f _

variable {V} {A : Type} {T : A → Module.End K M} {S : A → Module.End K N}

theorem Exhausts.subspace (h : V.Exhausts) : (V.subspace L).Exhausts := fun x => h x

theorem Exhausts.push (h : V.Exhausts) (hf : Surjective f) : (V.push f).Exhausts := by
  rintro v
  obtain ⟨w,rfl⟩ := hf v
  obtain ⟨k,hk⟩ := h w
  exact ⟨k,w,hk,rfl⟩

theorem Acts.shift (h : V.Acts T) (t : ℕ) : (V.shift t).Acts T := fun i k v e => h i (t+k) v e

theorem Acts.meet (h : V.Acts T) (hf : ∀ i v, v ∈ L → T i v ∈ L) : (V.meet L).Acts T :=
  fun i k v e => ⟨h i k v e.1,hf i v e.2⟩

theorem Acts.push (h : V.Acts T) (hf : ∀ i v, S i (f v) = f (T i v)) : (V.push f).Acts S := by
  rintro i k _ ⟨v,hv,rfl⟩
  exact ⟨_,h i k v hv,(hf i v).symm⟩

end SharpPeriods.AlgebraicBundleGrowth.Tower


end

/-! ## Subobjects and quotients of Weyl modules -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrowth.Weyl

open Tower
variable {K M N : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {n : ℕ} (P : Weyl K n M) (x d : Fin n → Module.End K N)

theorem dx_apply (i j : Fin n) (v : M) : P.d i (P.x j v) - P.x j (P.d i v) = if i=j then v else 0 := by
  change bracket (P.d i) (P.x j) v = _
  rw [P.dx]
  split <;> rfl

def ofSub (f : N →ₗ[K] M) (hf : Injective f)
    (hx : ∀ i v, f (x i v) = P.x i (f v)) (hd : ∀ i v, f (d i v) = P.d i (f v)) : Weyl K n N where
  x := x
  d := d
  xx i j := LinearMap.ext fun v => hf <| by
    change f (x i (x j v)) = f (x j (x i v))
    simp only [hx]
    exact DFunLike.congr_fun (P.xx i j).eq (f v)
  dd i j := LinearMap.ext fun v => hf <| by
    change f (d i (d j v)) = f (d j (d i v))
    simp only [hd]
    exact DFunLike.congr_fun (P.dd i j).eq (f v)
  dx i j := LinearMap.ext fun v => hf <| by
    change f (d i (x j v) - x j (d i v)) = _
    rw [map_sub,hd,hx,hx,hd,P.dx_apply]
    split <;> simp [*]

def ofQuotient (f : M →ₗ[K] N) (hf : Surjective f)
    (hx : ∀ i v, x i (f v) = f (P.x i v)) (hd : ∀ i v, d i (f v) = f (P.d i v)) : Weyl K n N where
  x := x
  d := d
  xx i j := LinearMap.ext fun v => by
    obtain ⟨w,rfl⟩ := hf v
    change x i (x j (f w)) = x j (x i (f w))
    simp only [hx]
    exact congrArg f (DFunLike.congr_fun (P.xx i j).eq w)
  dd i j := LinearMap.ext fun v => by
    obtain ⟨w,rfl⟩ := hf v
    change d i (d j (f w)) = d j (d i (f w))
    simp only [hd]
    exact congrArg f (DFunLike.congr_fun (P.dd i j).eq w)
  dx i j := LinearMap.ext fun v => by
    obtain ⟨w,rfl⟩ := hf v
    change d i (x j (f w)) - x j (d i (f w)) = _
    rw [hx,hd,hd,hx,← map_sub,P.dx_apply]
    split <;> simp [*]

variable (L : Submodule K M) (h : P.Stable L)

def submodule : Weyl K n L :=
  P.ofSub (fun i => (P.x i).restrict (h (.inl i))) (fun i => (P.d i).restrict (h (.inr i)))
    L.subtype Subtype.val_injective (fun _ _ => rfl) (fun _ _ => rfl)

def quotient : Weyl K n (M ⧸ L) :=
  P.ofQuotient (fun i => L.mapQ L (P.x i) (h (.inl i))) (fun i => L.mapQ L (P.d i) (h (.inr i)))
    L.mkQ L.mkQ_surjective (fun _ _ => rfl) (fun _ _ => rfl)

theorem act_sub (i) (v : L) : ((P.submodule L h).action i v).val = P.action i v := by cases i <;> rfl

theorem act_quotient (i) (v : M) : (P.quotient L h).action i (L.mkQ v) = L.mkQ (P.action i v) := by cases i <;> rfl

theorem acts_submodule {V : Tower K M} (hv : V.Acts P.action) : (V.subspace L).Acts (P.submodule L h).action := by
  intro i k v e
  change ((P.submodule L h).action i v).val ∈ V.F (k+1)
  rw [act_sub]
  exact hv i k v e

theorem acts_quotient {V : Tower K M} (hv : V.Acts P.action) : (V.push L.mkQ).Acts (P.quotient L h).action :=
  hv.push _ (P.act_quotient L h)

variable {P}

theorem Holonomic.submodule (hp : P.Holonomic) : (P.submodule L h).Holonomic := by
  obtain ⟨V,C,hV,hA,hC⟩ := hp
  refine ⟨V.subspace L,C,hV.subspace L,P.acts_submodule L h hA,fun k => ?_⟩
  rw [V.subspace_size]
  exact (V.meet_le L k).trans (hC k)

theorem Holonomic.quotient (hp : P.Holonomic) : (P.quotient L h).Holonomic := by
  obtain ⟨V,C,hV,hA,hC⟩ := hp
  exact ⟨V.push L.mkQ,C,hV.push _ L.mkQ_surjective,P.acts_quotient L h hA,fun k => (V.push_le _ k).trans (hC k)⟩

end SharpPeriods.AlgebraicBundleGrowth.Weyl


end

/-! ## Finite length from polynomial growth -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrowth.Weyl

open Tower
variable {K M : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    {n C : ℕ} (P : Weyl K n M) (V : Tower K M)

def Weight (n : ℕ) (L : Submodule K M) (b : ℕ) :=
  ∃ d, ∀ k, b*(k+1)^n ≤ (V.meet L).size (d+4*n*k)

def capacity (n C : ℕ) := C*(1+4*n)^n

variable {V} (hv : V.Exhausts) (ha : V.Acts P.action) (hc : V.Bounded n C)
    {L U : Submodule K M} {b : ℕ}

omit [CharZero K] in
theorem weight_zero : Weight V n L 0 := ⟨0,by simp⟩

omit [CharZero K] in
include hc in
theorem estimate (h : Weight V n L b) : b ≤ capacity n C := by
  obtain ⟨d,hd⟩ := h
  have u : d+4*n*d+1 ≤ (1+4*n)*(d+1) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,one_mul]
    omega
  have he := ((hd d).trans (V.meet_le _ _)).trans (hc _)
  have e := he.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left u n))
  rw [mul_pow,← mul_assoc] at e
  exact Nat.le_of_mul_le_mul_right e (Nat.pow_pos (Nat.succ_pos d))

include hv ha in
theorem increment (hl : P.Stable L) (hu : P.Stable U) (hlt : L < U) (h : Weight V n L b) :
    Weight V n U (b+1) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨v,vU,vL⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨e,he⟩ := hv v
  let t := max d e
  let A := (V.meet U).shift t
  let B := A.push L.mkQ
  let Q := P.quotient L hl
  have hA : A.Acts P.action := (ha.meet U hu).shift t
  have hB : B.Acts Q.action := P.acts_quotient L hl hA
  have hn : B.F 0 ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨L.mkQ v,⟨v,⟨V.mono (le_max_right _ _) he,vU⟩,rfl⟩,fun h => vL ((Submodule.Quotient.mk_eq_zero L).mp h)⟩
  refine ⟨t,fun k => ?_⟩
  have hdim : B.size (4*n*k) + (V.meet L).size (t+4*n*k) = (V.meet U).size (t+4*n*k) := by
    have hz := A.push_sum L.mkQ (4*n*k)
    have hm : (A.meet L.mkQ.ker).F (4*n*k) = (V.meet L).F (t+4*n*k) := by
      change (V.F _ ⊓ U) ⊓ L.mkQ.ker = V.F _ ⊓ L
      rw [Submodule.ker_mkQ,inf_assoc,inf_eq_right.mpr hlt.le]
    unfold size at hz
    rw [hm] at hz
    exact hz
  have eL := (hd k).trans ((V.meet L).grows (Nat.add_le_add_right (le_max_left d e) _))
  rw [← hdim,add_mul,one_mul,add_comm (b*_)]
  exact Nat.add_le_add (Q.lower B hB hn k) eL

/-- A bound on the length of every strictly increasing chain. -/
def LengthLE (t : ℕ) := ∀ l (S : ℕ → Submodule K M), (∀ i ≤ l, P.Stable (S i)) →
  (∀ i < l, S i < S (i+1)) → l ≤ t

include hv ha hc in
theorem sized : P.LengthLE (capacity n C) := by
  intro l S hs ht
  apply estimate hc (L := S l)
  have hz : ∀ i ≤ l, Weight V n (S i) i := by
    intro i hi
    induction i with
    | zero => exact weight_zero
    | succ i ih => exact P.increment hv ha (hs i (by omega)) (hs _ hi) (ht i hi) (ih (by omega))
  exact hz l le_rfl

variable {P}

theorem Holonomic.length (h : P.Holonomic) : ∃ l, P.LengthLE l := by
  obtain ⟨_,_,hv,ha,hc⟩ := h
  exact ⟨_,P.sized hv ha hc⟩

theorem Holonomic.fg (h : P.Holonomic) (hl : P.Stable L) : ∃ S : Submodule K M, S.FG ∧ P.hull S = L := by
  obtain ⟨V,C,hv,ha,hc⟩ := h
  by_contra! hn
  have H (b : ℕ) : ∃ S : Submodule K M, S.FG ∧ S ≤ L ∧ Weight V n (P.hull S) b := by
    induction b with
    | zero => exact ⟨⊥,Submodule.fg_bot,bot_le,weight_zero⟩
    | succ b ih =>
      obtain ⟨S,hS,hL,hw⟩ := ih
      have e : P.hull S < L := lt_of_le_of_ne (P.hull_le hl hL) (hn S hS)
      obtain ⟨v,hvL,hvS⟩ := IsConcreteLE.exists_of_lt e
      let R := S ⊔ Submodule.span K {v}
      have hr : P.hull S < P.hull R :=
        lt_of_le_of_ne (P.hull_le (P.stable_hull R) (le_sup_left.trans (P.le_hull R))) fun he =>
          hvS (he.symm ▸ P.le_hull R (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
      exact ⟨R,hS.sup (Submodule.fg_span (finite_singleton v)),sup_le hL (Submodule.span_le.mpr (singleton_subset_iff.mpr hvL)),
        P.increment hv ha (P.stable_hull S) (P.stable_hull R) hr hw⟩
  obtain ⟨_,_,_,e⟩ := H (capacity n C + 1)
  exact (Nat.lt_succ_self _).not_ge (estimate hc e)

theorem Holonomic.finite (h : P.Holonomic) : P.Finite := h.fg (fun _ _ _ => Submodule.mem_top)

end SharpPeriods.AlgebraicBundleGrowth.Weyl
