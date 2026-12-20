module

public import PeriodAlgebraicBundlePush.Symbols

@[expose] public section

/-! # Finite generation of the principal symbols of a good filtration -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundlePush.Graded

open AlgebraicBundleGrowth
open scoped IsMulCommutative
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    {P : Weyl K n M} {V : Tower K M} (h : Good P V)

abbrev Ring := algebra P V h.acts

def generated : Submodule (Ring h) (Space V) := Submodule.span (Ring h) (range (symbol V 0))

theorem fg : (generated h).FG := by
  obtain ⟨a,ha⟩ := Module.Finite.fg_top (R := K) (M := V.F 0)
  let A := (symbol V 0) '' (a : Set (V.F 0))
  have he : generated h = Submodule.span (Ring h) A := by
    apply le_antisymm _ (Submodule.span_mono (image_subset_range _ _))
    refine Submodule.span_le.mpr ?_
    rintro z ⟨x,rfl⟩
    let T := ((Submodule.span (Ring h) A).restrictScalars K).comap (symbol V 0)
    have e : ⊤ ≤ T := ha ▸ Submodule.span_le.mpr (fun _ hx => Submodule.subset_span ⟨_,hx,rfl⟩)
    exact e Submodule.mem_top
  rw [he]
  exact Submodule.fg_span (a.finite_toSet.image _)

theorem all (j : ℕ) : ∀ v : V.F j, symbol V j v ∈ generated h := by
  induction j with
  | zero => exact fun _ => Submodule.subset_span (mem_range_self _)
  | succ j ih =>
    let T := ((generated h).restrictScalars K).comap (symbol V (j+1))
    let S := T.map (V.F (j+1)).subtype
    have e : V.F (j+1) ≤ S := by
      refine (h j).le.trans (expand_le P _ ?_ ?_)
      · intro x hx
        let y : V.F (j+1) := ⟨x,V.mono (Nat.le_succ j) hx⟩
        have hy : symbol V (j+1) y = 0 := one_zero _ _ _ hx
        exact ⟨y,show symbol V (j+1) y ∈ generated h from hy.symm ▸ (generated h).zero_mem,rfl⟩
      intro i v hv
      let y : V.F (j+1) := ⟨P.action i v,h.acts i _ _ hv⟩
      have he := (generated h).smul_mem (generator P V h.acts i) (ih ⟨v,hv⟩)
      rw [generator_apply,sigma_one] at he
      exact ⟨y,he,rfl⟩
    intro v
    obtain ⟨w,hw,he⟩ := e v.property
    exact (show w = v from Subtype.ext he) ▸ hw

variable (S : ℕ → Submodule K M)

def subgroup := (limit V S).map (low V).mkQ

def filtered (ht : ∀ i k v, v ∈ S k → P.action i v ∈ S (k+1)) :
    Submodule (Ring h) (Space V) := stable P V h.acts (subgroup (V := V) S) <| by
  rintro i v ⟨x,hx,rfl⟩
  refine ⟨_,?_,(sigma_apply _ _ _ _ _).symm⟩
  rintro (_|k)
  · exact (S 0).zero_mem
  exact ht i k _ (hx k)

theorem inside (k : ℕ) (v : V.F k) (hv : v.val ∈ S k) :
    symbol V k v ∈ subgroup (V := V) S := ⟨_,one_mem _ _ _ _ hv,rfl⟩

theorem approximation (k : ℕ) (v : V.F k) (hv : symbol V k v ∈ subgroup (V := V) S) :
    ∃ w ∈ S k, v.val - w ∈ prev V k := by
  obtain ⟨z,hz,he⟩ := hv
  have e : one V k v - z ∈ low V := (Submodule.Quotient.eq _).mp he.symm
  have eqn : (one V k v k).val - (z k).val ∈ prev V k := e k
  rw [one_at] at eqn
  exact ⟨_,hz k,eqn⟩

end SharpPeriods.AlgebraicBundlePush.Graded


end

/-! ## A bounded filtration shift for stable subspaces -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundlePush.Graded

open AlgebraicBundleGrowth
open scoped IsMulCommutative
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    {P : Weyl K n M} {V : Tower K M} (h : Good P V)

theorem stabilize {R E : Type} [_root_.Ring R] [IsNoetherianRing R] [AddCommGroup E] [Module R E]
    (L : Submodule R E) (hl : L.FG) (q : ℕ → Submodule R E) (hm : Monotone q) :
    ∃ d, ∀ i, q i ⊓ L ≤ q d := by
  let T := fun i => q i ⊓ L
  let U := ⨆ i,T i
  have he : U ≤ L := iSup_le fun i => inf_le_right
  obtain ⟨a,ha⟩ := hl.of_le he
  have H : Monotone T := fun _ _ h => inf_le_inf_right L (hm h)
  have h (z : a) : ∃ i, z.val ∈ T i :=
    (Submodule.mem_iSup_of_directed T H.directed_le).mp (show z.val ∈ U from ha ▸ Submodule.subset_span z.property)
  choose k hk using h
  let d := Finset.univ.sup k
  have hd : U ≤ T d := ha ▸ Submodule.span_le.mpr (fun x hx =>
    H (Finset.le_sup (Finset.mem_univ (⟨x,hx⟩ : a))) (hk ⟨x,hx⟩))
  exact ⟨d,fun i => ((le_iSup T i).trans hd).trans inf_le_left⟩

include h in
theorem shift (L : Submodule K M) (W : Tower K M) (hi : ∀ k, W.F k ≤ L)
    (he : ∀ v ∈ L, ∃ k, v ∈ W.F k) (hw : W.Acts P.action) :
    ∃ d, ∀ k, V.F k ⊓ L ≤ W.F (d+k) := by
  let T := fun k => filtered h (W.shift k).F (hw.shift k)
  have hm : Monotone T := by
    intro a b e _ ⟨z,hz,ez⟩
    exact ⟨z,fun i => W.mono (Nat.add_le_add_right e i) (hz i),ez⟩
  obtain ⟨d,hd⟩ := stabilize (R := Ring h) (generated h) (fg h) T hm
  have lift (k) (v : M) (hv : v ∈ V.F k) (hl : v ∈ L) :
      ∃ w ∈ W.F (d+k), v - w ∈ prev V k := by
    obtain ⟨j,hj⟩ := he _ hl
    let x : V.F k := ⟨v,hv⟩
    have hx : symbol V k x ∈ T j :=
      inside _ _ _ (W.mono (Nat.le_add_right j k) hj)
    exact approximation (W.shift d).F k x (hd j ⟨hx,all h k x⟩)
  refine ⟨d,fun k => ?_⟩
  induction k with
  | zero =>
    intro v hv
    obtain ⟨w,hw,ew⟩ := lift _ v hv.1 hv.2
    rwa [show v = w from sub_eq_zero.mp ew]
  | succ k ih =>
    intro v hv
    obtain ⟨w,hw,ew⟩ := lift _ v hv.1 hv.2
    have hz := ih (show v-w ∈ V.F k ⊓ L from ⟨ew,L.sub_mem hv.2 (hi _ hw)⟩)
    rw [← sub_add_cancel v w]
    exact (W.F _).add_mem (W.mono (Nat.le_succ _) hz) hw

end SharpPeriods.AlgebraicBundlePush.Graded


end

/-! ## Finite generation in a sequence exact in the middle -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundlePush

open AlgebraicBundleGrowth
variable {K M N E : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommGroup E] [Module K E] {n : ℕ}
  {P : Weyl K n M} {Q : Weyl K n N} {R : Weyl K n E} {f : M →ₗ[K] N} {g : N →ₗ[K] E}

theorem Linear.map (hf : Linear P Q f) {L : Submodule K M} (h : P.Stable L) : Q.Stable (L.map f) := by
  rintro i v ⟨x,hx,rfl⟩
  exact ⟨_,h i _ hx,(hf i x).symm⟩

theorem Linear.comap (hf : Linear P Q f) {L : Submodule K N} (h : Q.Stable L) : P.Stable (L.comap f) :=
  fun i v hv => show f (P.action i v) ∈ L from (hf i v) ▸ h i _ hv

theorem Linear.ker (hf : Linear P Q f) : P.Stable f.ker := by
  intro i v hv
  change f (P.action i v) = 0
  rw [← hf,show f v = 0 from hv,map_zero]

theorem Linear.range (hf : Linear P Q f) : Q.Stable f.range := by
  rintro i v ⟨x,rfl⟩
  exact ⟨_,(hf i x).symm⟩

theorem Linear.comp (hf : Linear P Q f) (hg : Linear Q R g) : Linear P R (g.comp f) :=
  fun i v => (hg i (f v)).trans (congrArg g (hf i v))

theorem lift_fg (g : N →ₗ[K] E) (S : Submodule K E) (h : S.FG) (hg : S ≤ g.range) :
    ∃ T : Submodule K N, T.FG ∧ S ≤ T.map g := by
  obtain ⟨s,rfl⟩ := h
  have e (x : s) : ∃ v, g v = x.val := hg (Submodule.subset_span x.property)
  choose v hv using e
  refine ⟨_,Submodule.fg_span (finite_range v),Submodule.span_le.mpr fun x hx => ?_⟩
  exact ⟨_,Submodule.subset_span (mem_range_self _),hv ⟨x,hx⟩⟩

theorem finite_exact [CharZero K] (hf : Linear P Q f) (hg : Linear Q R g) (h : f.range = g.ker)
    (hp : P.Finite) (hr : R.Holonomic) : Q.Finite := by
  obtain ⟨S,hS,es⟩ := hp
  obtain ⟨T,hT,et⟩ := hr.fg hg.range
  obtain ⟨A,hA,ea⟩ := lift_fg g T hT (et ▸ R.le_hull T)
  let U := S.map f ⊔ A
  let V := Q.hull U
  have ev : Q.Stable V := Q.stable_hull U
  have hS' : S ≤ V.comap f := Submodule.map_le_iff_le_comap.mp (le_sup_left.trans (Q.le_hull U))
  have hl : f.range ≤ V := by
    have he : ⊤ ≤ V.comap f := es ▸ P.hull_le (hf.comap ev) hS'
    rintro x ⟨v,rfl⟩
    exact he Submodule.mem_top
  have hT' : T ≤ V.map g := ea.trans (Submodule.map_mono (le_sup_right.trans (Q.le_hull U)))
  have ht : g.range ≤ V.map g := et ▸ R.hull_le (hg.map ev) hT'
  refine ⟨U,(hS.map f).sup hA,top_unique fun v _ => ?_⟩
  obtain ⟨w,hw,he⟩ := ht (show g v ∈ g.range from ⟨_,rfl⟩)
  have e : v-w ∈ f.range := by rw [h,LinearMap.mem_ker,map_sub,he,sub_self]
  rw [← sub_add_cancel v w]
  exact V.add_mem (hl e) hw

end SharpPeriods.AlgebraicBundlePush


end

/-! ## Extension closure of holonomic Weyl modules -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundlePush

open AlgebraicBundleGrowth
variable {K M N E : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommGroup E] [Module K E] {n : ℕ}
  {P : Weyl K n M} {Q : Weyl K n N} {R : Weyl K n E} {f : M →ₗ[K] N} {g : N →ₗ[K] E}

theorem translate {V : Tower K M} {C : ℕ} (hv : V.Bounded n C) (b k : ℕ) :
    V.size (b+k) ≤ (C*(b+1)^n) * (k+1)^n := by
  have h : b + k + 1 ≤ (b+1)*(k+1) := by rw [add_mul,mul_add,mul_one,one_mul]; omega
  have e := (hv _).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left h n))
  rwa [mul_pow,← mul_assoc] at e

theorem bounded_image (hg : Linear Q R g) (hR : R.Holonomic) (V : Tower K N) (hV : Good Q V) :
    ∃ C, (V.push g).Bounded n C := by
  obtain ⟨W,C,hw,ha,hc⟩ := hR
  obtain ⟨d,hd⟩ := Good.image Q R g hV hw ha hg
  refine ⟨C*(d+1)^n,fun k => ?_⟩
  exact (Submodule.finrank_mono (hd k)).trans (translate hc d k)

theorem bounded_kernel (hf : Linear P Q f) (hP : P.Holonomic) (V : Tower K N) (hV : Good Q V) :
    ∃ C, (V.meet f.range).Bounded n C := by
  obtain ⟨W,C,hw,ha,hc⟩ := hP
  let Z := W.push f
  have hi (k) : Z.F k ≤ f.range := by rintro _ ⟨v,_,rfl⟩; exact ⟨_,rfl⟩
  have he : ∀ v ∈ f.range, ∃ k, v ∈ Z.F k := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨k,hk⟩ := hw v
    exact ⟨k,v,hk,rfl⟩
  obtain ⟨d,hd⟩ := Graded.shift hV f.range Z hi he (ha.push f hf)
  refine ⟨C*(d+1)^n,fun k => ?_⟩
  exact ((Submodule.finrank_mono (hd k)).trans (W.push_le f _)).trans (translate hc d k)

/-- The maps need only give an exact sequence at the middle term. -/
theorem extension [CharZero K] (hf : Linear P Q f) (hg : Linear Q R g) (h : f.range = g.ker)
    (hp : P.Holonomic) (hr : R.Holonomic) : Q.Holonomic := by
  obtain ⟨V,hv,ev⟩ := finite Q (finite_exact hf hg h hp.finite hr)
  obtain ⟨B,hB⟩ := bounded_image hg hr V hv
  obtain ⟨C,hC⟩ := bounded_kernel hf hp V hv
  rw [h] at hC
  refine ⟨V,B+C,ev,hv.acts,fun k => ?_⟩
  rw [← V.push_sum g k,add_mul]
  exact Nat.add_le_add (hB k) (hC k)

theorem surjective (hf : Linear P Q f) (hs : Surjective f) (hp : P.Holonomic) : Q.Holonomic := by
  obtain ⟨V,C,hv,ha,hc⟩ := hp
  exact ⟨V.push f,C,hv.push f hs,ha.push f hf,fun k => (V.push_le f k).trans (hc k)⟩

theorem injective [CharZero K] (hg : Linear Q R g) (hs : Injective g) (hr : R.Holonomic) : Q.Holonomic := by
  have h : Linear R Q 0 := fun _ _ => map_zero _
  exact extension h hg (by rw [LinearMap.range_zero,LinearMap.ker_eq_bot.mpr hs]) hr hr

end SharpPeriods.AlgebraicBundlePush
