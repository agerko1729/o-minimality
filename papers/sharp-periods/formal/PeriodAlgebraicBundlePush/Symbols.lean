module

public import PeriodAlgebraicBundleGrowth.Projection
public import Mathlib.RingTheory.FiniteType

@[expose] public section

/-! # Good filtrations of finitely generated Weyl modules -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundlePush

open AlgebraicBundleGrowth
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    (P : Weyl K n M) (S : Submodule K M)

def expand := S ⊔ ⨆ i, S.map (P.action i)

theorem expand_le {T : Submodule K M} (h : S ≤ T) (ht : ∀ i v, v ∈ S → P.action i v ∈ T) :
    expand P S ≤ T := sup_le h (iSup_le fun i => Submodule.map_le_iff_le_comap.mpr (ht i))

theorem into (i) : S.map (P.action i) ≤ expand P S := (le_iSup (fun j => S.map (P.action j)) i).trans le_sup_right

theorem expand_fg (h : S.FG) : (expand P S).FG :=
  h.sup (Submodule.fg_iSup _ fun i => h.map (P.action i))

def level : ℕ → Submodule K M
  | 0 => S
  | k+1 => expand P (level k)

def Good (V : Tower K M) := ∀ k, V.F (k+1) = expand P (V.F k)

theorem Good.acts {P : Weyl K n M} {V : Tower K M} (h : Good P V) : V.Acts P.action := by
  intro i k v e
  rw [h]
  exact into P _ i ⟨v,e,rfl⟩

def filtration (hs : S.FG) : Tower K M where
  F := level P S
  mono := monotone_nat_of_le_succ (fun _ => le_sup_left)
  finite k := Module.Finite.iff_fg.mpr (by
    induction k with
    | zero => exact hs
    | succ k ih => exact expand_fg P _ ih)

theorem good (hs : S.FG) : Good P (filtration P S hs) := fun _ => rfl

theorem covers (hs : S.FG) (h : P.hull S = ⊤) : (filtration P S hs).Exhausts := by
  let V := filtration P S hs
  let A := ⨆ k, V.F k
  have he (v : M) : v ∈ A ↔ ∃ k, v ∈ V.F k := Submodule.mem_iSup_of_directed V.F V.mono.directed_le
  have ha : P.Stable A := by
    intro i v hv
    obtain ⟨k,hk⟩ := (he v).mp hv
    exact (he _).mpr ⟨k+1,(good P S hs).acts i k v hk⟩
  have hh : ⊤ ≤ A := h ▸ P.hull_le ha (le_iSup V.F 0)
  exact fun v => (he v).mp (hh Submodule.mem_top)

theorem finite (h : P.Finite) : ∃ V : Tower K M, Good P V ∧ V.Exhausts := by
  obtain ⟨T,ht,he⟩ := h
  exact ⟨_,good P T ht,covers P T ht he⟩

variable {N : Type} [AddCommGroup N] [Module K N] (Q : Weyl K n N) (f : M →ₗ[K] N)
def Linear := ∀ i v, Q.action i (f v) = f (P.action i v)

theorem bound (V : Tower K M) (h : V.Exhausts) (hs : S.FG) : ∃ k, S ≤ V.F k := by
  obtain ⟨s,rfl⟩ := hs
  choose k hk using h
  refine ⟨s.sup k,Submodule.span_le.mpr fun v hv => ?_⟩
  exact V.mono (Finset.le_sup hv) (hk v)

theorem Good.image {V : Tower K M} {W : Tower K N} (hg : Good P V) (hw : W.Exhausts)
    (ha : W.Acts Q.action) (hf : Linear P Q f) : ∃ d, ∀ k, (V.push f).F k ≤ W.F (d+k) := by
  obtain ⟨d,hd⟩ := bound ((V.push f).F 0) W hw (Module.Finite.iff_fg.mp ((V.push f).finite 0))
  refine ⟨d,fun k => ?_⟩
  induction k with
  | zero => exact hd
  | succ k ih =>
    change (V.F (k+1)).map f ≤ _
    rw [hg,Submodule.map_le_iff_le_comap]
    apply expand_le
    · exact fun _ h => W.mono (Nat.le_succ _) (ih ⟨_,h,rfl⟩)
    intro i v hv
    change f (P.action i v) ∈ W.F (d+(k+1))
    rw [← hf i v]
    exact ha i _ _ (ih ⟨_,hv,rfl⟩)

end SharpPeriods.AlgebraicBundlePush


end

/-! ## Commuting principal symbols on the associated graded module -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundlePush.Graded

open AlgebraicBundleGrowth
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    (P : Weyl K n M) (V : Tower K M)

def prev : ℕ → Submodule K M
  | 0 => ⊥
  | i+1 => V.F i

abbrev Seq := (k : ℕ) → V.F k

def limit (S : ℕ → Submodule K M) : Submodule K (Seq V) where
  carrier := {x | ∀ k, (x k).val ∈ S k}
  add_mem' hx hy k := (S k).add_mem (hx k) (hy k)
  zero_mem' k := (S k).zero_mem
  smul_mem' a _ hx k := (S k).smul_mem a (hx k)

def low := limit V (prev V)
abbrev Space := Seq V ⧸ low V
def one (k : ℕ) : V.F k →ₗ[K] Seq V := LinearMap.single K (fun i => ↑(V.F i)) k
def symbol (k : ℕ) : V.F k →ₗ[K] Space V := (low V).mkQ.comp (one V k)

theorem one_at (k : ℕ) (v : V.F k) : one V k v k = v := Pi.single_eq_same _ _
theorem one_other (k : ℕ) (v : V.F k) {j : ℕ} (h : j ≠ k) : one V k v j = 0 := Pi.single_eq_of_ne h _

theorem one_mem (S : ℕ → Submodule K M) (k : ℕ) (v : V.F k) (hv : v.val ∈ S k) :
    one V k v ∈ limit V S := by
  intro j
  by_cases h : j=k
  · subst j; rwa [one_at]
  rw [one_other _ _ _ h]
  exact (S j).zero_mem

theorem one_zero (k : ℕ) (v : V.F k) (hv : v.val ∈ prev V k) : symbol V k v = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (one_mem V _ _ _ hv)

variable (h : V.Acts P.action) (i : Symbol n)

def raise (x : Seq V) : Seq V
  | 0 => 0
  | k+1 => ⟨P.action i (x k),h i _ _ (x k).property⟩

def next : Module.End K (Seq V) where
  toFun := raise P V h i
  map_add' a b := funext fun k => by
    cases k with
    | zero => exact (add_zero _).symm
    | succ k => exact Subtype.ext (map_add (P.action i) _ _)
  map_smul' a b := funext fun k => by
    cases k with
    | zero => change 0 = a • (0 : V.F 0); rw [smul_zero]
    | succ k => exact Subtype.ext (map_smul (P.action i) _ _)

theorem low_next : low V ≤ (low V).comap (next P V h i) := by
  intro x hx k
  cases k with
  | zero => rfl
  | succ k =>
    change P.action i (x k) ∈ V.F k
    cases k with
    | zero => rw [show (x 0).val = 0 from hx 0,map_zero]; exact (V.F 0).zero_mem
    | succ k => exact h i k _ (hx (k+1))

def sigma : Module.End K (Space V) := (low V).mapQ _ (next P V h i) (low_next P V h i)

theorem sigma_apply (v : Seq V) : sigma P V h i ((low V).mkQ v) = (low V).mkQ (next P V h i v) := rfl

theorem sigma_one (k : ℕ) (v : V.F k) : sigma P V h i (symbol V k v) =
    symbol V (k+1) ⟨P.action i v,h i k _ v.property⟩ := by
  apply congrArg (low V).mkQ
  funext l
  cases l with
  | zero => rw [one_other V _ _ (Nat.succ_ne_zero _).symm]; rfl
  | succ l =>
    by_cases hl : l=k
    · subst l
      rw [one_at]
      exact Subtype.ext (congrArg (fun w : V.F k => P.action i w.val) (one_at V k v))
    rw [one_other V _ _ (by omega)]
    apply Subtype.ext
    change P.action i (one V k v l) = 0
    rw [one_other _ _ _ hl]
    exact map_zero _

end SharpPeriods.AlgebraicBundlePush.Graded


end

/-! ## The Noetherian algebra of principal symbols -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundlePush.Graded

open AlgebraicBundleGrowth
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    (P : Weyl K n M) (V : Tower K M)

theorem difference (i j : Symbol n) (v : M) (S : Submodule K M) (hv : v ∈ S) :
    P.action i (P.action j v) - P.action j (P.action i v) ∈ S := by
  have he (i j) : P.d i (P.x j v) - P.x j (P.d i v) ∈ S := by
    rw [P.dx_apply]
    split
    · exact hv
    exact S.zero_mem
  rcases i with (i|i) <;> rcases j with (j|j)
  · change (P.x i * P.x j) v - (P.x j * P.x i) v ∈ S
    rw [(P.xx i j).eq,sub_self]
    exact S.zero_mem
  · change P.x i (P.d j v) - P.d j (P.x i v) ∈ S
    rw [← neg_sub]
    exact S.neg_mem (he j i)
  · exact he i j
  change (P.d i * P.d j) v - (P.d j * P.d i) v ∈ S
  rw [(P.dd i j).eq,sub_self]
  exact S.zero_mem

variable (h : V.Acts P.action)

theorem commute (i j : Symbol n) : Commute (sigma P V h i) (sigma P V h j) := by
  apply LinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := (low V).mkQ_surjective v
  change (low V).mkQ (next P V h i (next P V h j z)) = (low V).mkQ (next P V h j (next P V h i z))
  refine (Submodule.Quotient.eq _).mpr ?_
  rintro (_|_|k)
  · exact sub_self _
  · change P.action i 0 - P.action j 0 ∈ V.F 0
    simp
  exact difference P i j (z k) _ (V.mono (Nat.le_succ k) (z k).property)

def algebra := Algebra.adjoin K (range (sigma P V h))

instance : IsMulCommutative (algebra P V h) := Algebra.isMulCommutative_adjoin K (by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
  exact commute P V h i j)

open scoped IsMulCommutative

instance : Algebra.FiniteType K (algebra P V h) :=
  (Subalgebra.fg_iff_finiteType _).mp ⟨(finite_range _).toFinset,by rw [Set.Finite.coe_toFinset]; rfl⟩

instance : IsNoetherianRing (algebra P V h) := Algebra.FiniteType.isNoetherianRing K (algebra P V h)

def generator (i : Symbol n) : algebra P V h := ⟨sigma P V h i,Algebra.subset_adjoin (mem_range_self _)⟩

theorem generator_apply (i : Symbol n) (v : Space V) : generator P V h i • v = sigma P V h i v := rfl

def stable (T : Submodule K (Space V)) (ht : ∀ i v, v ∈ T → sigma P V h i v ∈ T) :
    Submodule (algebra P V h) (Space V) where
  carrier := T
  zero_mem' := T.zero_mem
  add_mem' := T.add_mem
  smul_mem' f v hv := by
    have e : ∀ a ∈ algebra P V h, ∀ z ∈ T, a z ∈ T := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem x hx => obtain ⟨i,rfl⟩ := hx; exact ht i
      | algebraMap a => exact fun _ h => T.smul_mem a h
      | add x y _ _ hx hy => exact fun v hv => T.add_mem (hx _ hv) (hy _ hv)
      | mul x y _ _ hx hy => exact fun v hv => hx _ (hy _ hv)
    exact e _ f.property _ hv

end SharpPeriods.AlgebraicBundlePush.Graded
