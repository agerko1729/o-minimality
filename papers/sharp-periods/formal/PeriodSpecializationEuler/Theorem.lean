module

public import PeriodSpecializationEuler.Block

@[expose] public section

/-!
# Rational Euler eigenvalues in arbitrary dimension
-/

namespace SharpPeriods.SpecializationEuler

open Function AlgebraicBundleGrowth SpecializationCenter SpecializationDixmier

set_option autoImplicit false

noncomputable section

/-!
## Detecting irrational blocks on a coordinate hyperplane
-/

section uRestrict

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}

def Excludes (K : Type) [Field K] (k : ℕ) := ∀ (M : Type) [AddCommGroup M] [Module K M]
  (P : Weyl K (k+1) M), Criterion P → Covered K M → block (euler P (Fin.last k)) (irrational K) ≤ ⊥

theorem line [CharZero K] : Excludes K 0 := by
  intro T _ _ P h _ x hx
  change x = 0
  by_contra he
  obtain ⟨b,hb,hv⟩ := exists_root _ he hx
  exact hb (SpecializationKummer.rational P h hv)

variable (P : Weyl K (n+2) M)

theorem last : euler P.tail (Fin.last n) = euler P (Fin.last (n+1)) := rfl

theorem bijective [CharZero K] (ih : Excludes K n) (hp : Criterion P) (hm : Covered K M)
    (h : ∀ v, v ∈ block (euler P (Fin.last (n+1))) (irrational K)) : Bijective (P.x 0) := by
  let d := P.x 0
  have hh : P.tail.Invariant d := SpecializationPush.invariant P
  have ht (v) : v ∈ block (euler P.tail (Fin.last n)) (irrational K) := h v
  constructor
  · let S := d.ker
    let W := P.tail.submodule S (P.tail.invariant_ker _ hh)
    have hw := ih S W (SpecializationPush.restrict_ker P hp hh) (hm.submodule S)
    have he := intertwines W (Fin.last n) P.tail S.subtype (fun i v => (P.tail.act_sub _ _ i v).symm)
    refine LinearMap.ker_eq_bot.mp (bot_unique ?_)
    intro x hx
    let v : S := ⟨x,hx⟩
    have hz : v = 0 := hw (preimage he Subtype.val_injective _ (ht v.val))
    exact congrArg Subtype.val hz
  · let S := d.range
    let W := P.tail.quotient S (P.tail.invariant_range _ hh)
    have hw := ih (M ⧸ S) W (SpecializationPush.restrict_coker P hp hh) (hm.quotient S)
    have he := intertwines P.tail (Fin.last n) W S.mkQ (P.tail.act_quotient _ _)
    intro x
    have hz : S.mkQ x = 0 := hw (image he _ (ht x))
    exact (Submodule.Quotient.mk_eq_zero S).mp hz

end uRestrict

/-!
## Rational Euler eigenvalues in arbitrary dimension
-/

section uFinish

variable {K M : Type} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
  [AddCommGroup M] [Module K M] {n : ℕ}

theorem excludes (k : ℕ) : Excludes K k := by
  induction k with
  | zero => exact line
  | succ k ih =>
    intro N _ _ P hp hm x hx
    change x = 0
    by_contra h
    let j := Fin.last (k+1)
    let S := block (euler P j) (irrational K)
    have : Nontrivial S := ⟨⟨⟨x,hx⟩,0,fun he => h (congrArg Subtype.val he)⟩⟩
    let W := P.submodule S (invariant_block P j)
    have he : AlgebraicBundlePush.Linear W P S.subtype := fun i v => (P.act_sub _ _ i v).symm
    have hw := SpecializationImage.submodule S.subtype he Subtype.val_injective hp
    have hz (v : S) : v ∈ block (euler W j) (irrational K) :=
      preimage (intertwines W j P _ he) Subtype.val_injective _ v.prop
    obtain ⟨c,hc⟩ := spectrum (hm.submodule S) (W.x 0)
    have ht : euler (translate W c) j = euler W j := translated W c (Fin.last k)
    have hh := bijective (translate W c) ih (criterion W c hw) (hm.submodule S)
      (show ∀ v, v ∈ block (euler (translate W c) j) (irrational K) from ht.symm ▸ hz)
    rw [coordinate,ite_eq_left rfl] at hh
    exact hc hh

variable (P : Weyl K n M) (hp : Criterion P) (hc : Covered K M) (i : Fin n)
include hp hc

theorem vanishes : block (euler P i) (irrational K) = ⊥ := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := Equiv.swap (Fin.last n) i
    have he : euler (permute P e) (Fin.last n) = euler P i := by
      change euler P (e (Fin.last n)) = _
      rw [show e (Fin.last n) = i from Equiv.swap_apply_left _ _]
    rw [← he]
    exact bot_unique (excludes n M _ (permutation P e hp) hc)

theorem rational {b : K} (he : (euler P i).HasEigenvalue b) : ∃ q : ℚ, b = q := by
  by_contra h
  obtain ⟨x,hx,hn⟩ := he.exists_hasEigenvector
  have hz := eigen_block _ (show b ∈ irrational K from h) hx
  rw [vanishes P hp hc i] at hz
  exact hn hz

omit hp hc
def Claims : Prop :=
  ∀ (K M : Type) [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K] [AddCommGroup M] [Module K M]
    (n : ℕ) (P : Weyl K n M), Criterion P → Covered K M → ∀ (i : Fin n) (b : K),
    (P.x i * P.d i).HasEigenvalue b → ∃ q : ℚ, b = q

theorem verified : Claims := @rational

end uFinish

end
end SharpPeriods.SpecializationEuler
