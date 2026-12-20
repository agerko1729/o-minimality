module

public import PeriodAlgebraicBundleAction.Length

@[expose] public section

/-! # Faithfulness of the action of words on the coordinate algebra -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAction

open AlgebraicBundle.Operators
variable {K : Type} [CommRing K] [Algebra ℂ K]

variable {L : Type} [Ring L]

open Word
variable {T : Algebraic K L}
structure Projects (T : Algebraic K L) where
  f : L →+* Op K
  left : ∀ a,f (T.p a) = AlgebraicBundle.Operators.left a
  field : ∀ d,f (T.z d) = d.toLinearMap

namespace Projects
variable (P : Projects T) {n : ℕ} {x : L}
theorem order (h : T.Size n x) : Order n (P.f x) := by
  induction h with
  | zero => rw [map_zero];exact Order.zero _
  | scalar n a => rw [P.left];exact (Order.constant _).mono (by omega)
  | add _ _ hp hq => rw [map_add];exact hp.add hq
  | @left a m _ g hp =>
    rw [map_mul,P.left]
    cases m with
    | zero => rw [g.small rfl,map_zero,mul_zero];rfl
    | succ m => simpa only [zero_add] using (Order.constant a).mul hp
  | @field d m _ g hp =>
    rw [map_mul,P.field]
    cases m with
    | zero => rw [g.small rfl,map_zero,mul_zero];exact Order.zero _
    | succ m => simpa only [Nat.add_comm 1 m] using (Order.deriv d).mul hp

def map : T.words →+* ring K where
  toFun x := ⟨P.f x,let ⟨n,h⟩ := x.prop; ⟨n,(P.order h).next⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def reciprocal (n : ℕ) : K := algebraMap ℂ K ((n:ℂ)+1)⁻¹
theorem invert (n : ℕ) (x : L) (p : K →+* L) :
    p (reciprocal n) * ((n+1) • x) = x := by
  have e : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  let c := p.comp (algebraMap ℂ K)
  change c ((n:ℂ)+1)⁻¹ * ((n+1) • x) = x
  rw [nsmul_eq_mul,← mul_assoc,← map_natCast c,← map_mul,Nat.cast_add_one,inv_mul_cancel₀ e,map_one,one_mul]

variable (F : Frame K)
include F in
theorem kernel (h : T.Size n x) (e : P.f x = 0) : x=0 := by
  induction n generalizing x with
  | zero => exact h.small rfl
  | succ n ih =>
    cases n with
    | zero =>
      obtain ⟨a,rfl⟩ := h.degree le_rfl
      have v := DFunLike.congr_fun ((P.left a).symm.trans e) 1
      change a*1=0 at v
      rw [mul_one] at v
      rw [v,map_zero]
    | succ n =>
      have hb (a) : br x (T.p a) = 0 := ih (h.bracket a) (by simp only [br,map_sub,map_mul,e,zero_mul,mul_zero,sub_zero])
      have hq := h.lower F
      change T.Size (n+1) (T.adj F (n+1) x) at hq
      simp only [Algebraic.adj,Algebraic.euler,hb,zero_mul,Finset.sum_const_zero,sub_zero] at hq
      have hz := ih hq (by rw [map_nsmul,e,smul_zero])
      rw [← invert n x T.p,hz,mul_zero]

include F in
theorem injective : Injective P.map := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨_,h⟩ := a.prop
  exact Subtype.ext (P.kernel F h (congrArg Subtype.val ha))
end Projects

end SharpPeriods.AlgebraicBundleAction


end

/-! ## Generation of every finite-order operator by functions and vector fields -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAction

open AlgebraicBundle.Operators
variable {K : Type} [CommRing K] [Algebra ℂ K]

variable {L : Type} [Ring L]

variable {T : Algebraic K L}
namespace Projects
variable (P : Projects T) (F : Frame K)
def image := T.words.map P.f
theorem scalar_mem (a : K) : AlgebraicBundle.Operators.left a ∈ P.image := ⟨_,T.scalar_mem a,P.left a⟩
theorem field_mem (d : Vec K) : d.toLinearMap ∈ P.image := ⟨_,T.field_mem d,P.field d⟩

include F in
theorem generated {n} {x : Op K} (h : Order (n+1) x) : x ∈ P.image := by
  induction n generalizing x with
  | zero => rw [Symbol.constant _ h];exact P.scalar_mem _
  | succ n ih =>
    have he : Symbol.euler x F ∈ P.image :=
      P.image.sum_mem (fun i _ => P.image.mul_mem (ih (h _)) (P.field_mem (F.u i)))
    have hy := ih (Symbol.reduce x F h)
    have g := P.image.add_mem hy he
    rw [sub_add_cancel] at g
    rw [← invert n x (P.f.comp T.p)]
    exact P.image.mul_mem ⟨_,T.scalar_mem _,rfl⟩ g
include F in
theorem onto : Surjective P.map := by
  intro y
  obtain ⟨_,h⟩ := y.prop
  obtain ⟨x,hx,e⟩ := P.generated F h
  exact ⟨⟨x,hx⟩,Subtype.ext e⟩
def equivalence : T.words ≃+* ring K := RingEquiv.ofBijective P.map ⟨P.injective F,P.onto F⟩
theorem lift_scalar (a : K) : (P.equivalence F).symm (mult a) = ⟨T.p a,T.scalar_mem a⟩ := by
  apply (P.equivalence F).injective
  rw [RingEquiv.apply_symm_apply]
  exact Subtype.ext (P.left a).symm
theorem lift_field (d : Vec K) : (P.equivalence F).symm (AlgebraicBundle.Operators.field d) = ⟨T.z d,T.field_mem d⟩ := by
  apply (P.equivalence F).injective
  rw [RingEquiv.apply_symm_apply]
  exact Subtype.ext (P.field d).symm
end Projects

end SharpPeriods.AlgebraicBundleAction


end

/-! ## Closure and induction for the whole ring of differential operators -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAction

open AlgebraicBundle.Operators
variable {K : Type} [CommRing K] [Algebra ℂ K]

variable {L : Type} [Ring L]

def standard (K : Type) [CommRing K] [Algebra ℂ K] : Algebraic K (ring K) where
  p := {
    toFun := mult
    map_zero' := Subtype.ext (map_zero (Algebra.lmul ℂ K))
    map_one' := Subtype.ext (map_one (Algebra.lmul ℂ K))
    map_add' _ _ := Subtype.ext (map_add (Algebra.lmul ℂ K) _ _)
    map_mul' _ _ := Subtype.ext (map_mul (Algebra.lmul ℂ K) _ _) }
  z := {toFun := field,map_zero' := Subtype.ext (LinearMap.ext fun _ => rfl),map_add' := field_add}
  scale := field_smul
  leibniz u a := sub_eq_iff_eq_add.mpr (field_mult u a)
  flat u v := (field_bracket u v _ (fun _ => rfl)).symm

def projection : Projects (standard K) where
  f := (ring K).subtype
  left _ := rfl
  field _ := rfl

theorem induction [Algebra.Smooth ℂ K] (H : ring K → Prop)
    (c : ∀ a,H (mult a)) (d : ∀ u,H (field u))
    (s : ∀ P Q,H P → H Q → H (P+Q)) (m : ∀ P Q,H P → H Q → H (P*Q)) : ∀ Q,H Q := by
  let T := standard K
  let f : Projects T := projection
  have hz : H 0 := by rw [← map_zero T.p];exact c 0
  have hh {n x} (h : T.Size n x) : H x := by
    induction h with
    | zero => exact hz
    | scalar _ a => exact c a
    | add _ _ hp hq => exact s _ _ hp hq
    | left a _ hp => exact m _ _ (c a) hp
    | field u _ hp => exact m _ _ (d u) hp
  intro Q
  obtain ⟨w,rfl⟩ := f.onto (Classical.choice (Frame.smooth K)) Q
  obtain ⟨_,e⟩ := w.prop
  exact hh e

theorem hom_ext [Algebra.Smooth ℂ K] (f g : ring K →+* L)
    (c : ∀ a,f (mult a) = g (mult a)) (d : ∀ u,f (field u) = g (field u)) : f=g := by
  apply RingHom.ext
  exact induction _ c d (fun _ _ h k => by rw [map_add,map_add,h,k]) (fun _ _ h k => by rw [map_mul,map_mul,h,k])

end SharpPeriods.AlgebraicBundleAction
