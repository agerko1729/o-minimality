module

public import PeriodAlgebraicBundleAction.Generation

@[expose] public section

/-!
# Griffiths transversality gives the full differential order law
-/

namespace SharpPeriods.FilteredAction

open Set Function AlgebraicBundle AlgebraicBundleAction

set_option autoImplicit false

noncomputable section

/-!
## Exact comparison of derivation length and differential order
-/

section dLength

open AlgebraicBundle.Operators
open scoped Classical
variable {K : Type} [CommRing K] [Algebra ℂ K]
theorem right {L : Type} [Ring L] {T : Algebraic K L} {n : ℕ} {P : L}
    (h : T.Size n P) (d : Vec K) : T.Size (n+1) (P*T.z d) := by
  have e := (h.lie d).next.add (h.field d)
  rwa [Word.br,sub_add_cancel] at e

theorem size (B : AlgebraicBundleAction.Frame K) (n : ℕ) (P : ring K)
    (h : Order (n+1) P.val) : (standard K).Size (n+1) P := by
  let T := standard K
  induction n generalizing P with
  | zero =>
    have he : P = T.p (P.val 1) := Subtype.ext (Symbol.constant _ h)
    rw [he]
    exact .scalar 0 _
  | succ n ih =>
    have ha (a) : T.Size (n+1) (Word.br P (T.p a)) := ih _ (h a)
    have he : T.Size (n+2) (T.euler B P) :=
      Algebraic.Size.sum fun i => right (ha (B.t i)) (B.u i)
    have hv : (T.euler B P).val = Symbol.euler P.val B := by
      change (ring K).subtype (∑ i,_) = _
      rw [map_sum]
      rfl
    have hc : T.Size (n+1) ((n+1) • P - T.euler B P) := by
      apply ih
      change Order (n+1) ((n+1) • P.val - (T.euler B P).val)
      rw [hv]
      exact Symbol.reduce _ B h
    have hh := hc.next.add he
    rw [sub_add_cancel] at hh
    rw [← Projects.invert n P T.p]
    exact hh.left _

theorem order_iff [Algebra.Smooth ℂ K] (n : ℕ) (P : ring K) :
    Order (n+1) P.val ↔ (standard K).Size (n+1) P :=
  ⟨size (AlgebraicBundleAction.Frame.smooth K).some n P,fun h => projection.order h⟩

end dLength

/-!
## Griffiths transversality gives the full differential order law
-/

section dCompatible

open AlgebraicBundle.Operators
open scoped Classical
variable {K : Type} [CommRing K] [Algebra ℂ K]
variable {M : Type} [AddCommGroup M] [Module K M] (D : Left K M)
  (G : ℤ → Submodule K M) (dec : Antitone G)
  (low : ∀ p d a, a ∈ G (p+1) → D.act (field d) a ∈ G p)

include dec low in
theorem respects_size {n P} (h : (standard K).Size n P) :
    ∀ m : ℕ, n ≤ m+1 → ∀ p a, a ∈ G (p+m) → D.act P a ∈ G p := by
  induction h with
  | zero =>
    intro _ _ p a _
    rw [map_zero]
    exact (G p).zero_mem
  | scalar n b =>
    intro m _ p a ha
    change D.act (mult b) a ∈ G p
    rw [D.scalar]
    exact (G p).smul_mem b (dec (by omega) ha)
  | add _ _ ih jh =>
    intro m hm p a ha
    rw [map_add]
    exact (G p).add_mem (ih _ hm p a ha) (jh _ hm p a ha)
  | left b _ ih =>
    intro m hm p a ha
    rw [map_mul]
    change D.act (mult b) _ ∈ G p
    rw [D.scalar]
    exact (G p).smul_mem b (ih _ hm p a ha)
  | @field d n Q h ih =>
    intro m hm p a ha
    cases m with
    | zero =>
      rw [h.small (by omega),mul_zero,map_zero]
      exact (G p).zero_mem
    | succ m =>
      rw [map_mul]
      apply low p d
      apply ih m (by omega)
      rw [show p+1+(m:ℤ) = p+((m+1:ℕ) : ℤ) by omega]
      exact ha

include dec low in
theorem compatible [Algebra.Smooth ℂ K] (n : ℕ) (P : ring K) (h : Order (n+1) P.val)
    (p : ℤ) (a : M) (ha : a ∈ G (p+n)) : D.act P a ∈ G p :=
  respects_size D G dec low ((order_iff n P).mp h) n le_rfl p a ha

end dCompatible

end
end SharpPeriods.FilteredAction
