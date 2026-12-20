module

public import PeriodRelativeMonodromy.Weight

@[expose] public section

/-!
# The Lefschetz isomorphisms on the double-graded quotients
-/

namespace SharpPeriods.RelativeMonodromy

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## A relative monodromy filtration for split nilpotent endomorphisms
-/

section rmrel

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {l : ℕ}
  (N : Module.End R M) (W : Fin (l+1) → Submodule R M) (c : Fin l → ℤ) (H : ℤ → Submodule R M)

def upper (i : Fin l) (k : ℤ) := W i.succ ⊓ H k
def lower (i : Fin l) (k : ℤ) := W i.castSucc ⊔ H (k-1)

/-- The last two fields are injectivity and surjectivity on the
double-graded quotients. The centers allow the shifts used for
nearby and vanishing cycles. -/
structure Relative : Prop where
  monotone : Monotone H
  first : ∃ a,H a=⊥
  last : ∃ a,H a=⊤
  stable : Stable N W
  move : ∀ k,MapsTo N (H k) (H (k-2))
  injective : ∀ (i : Fin l) (r : ℕ) (v : M),v ∈ upper W H i (c i+r) →
    (N^r) v ∈ lower W H i (c i-r) → v ∈ lower W H i (c i+r)
  surjective : ∀ (i : Fin l) (r : ℕ) (v : M),v ∈ upper W H i (c i-r) →
    ∃ w ∈ upper W H i (c i+r),(N^r) w - v ∈ lower W H i (c i-r)

theorem one_shift (h : Stable N W) (k : ℤ) :
    MapsTo N (relative N W c k) (relative N W c (k-2)) := by
  have hz := shifts c h k 1
  simp only [Nat.cast_one,mul_one,pow_one] at hz
  exact Submodule.map_le_iff_le_comap.mp hz

theorem relative_injective (h : Stable N W) (hw : Monotone W) (hc : Monotone c) (hs : Split N W)
    (i : Fin l) (r : ℕ) (v : M) (hv : v ∈ upper W (relative N W c) i (c i+r))
    (he : (N^r) v ∈ lower W (relative N W c) i (c i-r)) : v ∈ lower W (relative N W c) i (c i+r) := by
  obtain ⟨p,s⟩ := slice N W i hs hw
  have hh := (s.lower hw hc (c i-r-1) (h.power r _ hv.1)).mp he
  have he' : (N^r) (p v) = p ((N^r) v) := commute N N p.toAddMonoidHom s.commutes r v
  rw [← he',show c i-r-1-c i=-(r:ℤ)-1 by ring] at hh
  apply (s.lower hw hc (c i+r-1) hv.1).mpr
  rw [show c i+r-1-c i=(r:ℤ)-1 by ring]
  exact reflects N r hh

theorem relative_surjective (hw : Monotone W) (hc : Monotone c) (hs : Split N W)
    (i : Fin l) (r : ℕ) (v : M) (hv : v ∈ upper W (relative N W c) i (c i-r)) :
    ∃ w ∈ upper W (relative N W c) i (c i+r),(N^r) w - v ∈ lower W (relative N W c) i (c i-r) := by
  obtain ⟨p,s⟩ := slice N W i hs hw
  have t : p v ∈ centered N (c i-r-c i) := s.extracts hw hc (c i-r) hv.2
  rw [show c i-r-c i=(r:ℤ)-2*r by omega] at t
  have hh : p v ∈ (centered N (r:ℤ)).map (N^r) := (onto N (r:ℤ) r le_rfl).ge t
  obtain ⟨x,hx,he⟩ := hh
  have e : p x ∈ centered N (c i+r-c i) := by
    rw [add_sub_cancel_left]
    exact s.maps (r:ℤ) hx
  have d : p x ∈ relative N W c (c i+r) := push N W c (c i+r) i ⟨s.into x,e⟩
  have he' : (N^r) (p x) = p ((N^r) x) := commute N N p.toAddMonoidHom s.commutes r x
  have q : (N^r) (p x) = p v := he'.trans ((congrArg p he).trans (s.fixes hv.1))
  have y : p v - v ∈ W i.castSucc := by
    rw [← neg_sub v (p v)]
    exact (W i.castSucc).neg_mem (s.equal v hv.1)
  refine ⟨p x,⟨s.into x,d⟩,?_⟩
  rw [q]
  exact (show W i.castSucc ≤ lower W (relative N W c) i (c i-r) from le_sup_left) y

theorem exists_relative (hn : IsNilpotent N) (h : Stable N W) (h₀ : W 0=⊥) (h₁ : W (Fin.last l)=⊤)
    (hw : Monotone W) (hc : Monotone c) (hs : Split N W) : Relative N W c (relative N W c) :=
  ⟨rising N W c,start _ _ _ hn,finish _ _ _ hn h₀ h₁,h,one_shift N W c h,
    relative_injective N W c h hw hc hs,relative_surjective N W c hw hc hs⟩

end rmrel

/-!
## The Lefschetz isomorphisms on the double-graded quotients
-/

section rmLefs

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {l : ℕ}
  {N : Module.End R M} (W : Fin (l+1) → Submodule R M) {c : Fin l → ℤ} (H : ℤ → Submodule R M)

def double (i : Fin l) (k : ℤ) := (upper W H i k).map (lower W H i k).mkQ

namespace Relative
variable {W H} (h : Relative N W c H)
include h

theorem power (k : ℤ) (n : ℕ) : MapsTo (N^n : Module.End R M) (H k) (H (k-2*n)) := by
  induction n with
  | zero => simp only [Nat.cast_zero,mul_zero,sub_zero]; exact fun _ hv => hv
  | succ n ih =>
    rw [pow_succ',show k-2*↑(n+1)=k-2*n-2 by omega]
    exact fun _ hv => h.move _ (ih hv)

theorem top (i : Fin l) (k : ℤ) (n : ℕ) :
    MapsTo (N^n : Module.End R M) (upper W H i k) (upper W H i (k-2*n)) :=
  fun _ hv => ⟨h.stable.power n _ hv.1,h.power _ n hv.2⟩

theorem bottom (i : Fin l) (k : ℤ) (n : ℕ) :
    lower W H i k ≤ (lower W H i (k-2*n)).comap (N^n) := by
  rw [lower,lower]
  refine sup_le (fun v hv => (show W i.castSucc ≤ W i.castSucc ⊔ _ from le_sup_left) (h.stable.power n _ hv))
    (fun v hv => (show _ ≤ W i.castSucc ⊔ H (k-2*n-1) from le_sup_right) ?_)
  rw [show k-2*(n:ℤ)-1=k-1-2*n by omega]
  exact h.power _ _ hv

variable (i : Fin l) (n : ℕ)
theorem plus : MapsTo (N^n : Module.End R M) (upper W H i (c i+n)) (upper W H i (c i-n)) := by
  rw [show c i - n = (c i + n) - 2*n by omega]
  exact h.top i _ n
theorem minus : lower W H i (c i+n) ≤ (lower W H i (c i-n)).comap (N^n) := by
  rw [show c i - n = (c i + n) - 2*n by omega]
  exact h.bottom i _ n

def arrow : double W H i (c i+n) →ₗ[R] double W H i (c i-n) :=
  ((lower W H i (c i+n)).mapQ (lower W H i (c i-n)) (N^n) (h.minus i n)).restrict (by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,h.plus i n hv,rfl⟩)

theorem bijective : Bijective (h.arrow i n) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    refine bot_unique (fun x hx => ?_)
    obtain ⟨v,hv,he⟩ := x.prop
    have eq : (lower W H i (c i-n)).mkQ ((N^n) v) = 0 := by
      have hh := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      change ((lower W H i (c i+n)).mapQ (lower W H i (c i-n)) (N^n) (h.minus i n)) x.val = 0 at hh
      rw [← he] at hh
      exact hh
    apply Subtype.ext
    change x.val = 0
    rw [← he,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact h.injective i n v hv ((Submodule.Quotient.mk_eq_zero _).mp eq)
  intro x
  obtain ⟨v,hv,he⟩ := x.prop
  obtain ⟨w,hw,eq⟩ := h.surjective i n v hv
  refine ⟨⟨(lower W H i (c i+n)).mkQ w,w,hw,rfl⟩,Subtype.ext ?_⟩
  exact ((Submodule.Quotient.eq _).mpr eq).trans he

end Relative

end rmLefs

end
end SharpPeriods.RelativeMonodromy
