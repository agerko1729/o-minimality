module

public import PeriodRelativeMonodromy.Relative

@[expose] public section

/-!
# Uniqueness of the relative monodromy filtration
-/

namespace SharpPeriods.RelativeMonodromy

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## Injectivity through several weights
-/

section rmhigh

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {l : ℕ}
  {N : Module.End R M} {W : Fin (l+1) → Submodule R M} {c : Fin l → ℤ} {H : ℤ → Submodule R M}
namespace Relative
variable (h : Relative N W c H)
include h
theorem reflect (h₀ : W 0 = ⊥) (k : ℤ) (r : ℕ) (j : Fin (l+1))
    (hc : ∀ i : Fin l, i.succ ≤ j → c i+r ≤ k) {v : M} (hw : v ∈ W j) (hv : v ∈ H k)
    (he : (N^r) v ∈ H (k-2*r-1)) : v ∈ H (k-1) := by
  induction j using Fin.induction generalizing v with
  | zero =>
    rw [h₀,Submodule.mem_bot] at hw
    rw [hw];exact Submodule.zero_mem _
  | succ i ih =>
    have hi := hc i le_rfl
    let s := (k-c i).toNat
    have ht : c i + (s:ℤ) = k := by unfold s;omega
    have hs : r ≤ s := by omega
    have hn : (N^s) v ∈ H (c i - s - 1) := by
      have hz := h.power _ (s-r) he
      rw [← Module.End.mul_apply,← pow_add,Nat.sub_add_cancel hs,
        show k-2*r-1-2*↑(s-r)=c i-s-1 by omega] at hz
      exact hz
    have eq : v ∈ lower W H i k := by
      rw [← ht]
      exact h.injective i s v (by rw [ht];exact ⟨hw,hv⟩) ((show H _ ≤ lower W H i _ from le_sup_right) hn)
    obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp eq
    have ex : x=v-y := eq_sub_of_add_eq e
    have hxy : x ∈ H k := ex.symm ▸ (H k).sub_mem hv (h.monotone (by omega) hy)
    have hn' : (N^r) x ∈ H (k-2*r-1) := by
      rw [ex,map_sub]
      refine (H _).sub_mem he ?_
      rw [show k-2*(r:ℤ)-1=k-1-2*r by omega]
      exact h.power _ _ hy
    rw [← e]
    exact (H _).add_mem (ih (fun a ha => hc a (ha.trans (Fin.castSucc_le_succ i))) hx hxy hn') hy
end Relative

end rmhigh

/-!
## Improving a filtered bound on the lower degrees
-/

section rmshift

variable {R S M L : Type} [CommRing R] [AddCommGroup M] [Module R M] [CommRing S]
  [AddCommGroup L] [Module S L] {l : ℕ} {N : Module.End R M} {T : Module.End S L}
  {W : Fin (l+1) → Submodule R M} {Y : Fin (l+1) → Submodule S L} {c : Fin l → ℤ}
  {H : ℤ → Submodule R M} {G : ℤ → Submodule S L}
  (h : Relative N W c H) (g : Relative T Y c G) (f : M →+ L)
variable (H G)
def Shift (d : ℤ) := ∀ k,MapsTo f (H k) (G (k+d))
variable (W)
def Bound (d : ℤ) (j : Fin (l+1)) (k : ℤ) := MapsTo f (↑(W j ⊓ H k)) (G (k+d-1))
variable {H G W} {d : ℤ} (u : Shift H G f d) (i : Fin l) (r : ∀ k,Bound W H G f d i.castSucc k)

include h u r in
theorem error_term {k : ℤ} {v : M} (hv : v ∈ H k) (he : v ∈ lower W H i k) :
    f v ∈ G (k+d-1) := by
  obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp he
  have t : x ∈ H k := (eq_sub_of_add_eq e).symm ▸ (H k).sub_mem hv (h.monotone (by omega) hy)
  rw [← e,map_add]
  refine (G _).add_mem (r k ⟨hx,t⟩) ?_
  rw [show k+d-1=k-1+d by omega]
  exact u _ hy

variable (e : ∀ v,T (f v)=f (N v)) (k : ℤ)
  (b : ∀ a, k < a → Bound W H G f d i.succ a)
include h g u r e b
theorem below (hl : k < c i) : Bound W H G f d i.succ k := by
  intro v hv
  let n := (c i-k).toNat
  have ht : c i-(n:ℤ)=k := by unfold n;omega
  have hh : v ∈ upper W H i (c i-n) := by rw [ht];exact hv
  obtain ⟨w,hw,hx⟩ := h.surjective i n v hh
  have hp := h.plus i n hw
  rw [ht] at hx hp
  have he := error_term h f u i r ((H k).sub_mem hp.2 hv.2) hx
  have hq : f ((N^n) w) ∈ G (k+d-1) := by
    rw [← commute N T f e,show k+d-1=c i+n+d-1-2*n by omega]
    exact g.power _ _ (b _ (by omega) hw)
  change f v ∈ G (k+d-1)
  simpa only [map_sub,sub_sub_cancel] using (G _).sub_mem hq he

end rmshift

/-!
## Primitive decomposition modulo the preceding weight and filtration degree
-/

section rmprim

variable {R S M L : Type} [CommRing R] [AddCommGroup M] [Module R M] [CommRing S]
  [AddCommGroup L] [Module S L] {l : ℕ} {N : Module.End R M} {T : Module.End S L}
  {W : Fin (l+1) → Submodule R M} {Y : Fin (l+1) → Submodule S L} {c : Fin l → ℤ}
  {H : ℤ → Submodule R M} {G : ℤ → Submodule S L}
  (h : Relative N W c H) (g : Relative T Y c G) (f : M →+ L)
variable {d : ℤ} (u : Shift H G f d) (i : Fin l) (r : ∀ k,Bound W H G f d i.castSucc k)
  (e : ∀ v,T (f v)=f (N v)) (k : ℤ) (b : ∀ a, k < a → Bound W H G f d i.succ a)

include h in
theorem primitive (n : ℕ) (hk : k+1 = c i+n) (v : M) (hv : v ∈ upper W H i k) :
    ∃ w ∈ upper W H i (k+2),(N^n) (v-N w) ∈ lower W H i (k-2*n) := by
  have hh := h.top i k n hv
  rw [show k-2*(n:ℤ)=c i-↑(n+1) by omega] at hh
  obtain ⟨w,hw,he⟩ := h.surjective i (n+1) _ hh
  rw [show c i+↑(n+1)=k+2 by omega] at hw
  rw [show c i-↑(n+1)=k-2*n by omega,pow_succ,Module.End.mul_apply] at he
  refine ⟨w,hw,?_⟩
  rw [map_sub,← neg_sub ((N^n) (N w))]
  exact (lower _ _ _ _).neg_mem he

include h g u r e b
theorem above (hl : c i ≤ k) (hd : 0 < d) (hy : Y 0=⊥) (hc : Monotone c)
    (he : MapsTo f (W i.succ) (Y i.succ)) : Bound W H G f d i.succ k := by
  intro v hv
  change f v ∈ G (k+d-1)
  let n := (k-c i+1).toNat
  have hn : k+1 = c i+(n:ℤ) := by unfold n;omega
  obtain ⟨w,hw,hw'⟩ := primitive h i k n hn v hv
  have hp : N w ∈ upper W H i k := by
    refine ⟨h.stable _ hw.1,?_⟩
    simpa only [add_sub_cancel_right] using h.move _ hw.2
  let x := v-N w
  have hx : x ∈ upper W H i k := (upper _ _ _ _).sub_mem hv hp
  have hz : (T^n) (f x) ∈ G (k+d-2*n-1) := by
    rw [commute N T f e,show k+d-2*n-1=(k-2*n)+d-1 by omega]
    exact error_term h f u i r (h.power _ n hx.2) hw'
  have he' : f x ∈ G (k+d-1) := by
    refine g.reflect hy (k+d) n i.succ (fun j hj => ?_) (he hx.1) (u k hx.2) hz
    have hj' := hc (show j ≤ i from Fin.succ_le_succ_iff.mp hj)
    omega
  have ht : f (N w) ∈ G (k+d-1) := by
    rw [← e,show k+d-1=(k+2+d-1)-2 by omega]
    exact g.move _ (b (k+2) (by omega) hw)
  simpa only [x,map_sub,sub_add_cancel] using (G _).add_mem he' ht

end rmprim

/-!
## Finite filtrations reduce the shift to zero
-/

section rmbound

variable {R S M L : Type} [CommRing R] [AddCommGroup M] [Module R M] [CommRing S]
  [AddCommGroup L] [Module S L] {l : ℕ} {N : Module.End R M} {T : Module.End S L}
  {W : Fin (l+1) → Submodule R M} {Y : Fin (l+1) → Submodule S L} {c : Fin l → ℤ}
  {H : ℤ → Submodule R M} {G : ℤ → Submodule S L}
  (h : Relative N W c H) (g : Relative T Y c G) (f : M →+ L)
variable (e : ∀ v,T (f v)=f (N v)) (he : ∀ i,MapsTo f (W i) (Y i))
  (hw : W 0=⊥) (hw' : W (Fin.last l)=⊤) (hy : Y 0=⊥) (hc : Monotone c)
include h g e he hw hw' hy hc

theorem improve {d : ℤ} (hd : 0 < d) (u : Shift H G f d) : Shift H G f (d-1) := by
  obtain ⟨a,ha⟩ := g.last
  have hb : ∀ j k,Bound W H G f d j k := by
    intro j
    induction j using Fin.induction with
    | zero =>
      intro k v hv
      have hz : v = 0 := by have hh := hv.1;rw [hw] at hh;exact hh
      rw [hz,map_zero]
      exact Submodule.zero_mem _
    | succ i ih =>
      have step (n : ℕ) (k : ℤ) (hk : (a-k).toNat = n) : Bound W H G f d i.succ k := by
        induction n using Nat.strong_induction_on generalizing k with
        | h n high =>
          by_cases h' : a ≤ k
          · exact fun _ _ => g.monotone (show a ≤ k+d-1 by omega) (by rw [ha];exact Submodule.mem_top)
          have b (t : ℤ) (ht : k < t) : Bound W H G f d i.succ t :=
            high (a-t).toNat (by omega) t rfl
          rcases lt_or_ge k (c i) with hh|hh
          · exact below h g f u i ih e k b hh
          exact above h g f u i ih e k b hh hd hy hc (he _)
      exact fun k => step _ k rfl
  intro k v hv
  rw [← add_sub_assoc]
  exact hb (Fin.last l) k ⟨by rw [hw'];exact Submodule.mem_top,hv⟩

theorem functorial (k : ℤ) : MapsTo f (H k) (G k) := by
  have reduce (n : ℕ) (hn : Shift H G f n) : Shift H G f 0 := by
    induction n with
    | zero => exact hn
    | succ n ih =>
      apply ih
      simpa only [Nat.cast_succ,add_sub_cancel_right] using improve h g f e he hw hw' hy hc (by omega) hn
  obtain ⟨a,ha⟩ := h.first
  obtain ⟨b,hb⟩ := g.last
  let n := (b-a).toNat
  have hi : Shift H G f n := by
    intro j v hv
    rcases le_total j a with hj|hj
    · have hz : v = 0 := (ha.le.trans le_rfl) (h.monotone hj hv)
      rw [hz,map_zero]
      exact Submodule.zero_mem _
    exact g.monotone (show b ≤ j+n by unfold n;omega) (by rw [hb];exact Submodule.mem_top)
  simpa only [add_zero] using reduce n hi k

end rmbound

/-!
## Uniqueness of the relative monodromy filtration
-/

section rmuniq

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {l : ℕ}
  {N : Module.End R M} {W : Fin (l+1) → Submodule R M} {c : Fin l → ℤ} {H G : ℤ → Submodule R M}

theorem unique (h : Relative N W c H) (g : Relative N W c G)
    (hw : W 0=⊥) (hw' : W (Fin.last l)=⊤) (hc : Monotone c) : H = G :=
  funext fun k => le_antisymm
    (functorial h g (AddMonoidHom.id M) (fun _ => rfl) (fun _ _ hv => hv) hw hw' hw hc k)
    (functorial g h (AddMonoidHom.id M) (fun _ => rfl) (fun _ _ hv => hv) hw hw' hw hc k)

theorem exists_unique (hn : IsNilpotent N) (h : Stable N W) (h₀ : W 0=⊥) (h₁ : W (Fin.last l)=⊤)
    (hw : Monotone W) (hc : Monotone c) (hs : Split N W) : ∃! H,Relative N W c H := by
  have e := exists_relative N W c hn h h₀ h₁ hw hc hs
  exact ⟨relative N W c,e,fun _ g => unique g e h₀ h₁ hc⟩

end rmuniq

end
end SharpPeriods.RelativeMonodromy
