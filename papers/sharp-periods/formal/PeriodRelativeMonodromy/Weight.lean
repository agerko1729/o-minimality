module

public import PeriodRelativeMonodromy.Centered

@[expose] public section

/-!
# Extracting a weight quotient using commuting projections
-/

namespace SharpPeriods.RelativeMonodromy

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## Centered filtration relative to split weights
-/

section rmflags

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {l : ℕ}
  (N : Module.End R M) (W : Fin (l+1) → Submodule R M) (c : Fin l → ℤ)

def relative (k : ℤ) := ⨆ i,W i.succ ⊓ centered N (k-c i)

theorem push (k : ℤ) (i : Fin l) : W i.succ ⊓ centered N (k-c i) ≤ relative N W c k :=
  le_iSup (fun j : Fin l => W j.succ ⊓ centered N (k-c j)) i

theorem rising : Monotone (relative N W c) :=
  fun _ _ h => iSup_mono fun _ => inf_le_inf_left _ (increasing N (sub_le_sub_right h _))

theorem start (h : IsNilpotent N) : ∃ k,relative N W c k = ⊥ := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨a,ha⟩ := (finite_range c).bddBelow
  refine ⟨a-j,bot_unique (iSup_le fun i => ?_)⟩
  have he := ha (mem_range_self i)
  rw [← low N hj]
  exact le_trans inf_le_right (increasing N (by omega))

theorem finish (h : IsNilpotent N) (h₀ : W 0=⊥) (h₁ : W (Fin.last l)=⊤) :
    ∃ k,relative N W c k=⊤ := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨a,ha⟩ := (finite_range c).bddAbove
  have hi (i : Fin (l+1)) : W i ≤ relative N W c (a+j) := by
    induction i using Fin.cases with
    | zero => rw [h₀];exact bot_le
    | succ i =>
      have he := ha (mem_range_self i)
      refine (le_inf le_rfl ?_).trans (push N W c (a+j) i)
      exact le_top.trans ((high N hj).ge.trans (increasing N (by omega)))
  exact ⟨a+j,top_unique (h₁.ge.trans (hi _))⟩

def Stable := ∀ i,MapsTo N (W i) (W i)
variable {N W}

theorem Stable.power (h : Stable N W) (j : ℕ) : Stable (N^j) W := by
  induction j with
  | zero => exact fun _ _ hv => hv
  | succ j ih => rw [pow_succ'];exact fun _ _ hv => h _ (ih _ hv)

theorem shifts (h : Stable N W) (k : ℤ) (r : ℕ) :
    (relative N W c k).map (N^r) ≤ relative N W c (k-2*r) := by
  rw [relative,Submodule.map_iSup]
  refine iSup_le fun i => le_trans ?_ (push N W c _ i)
  rintro _ ⟨v,⟨hv,he⟩,rfl⟩
  rw [show k-2*r-c i=k-c i-2*r by ring]
  exact ⟨h.power r _ hv,moves N _ _ ⟨v,he,rfl⟩⟩

variable {S L : Type} [CommRing S] [AddCommGroup L] [Module S L]
  {T : Module.End S L} {U : Fin (l+1) → Submodule S L}

theorem equivariant (f : M →+ L) (h : ∀ v,T (f v) = f (N v)) (hw : ∀ i,MapsTo f (W i) (U i)) (k : ℤ) :
    MapsTo f (relative N W c k) (relative T U c k) :=
  maps_iSup f _ _ (fun i _ hv => ⟨hw i.succ hv.1,natural N T f h (k-c i) hv.2⟩)

end rmflags

/-!
## Extracting a weight quotient using commuting projections
-/

section rmslice

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {l : ℕ}
  (N : Module.End R M) (W : Fin (l+1) → Submodule R M) (i : Fin l)

structure Slice (p : Module.End R M) : Prop where
  into : ∀ v,p v ∈ W i.succ
  low : ∀ v ∈ W i.castSucc,p v=0
  equal : ∀ v ∈ W i.succ,v-p v ∈ W i.castSucc
  commutes : ∀ v,N (p v)=p (N v)

def Split := ∀ j,∃ P,SpecializationFlags.Projects P (W j) ∧ ∀ v,N (P v)=P (N v)

theorem slice (h : Split N W) (hw : Monotone W) : ∃ p,Slice N W i p := by
  obtain ⟨P,hP,kP⟩ := h i.succ
  obtain ⟨Q,hQ,kQ⟩ := h i.castSucc
  have he : W i.castSucc ≤ W i.succ := hw (Fin.castSucc_le_succ _)
  refine ⟨P-Q.comp P,fun v => (W i.succ).sub_mem (hP.into v) (he (hQ.into _)),?_,?_,?_⟩
  · intro v hv
    change P v-Q (P v) = 0
    rw [hP.fixes v (he hv),hQ.fixes v hv,sub_self]
  · intro v hv
    change v - (P v - Q (P v)) ∈ W i.castSucc
    rw [hP.fixes v hv,sub_sub_cancel]
    exact hQ.into v
  intro v
  change N (P v - Q (P v)) = P (N v) - Q (P (N v))
  rw [map_sub,kQ,kP]

namespace Slice
variable {N W i} {p : Module.End R M} (s : Slice N W i p) {c : Fin l → ℤ}
  (hw : Monotone W) (hc : Monotone c)
include s

theorem fixes {v : M} (h : v ∈ W i.succ) : p (p v) = p v := by
  have he := s.low _ (s.equal v h)
  rw [map_sub,sub_eq_zero] at he
  exact he.symm

theorem maps (k : ℤ) : MapsTo p (centered N k) (centered N k) :=
  natural N N p.toAddMonoidHom s.commutes k

include hw hc
theorem extracts (k : ℤ) : MapsTo p (relative N W c k) (centered N (k-c i)) := by
  change relative N W c k ≤ (centered N (k-c i)).comap p
  refine iSup_le (fun j v hv => ?_)
  change p v ∈ centered N (k-c i)
  rcases lt_or_ge j i with h|h
  · rw [s.low v (hw (show j.succ ≤ i.castSucc from h) hv.1)]
    exact Submodule.zero_mem _
  exact increasing N (sub_le_sub_left (hc h) k) (s.maps _ hv.2)

theorem lower (k : ℤ) {v : M} (hv : v ∈ W i.succ) :
    v ∈ W i.castSucc ⊔ relative N W c k ↔ p v ∈ centered N (k-c i) := by
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp h
    rw [map_add,s.low _ hx,zero_add]
    exact s.extracts hw hc k hy
  intro h
  exact Submodule.mem_sup.mpr ⟨v-p v,s.equal v hv,p v,push N W c k i ⟨s.into v,h⟩,sub_add_cancel ..⟩
end Slice

end rmslice

end
end SharpPeriods.RelativeMonodromy
