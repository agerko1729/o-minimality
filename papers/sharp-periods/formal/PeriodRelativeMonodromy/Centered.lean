module

public import PeriodSpecializationFlags.Theorem
public import PeriodSpecializationPiece.Theorem

@[expose] public section

/-!
# Finite bounds and naturality for commuting additive maps
-/

namespace SharpPeriods.RelativeMonodromy

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## A weight filtration centered at zero
-/

section rmstep

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (N : Module.End R M)

def string (k : ℤ) (j : ℕ) := ((N ^ (k + 2*j + 1).toNat).ker).map (N^j)
def centered (k : ℤ) := ⨆ j,string N k j

theorem killed {k l : ℕ} (h : k ≤ l) : (N^k).ker ≤ (N^l).ker := by
  intro v hv
  change (N^l) v=0
  rw [← Nat.sub_add_cancel h,pow_add,Module.End.mul_apply,LinearMap.mem_ker.mp hv,map_zero]

theorem increasing : Monotone (centered N) :=
  fun _ _ h => iSup_mono fun _ => Submodule.map_mono (killed N (by omega))

theorem initial (k : ℤ) : (N ^ (k+1).toNat).ker ≤ centered N k := by
  intro v hv
  apply le_iSup (string N k) 0
  exact ⟨v,by simpa using hv,rfl⟩

theorem moves (k : ℤ) (r : ℕ) : (centered N k).map (N^r) ≤ centered N (k-2*r) := by
  rw [centered,Submodule.map_iSup]
  refine iSup_le fun j => le_trans ?_ (le_iSup _ (r+j))
  simp only [string,← Submodule.map_comp,← Module.End.mul_eq_comp,← pow_add]
  rw [show k-2*(r:ℤ)+2*↑(r+j)+1=k+2*j+1 by omega]

theorem onto (k : ℤ) (r : ℕ) (h : k ≤ r) : (centered N k).map (N^r) = centered N (k-2*r) := by
  refine le_antisymm (moves N k r) (iSup_le fun j => ?_)
  by_cases hj : r ≤ j
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
    refine le_trans ?_ (Submodule.map_mono (le_iSup (string N k) l))
    simp only [string,← Submodule.map_comp,← Module.End.mul_eq_comp,← pow_add]
    rw [show k-2*(r:ℤ)+2*↑(r+l)+1=k+2*l+1 by omega]
  rintro _ ⟨v,hv,rfl⟩
  rw [show (N^j) v=0 from killed N (show (k-2*r+2*j+1).toNat ≤ j by omega) hv]
  exact Submodule.zero_mem _

theorem reflects (r : ℕ) {v : M} (h : (N^r) v ∈ centered N (-(r:ℤ)-1)) :
    v ∈ centered N (r-1) := by
  rw [show -(r:ℤ)-1=(r:ℤ)-1-2*r by ring,← onto N _ r (by omega)] at h
  obtain ⟨w,hw,he⟩ := h
  have hz : v-w ∈ (N^r).ker := by rw [LinearMap.mem_ker,map_sub,he,sub_self]
  have hh : v-w ∈ centered N ((r:ℤ)-1) := initial N _ (by simpa using hz)
  simpa using (centered N _).add_mem hh hw

end rmstep

/-!
## Finite bounds and naturality for commuting additive maps
-/

section rmfun

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (N : Module.End R M)

theorem low {n : ℕ} (h : N^n=0) : centered N (-(n:ℤ)) = ⊥ := by
  refine bot_unique (iSup_le (fun j => ?_))
  rintro _ ⟨v,hv,rfl⟩
  by_cases he : n ≤ j
  · rw [pow_eq_zero_of_le he h,LinearMap.zero_apply]
    exact Submodule.zero_mem _
  exact killed N (show (-(n:ℤ)+2*j+1).toNat ≤ j by omega) hv

theorem high {n : ℕ} (h : N^n=0) : centered N ((n:ℤ)-1) = ⊤ := by
  have hh := initial N ((n:ℤ)-1)
  simp only [sub_add_cancel,Int.toNat_natCast,h,LinearMap.ker_zero] at hh
  exact top_unique hh

variable {S L : Type} [CommRing S] [AddCommGroup L] [Module S L]
  (T : Module.End S L) (f : M →+ L) (h : ∀ v,T (f v)=f (N v))

include h in
theorem commute (j : ℕ) (v : M) : (T^j) (f v) = f ((N^j) v) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih,h]

theorem maps_iSup {I : Type} (A : I → Submodule R M) (B : I → Submodule S L)
    (he : ∀ i,MapsTo f (A i) (B i)) : MapsTo f (↑(⨆ i,A i)) (↑(⨆ i,B i)) := by
  intro v hv
  refine Submodule.iSup_induction A (motive := fun w => f w ∈ ⨆ i,B i) hv
    (fun i _ hw => le_iSup B i (he i hw)) (by rw [map_zero];exact Submodule.zero_mem _) ?_
  intro x y hx hy
  rw [map_add]
  exact Submodule.add_mem _ hx hy

include h in
theorem natural (k : ℤ) : MapsTo f (centered N k) (centered T k) := by
  apply maps_iSup
  rintro i _ ⟨v,hv,rfl⟩
  refine ⟨f v,?_,commute N T f h i v⟩
  change (T^_) (f v) = 0
  rw [commute N T f h,LinearMap.mem_ker.mp hv,map_zero]

end rmfun

end
end SharpPeriods.RelativeMonodromy
