module

public import PeriodRelativeMonodromy.Theorem

@[expose] public section

/-!
# Relative monodromy with both filtrations indexed by the integers
-/

noncomputable section

namespace SharpPeriods.KashiwaraGlue

open Set Function Module
open scoped Classical
set_option autoImplicit false

variable {R V E : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup E] [Module R E]



abbrev Flag (R V : Type) [CommRing R] [AddCommGroup V] [Module R V] := ℤ → Submodule R V

structure Bounded (W : Flag R V) : Prop where
  mono : Monotone W
  first : ∃ i,W i=⊥
  last : ∃ i,W i=⊤

def Moves (f : V →ₗ[R] E) (W : Flag R V) (M : Flag R E) (t : ℤ) :=
  ∀ k,MapsTo f (W k) (M (k+t))

structure Relative (N : End R V) (W M : Flag R V) : Prop where
  weights : Bounded W
  relative : Bounded M
  stable : ∀ k,MapsTo N (W k) (W k)
  move : ∀ k,MapsTo N (M k) (M (k-2))
  injective : ∀ (k : ℤ) (j : ℕ) (v : V),v∈W k⊓M (k+j) →
    (N^j) v∈W (k-1) ⊔ M (k-j-1) → v∈W (k-1) ⊔ M (k+j-1)
  surjective : ∀ (k : ℤ) (j : ℕ) (v : V),v∈W k⊓M (k-j) →
    ∃ x∈W k⊓M (k+j),(N^j) x-v∈W (k-1) ⊔ M (k-j-1)

theorem move_power {N : End R V} {M : Flag R V} (h : ∀ k,MapsTo N (M k) (M (k-2)))
    (j : ℕ) {k : ℤ} {v : V} (u : v∈M k) : (N^j) v∈M (k-2*j) := by
  induction j with
  | zero => simpa
  | succ j p =>
    rw [pow_succ',End.mul_apply,show k-2*(↑(j+1):ℤ)=k-2*j-2 by omega]
    exact h _ p

theorem stable_power {N : End R V} {A : Submodule R V} (h : MapsTo N A A)
    (j : ℕ) {v : V} (u : v∈A) : (N^j) v∈A := by
  induction j with
  | zero => simpa
  | succ j p => rw [pow_succ',End.mul_apply];exact h p

theorem power_add (N : End R V) (r j : ℕ) (v : V) : (N^r) ((N^j) v)=(N^(r+j)) v := by
  rw [pow_add,End.mul_apply]

theorem represent {X Y A : Submodule R V} (s : X≤Y) {v : V} (p : v∈Y) (q : v∈X⊔A) :
    ∃ x∈Y⊓A,v-x∈X := by
  obtain ⟨x,hx,a,ha,rfl⟩ := Submodule.mem_sup.mp q
  exact ⟨a,⟨by simpa using Y.sub_mem p (s hx),ha⟩,by simpa⟩

theorem by_sub {X A : Submodule R V} {v x : V} (h : v-x∈X) (y : x∈A) : v∈X⊔A := by
  simpa using Submodule.add_mem_sup h y


end SharpPeriods.KashiwaraGlue
