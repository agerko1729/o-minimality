module

public import PeriodPureDegeneration.Polarization

@[expose] public section

/-! # The effective Hodge indices of a polarized structure -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneDepth
open Hodge Hodge.Decomposition PureDegeneration
open MixedStrictness (level)
open scoped ComplexOrder
variable {V:Type} [AddCommGroup V] [Module ℂ V] {L:Set V} {h:Full L}
  {k:ℕ} {G:ℤ→Submodule ℂ V} (A:Polarized h k G) (b:∀p:ℤ,k<p → G p=⊥)

abbrev degree (i:Fin (A.depth+1)) : ℤ := A.shift+i.val
abbrev topic (p:ℤ) := G p⊓(G (k-p)).comap A.H.conjugate

theorem piece (i:Fin (A.depth+1)) : A.H.H i=topic A (degree A i) := by
  rw [A.pieces,topic,A.real]
theorem zero {p:ℤ} (q:A.shift+A.depth<p) : G p=⊥ := by
  rw [A.steps,show level A.depth A.shift p=A.depth+1 by unfold level;omega,MixedStrictness.tail_last]

theorem range_of {p:ℤ} {x:V} (t:x∈topic A p) (s:x≠0) {z:ℤ} (m:∀j,z<j→G j=⊥) :
    k-z≤p ∧ p≤z := by
  constructor
  · by_contra! a
    have f : A.H.conjugate x∈G (k-p) := t.2
    rw [m _ (by omega)] at f
    exact s (A.H.invol.injective (f.trans (map_zero _).symm))
  by_contra! a
  exact s ((m p a).le t.1)

theorem lifts {p:ℤ} {x:V} (t:x∈topic A p) (s:x≠0) :
    ∃i:Fin (A.depth+1),degree A i=p ∧ x∈A.H.H i := by
  have a := range_of A t s (fun _ r => zero A r)
  have w := A.weight
  let i : Fin (A.depth+1) := ⟨(p-A.shift).toNat,by omega⟩
  have d : degree A i=p := by unfold degree i;dsimp;omega
  refine ⟨i,d,?_⟩
  rwa [piece,d]

include b in
theorem tail (p:ℤ) :
    G p=⨆(i:Fin (k+1)) (_:level k 0 p ≤ i.val), topic A (i.val:ℤ) := by
  rw [A.steps]
  change (⨆(i:Fin (A.depth+1)) (_:level A.depth A.shift p ≤ i.val),A.H.H i)=_
  refine le_antisymm (iSup₂_le fun i hi x hx => ?_) (iSup₂_le fun i hi x hx => ?_)
  · by_cases w:x=0
    · rw [w];exact Submodule.zero_mem _
    rw [piece] at hx
    have r := range_of A hx w b
    let j : Fin (k+1) := ⟨(degree A i).toNat,by omega⟩
    have e : (j.val:ℤ)=degree A i := by unfold j;dsimp;omega
    have t : level k 0 p ≤ j.val := by unfold degree at e;unfold level at hi ⊢;omega
    exact (le_iSup₂ (f:=fun (i:Fin (k+1)) (_:level k 0 p ≤ i.val) => topic A i.val) j t) (e.symm ▸ hx)
  by_cases w:x=0
  · rw [w];exact Submodule.zero_mem _
  obtain ⟨j,e,hj⟩ := lifts A hx w
  have t : level A.depth A.shift p≤j.val := by unfold degree at e;unfold level at hi ⊢;omega
  exact (le_iSup₂ (f:=fun (i:Fin (A.depth+1)) (_:level A.depth A.shift p ≤ i.val) => A.H.H i) j t) hj

end SharpPeriods.DeligneDepth


end

/-! ## Normalized effective decomposition with the same polarization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneDepth
open Hodge Hodge.Decomposition PureDegeneration
open MixedStrictness (level)
open scoped ComplexOrder
variable {V:Type} [AddCommGroup V] [Module ℂ V] {L:Set V} {h:Full L}
  {k:ℕ} {G:ℤ→Submodule ℂ V} (A:Polarized h k G) (b:∀p:ℤ,k<p → G p=⊥)

theorem parity : (-1:ℂ)^A.depth=(-1:ℂ)^k := by
  have w := A.weight
  rcases Nat.even_or_odd k with e|e
  · have q : Even A.depth := by
      obtain ⟨z,hz⟩ := e
      exact ⟨A.depth/2,by omega⟩
    rw [q.neg_one_pow,e.neg_one_pow]
  have q : Odd A.depth := by
    obtain ⟨z,hz⟩ := e
    exact ⟨A.depth/2,by omega⟩
  rw [q.neg_one_pow,e.neg_one_pow]

def structure_ : HodgeStructure V k where
  conjugate := A.H.conjugate
  invol := A.H.invol
  B := A.H.B
  real := A.H.real
  symmetric x y := by rw [←parity A];exact A.H.symmetric x y
  H i := topic A i.val
  spans := by
    apply top_unique
    rw [←A.H.spans]
    refine iSup_le fun i x hx => ?_
    by_cases u:x=0
    · rw [u];exact Submodule.zero_mem _
    rw [piece] at hx
    have a := range_of A hx u b
    let j : Fin (k+1) := ⟨(degree A i).toNat,by omega⟩
    apply le_iSup (fun j:Fin (k+1) => topic A j.val) j
    exact (show degree A i=(j.val:ℤ) by unfold j;dsimp;omega) ▸ hx
  conjugation i x hx := by
    have t : (i.rev.val:ℤ)=k-i.val := by simp only [Fin.val_rev];omega
    change A.H.conjugate x∈G (i.rev.val:ℤ) ∧ A.H.conjugate (A.H.conjugate x)∈G (k-i.rev.val)
    rw [t,A.H.invol,sub_sub_cancel]
    exact ⟨hx.2,hx.1⟩
  pairs i j r x hx y hy := by
    by_cases u:x=0
    · simp [u]
    by_cases v:y=0
    · simp [v]
    obtain ⟨a,ha,ha'⟩ := lifts A hx u
    obtain ⟨c,hc,hc'⟩ := lifts A hy v
    apply A.H.pairs a c _ x ha' y hc'
    intro q
    apply r
    apply Fin.ext
    have d := congrArg Fin.val q
    have w := A.weight
    unfold degree at ha hc
    simp only [Fin.val_rev] at d ⊢
    omega
  positive i x hx u := by
    obtain ⟨a,ha,ha'⟩ := lifts A hx u
    have w := A.weight
    unfold degree at ha
    rw [show 2*(i.val:ℤ)-k=2*(a.val:ℤ)-A.depth by omega]
    exact A.H.positive a x ha' u

def normalize : Polarized h k G where
  depth := k
  shift := 0
  weight := by omega
  H := structure_ A b
  real := A.real
  integral := A.integral
  steps := tail A b

structure Claims : Prop where
  normalized : ∀{V:Type} [AddCommGroup V] [Module ℂ V] {L:Set V} {h:Full L}
    {k:ℕ} {G:ℤ→Submodule ℂ V} (A:Polarized h k G), (∀p:ℤ,k<p → G p=⊥) →
    ∃ P:Polarized h k G,P.depth=k ∧ P.shift=0 ∧ P.H.B=A.H.B
theorem verified : Claims := ⟨fun A b => ⟨normalize A b,rfl,rfl,rfl⟩⟩

end SharpPeriods.DeligneDepth
