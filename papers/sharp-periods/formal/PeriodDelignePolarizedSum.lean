module

public import PeriodDeligneMixedProduct

@[expose] public section

/-! # Splitting bounded and opposed pure filtrations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePolarizedSum
open Hodge Hodge.Decomposition RationalHodge
open MixedStrictness (level)
open PureDegeneration (Polarized)
open scoped ComplexOrder
variable {V : Type} [AddCommGroup V] [Module ℂ V] {L:Set V} {v:Full L}
   {k:ℕ} {F:ℤ→Submodule ℂ V}
abbrev piece (v:Full L) (k:ℕ) (F:ℤ→Submodule ℂ V) (i:Fin (k+1)) :=
  F i.val ⊓ (F (k-i.val)).comap (conjugate v)
structure Ready (v:Full L) (k:ℕ) (F:ℤ→Submodule ℂ V) : Prop where
  opposed : ∀p,IsCompl (F p) ((F (k+1-p)).comap (conjugate v))
  anti : Antitone F
  top : F 0=⊤
  bot : F (k+1)=⊥

namespace Ready
variable (s:Ready v k F)
include s
theorem split (i:Fin (k+1)) : F i.val≤piece v k F i⊔F (i.val+1) := by
  intro x hx
  have d := (s.opposed (i.val+1)).sup_eq_top
  rw [show (k:ℤ)+1-(i.val+1)=k-i.val by omega,sup_comm] at d
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (show x∈_ from d.symm ▸ Submodule.mem_top)
  exact Submodule.mem_sup.mpr ⟨y,⟨by simpa using (F i.val).sub_mem hx (s.anti (by omega) hz),hy⟩,z,hz,rfl⟩

theorem tail (j:ℕ) (h:j≤k+1) : F j=⨆(i:Fin (k+1)) (_:j ≤ i.val),piece v k F i := by
  apply le_antisymm
  · induction h using Nat.decreasingInduction with
    | self => rw [Nat.cast_add,Nat.cast_one,s.bot];exact bot_le
    | of_succ j h ih =>
      let i : Fin (k+1) := ⟨j,h⟩
      rw [Nat.cast_add,Nat.cast_one] at ih
      refine (s.split i).trans (sup_le (le_iSup₂ (f:=fun t (_:j≤t.val) => piece v k F t) i le_rfl)
        (ih.trans (iSup_le fun t => iSup_le fun w => ?_)))
      exact le_iSup₂ (f:=fun t (_:j≤t.val) => piece v k F t) t (by omega)
  exact iSup_le fun i => iSup_le fun r => inf_le_left.trans (s.anti (by omega))

theorem steps (p:ℤ) : F p=⨆(i:Fin (k+1)) (_:level k 0 p ≤ i.val),piece v k F i := by
  rw [←s.tail (level k 0 p) (by unfold level;omega)]
  by_cases z:p<0
  · rw [show level k 0 p=0 by unfold level;omega,Nat.cast_zero,s.top]
    exact top_unique (s.top.ge.trans (s.anti z.le))
  by_cases b:k+1<p
  · rw [show level k 0 p=k+1 by unfold level;omega,Nat.cast_add,Nat.cast_one,s.bot]
    exact bot_unique ((s.anti b.le).trans_eq s.bot)
  congr 1;unfold level;omega

theorem spans : ⨆i,piece v k F i=⊤ := by
  have h:=s.tail 0 (by omega)
  rw [Nat.cast_zero,s.top] at h
  simpa using h.symm
end Ready

end SharpPeriods.DelignePolarizedSum


end

/-! ## A jointly faithful set of integral polarizations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePolarizedSum
open Hodge Hodge.Decomposition RationalHodge
open MixedStrictness (level)
open PureDegeneration (Polarized)
open scoped ComplexOrder
variable {V : Type} [AddCommGroup V] [Module ℂ V] {L:Set V} {v:Full L}
   {k:ℕ} {F:ℤ→Submodule ℂ V}
variable {ι:Type} {T:ι→Type} [∀i,AddCommGroup (T i)] [∀i,Module ℂ (T i)] [Fintype ι]
  (s:Ready v k F) (H:∀i,HodgeStructure (T i) k) (f:∀i,V→ₗ[ℂ]T i)

structure Preserves : Prop where
  faith : ∀x,(∀i,f i x=0) → x=0
  graded : ∀j i,piece v k F j≤((H i).H j).comap (f i)
  real : ∀i x,(H i).conjugate (f i x)=f i (conjugate v x)
  integers : ∀i x,x∈L → ∀y,y∈L → (H i).B (f i x) (f i y)∈ZC
def form := ∑i,LinearMap.BilinForm.comp (H i).B (f i) (f i)
theorem pairing (x y:V) : form H f x y=∑i,(H i).B (f i x) (f i y) := by
  rw [form,LinearMap.sum_apply,LinearMap.sum_apply]
  rfl

variable {H f} (q:Preserves H f (v:=v) (F:=F))
def build : HodgeStructure V k where
  conjugate := conjugate v
  invol := involution v
  B := form H f
  H := piece v k F
  spans := s.spans
  real x y := by
    rw [pairing,pairing,star_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [←q.real,←q.real,(H i).real]
  symmetric x y := by
    rw [pairing,pairing,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (H i).symmetric _ _
  conjugation i x hx := by
    have t : (i.rev.val:ℤ)=k-i.val := by simp only [Fin.val_rev];omega
    change conjugate v x∈F (i.rev.val:ℤ) ∧ conjugate v (conjugate v x)∈F (k-i.rev.val)
    rw [t,involution,sub_sub_cancel]
    exact ⟨hx.2,hx.1⟩
  pairs j b h x hx y hy := by
    rw [pairing]
    exact Finset.sum_eq_zero (fun i _ => (H i).pairs j b h _ (q.graded j i hx) _ (q.graded b i hy))
  positive j x hx h := by
    rw [pairing,Finset.mul_sum]
    have r (i:ι) (u:f i x≠0) :
        0<Complex.I^(2*(j.val:ℤ)-k)*(H i).B (f i x) (f i (conjugate v x)) := by
      rw [←q.real];exact (H i).positive _ _ (q.graded j i hx) u
    refine Finset.sum_pos' (fun i _ => ?_) ?_
    · by_cases e:f i x=0
      · simp [e]
      exact (r i e).le
    have : ¬∀i,f i x=0 := mt (q.faith x) h
    obtain ⟨i,hi⟩ := not_forall.mp this
    exact ⟨i,Finset.mem_univ _,r i hi⟩

end SharpPeriods.DelignePolarizedSum


end

/-! ## Polarizability under a jointly faithful integral comparison -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePolarizedSum
open Hodge Hodge.Decomposition RationalHodge
open MixedStrictness (level)
open PureDegeneration (Polarized)
open scoped ComplexOrder
variable {V : Type} [AddCommGroup V] [Module ℂ V] {L:Set V} {v:Full L}
   {k:ℕ} {F:ℤ→Submodule ℂ V}
variable {ι:Type} {T:ι→Type} [∀i,AddCommGroup (T i)] [∀i,Module ℂ (T i)] [Fintype ι]
  (s:Ready v k F) (H:∀i,HodgeStructure (T i) k) (f:∀i,V→ₗ[ℂ]T i)

variable {H f} (q:Preserves H f (v:=v) (F:=F))
def result : Polarized v k F where
  depth := k
  shift := 0
  weight := by omega
  H := build s q
  real := rfl
  integral x hx y hy := by
    change form H f x y∈ZC
    rw [pairing]
    exact ZC.sum_mem fun i _ => q.integers i x hx y hy
  steps p := s.steps p

structure Claims : Prop where
  polarized : ∀(V ι:Type) [AddCommGroup V] [Module ℂ V] [Fintype ι] (T:ι→Type)
    [∀i,AddCommGroup (T i)] [∀i,Module ℂ (T i)]
    (L:Set V) (v:Full L) (k:ℕ) (F:ℤ→Submodule ℂ V) (_:Ready v k F)
    (H:∀i,HodgeStructure (T i) k) (f:∀i,V→ₗ[ℂ]T i) (_:Preserves H f (v:=v) (F:=F)),
      ∃D:Polarized v k F,D.depth=k ∧ D.shift=0 ∧ ∀x y,D.H.B x y=∑i,(H i).B (f i x) (f i y)
theorem verified : Claims := ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ a H f b => ⟨result a b,rfl,rfl,pairing H f⟩⟩

end SharpPeriods.DelignePolarizedSum
