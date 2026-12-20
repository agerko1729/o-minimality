module

public import PeriodPrimitiveQuotient.Real

@[expose] public section

/-!
# The Hodge steps on the quotient are exactly the tails of the primitive types
-/

noncomputable section

namespace SharpPeriods.PrimitiveQuotient

open Function Set Module
open Hodge.Decomposition (HodgeStructure)
open DeligneGeometry (Mixed)
open RationalHodge (conjugate fractions Rational grade graded low)
open MixedSubobjects (ofMixed)
open KashiwaraPrimitive (types cut)
open scoped Classical ComplexOrder
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (Z : Mixed L)
  (K D : Submodule ℂ V) (w : ℤ) (a : ℤ) (n : ℕ)
local notation "R" => grade D K
local notation "π₀" => Submodule.mkQ (low D K)
local notation "H" => ofMixed Z


def tail (p : ℤ) := ⨆ (i : Fin (n+1)) (_ : p≤a+i.val),part Z K D w a n i
def induced (p : ℤ) := ((Z.F p).comap K.subtype).map π₀

theorem killed (x : K) : π₀ x=0 ↔ x.val∈D := Submodule.Quotient.mk_eq_zero _

variable {Z K D w a n}
namespace Shape
variable (t : Shape Z K D w a n)
include t
theorem to_type {p q : ℤ} (b : p≤q) {x : K} (v : x.val∈types H K D w q) :
    π₀ x∈tail Z K D w a n p := by
  by_cases e : x.val∈D
  · rw [(killed _ _ x).mpr e];exact Submodule.zero_mem _
  obtain ⟨f,g⟩ := t.bounds q _ v e
  let i : Fin (n+1) := ⟨(q-a).toNat,by omega⟩
  have l : a+i.val=q := by dsimp [i];omega
  apply (le_iSup₂ (f:=fun (j : Fin (n+1)) (_ : p≤a+j.val) => part Z K D w a n j) i (l.symm ▸ b))
  exact ⟨x,by change x.val∈types H K D w (a+i.val);rwa [l],rfl⟩

theorem cut_induced {x : K} {p : ℤ} (e : x.val∈cut H K D false p) :
    π₀ x∈induced Z K D p := by
  obtain ⟨b,⟨f,g⟩,c,h,y⟩ := Submodule.mem_sup.mp e
  refine ⟨⟨b,g⟩,f,?_⟩
  have m : x=(⟨b,g⟩:K)+⟨c,t.includes h⟩ := Subtype.ext y.symm
  rw [m,map_add,(killed _ _ ⟨c,t.includes h⟩).mpr h,add_zero]

theorem filtration (p : ℤ) : tail Z K D w a n p = induced Z K D p := by
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun q => ?_
    rintro _ ⟨x,hx,rfl⟩
    exact t.cut_induced (KashiwaraPrimitive.cut_down false q hx.1)
  obtain ⟨b,e⟩ := Z.ends.2
  have end' (m : ℤ) (q : b≤m) (x : K) (u : x.val∈cut H K D false m) :
      π₀ x∈tail Z K D w a n p := by
    have l : Z.F m=⊥ := bot_unique ((Z.down q).trans_eq e)
    change x.val∈Z.F m⊓K⊔D at u
    rw [l,bot_inf_eq,bot_sup_eq] at u
    rw [(killed _ _ _).mpr u]
    exact Submodule.zero_mem _
  have all (m : ℤ) (hm : p≤m) (x : K) (u : x.val∈cut H K D false m) :
      π₀ x∈tail Z K D w a n p := by
    induction m using Int.inductionOn' (b:=b) generalizing x with
    | zero => exact end' _ le_rfl x u
    | succ j k _ => exact end' _ (by omega) x u
    | pred j _ ih =>
      obtain ⟨z,t',y,v,r⟩ := Submodule.mem_sup.mp (KashiwaraPrimitive.step t.sub t.layer t.below _ u)
      rw [sub_add_cancel] at t'
      have d' : z∈K := (sup_le inf_le_right t.includes : cut H K D false j≤K) t'
      have h' : y∈K := KashiwaraPrimitive.contained t.includes _ v
      rw [show x=(⟨z,d'⟩:K)+⟨y,h'⟩ from Subtype.ext r.symm,map_add]
      exact Submodule.add_mem _ (ih (by omega) _ t') (t.to_type hm v)
  rintro _ ⟨x,u,rfl⟩
  exact all _ le_rfl x (Submodule.mem_sup_left ⟨u,x.prop⟩)

theorem spans : (⨆ i,part Z K D w a n i)=⊤ := by
  obtain ⟨p,r⟩ := Z.ends.1
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := (low D K).mkQ_surjective y
  have b : π₀ x∈tail Z K D w a n p := by
    rw [t.filtration,induced,r]
    exact ⟨_,Submodule.mem_top,rfl⟩
  exact (show tail Z K D w a n p ≤ _ from iSup_mono fun _ => iSup_le fun _ => le_rfl) b
end Shape


end SharpPeriods.PrimitiveQuotient
