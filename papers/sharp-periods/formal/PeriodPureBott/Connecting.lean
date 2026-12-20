module

public import PeriodPureBott.Diagram

@[expose] public section

/-! # The connecting class through an exact sequence with acyclic middle complex. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureBott
open Koszul

namespace Diagram
variable {J : Type} [Fintype J] {B : Cartan.Index J} {V W U : J → Type}
  [∀j,AddCommGroup (V j)] [∀j,Module ℂ (V j)] [∀j,AddCommGroup (W j)] [∀j,Module ℂ (W j)]
  [∀j,AddCommGroup (U j)] [∀j,Module ℂ (U j)] (P : Diagram B V) (Q : Diagram B W) (T : Diagram B U)
  (a : ∀j,V j →ₗ[ℂ] W j) (b : ∀j,W j →ₗ[ℂ] U j) (s : ∀j,U j →ₗ[ℂ] W j)
  (inj : ∀j,Injective (a j)) (ex : ∀j,Exact (a j) (b j)) (lift : ∀j x,b j (s j x) = x)
  (up : ∀x,line a (P.d x)=Q.d (line a x)) (down : ∀x,line b (Q.d x)=T.d (line b x))

include inj ex lift up down in
theorem connecting (h : Q.Acyclic) {n : ℕ} {z : Space U} (hz : T.Generator n z) :
    ∃v,P.Generator (n+1) v ∧ line a v = Q.d (line s z) := by
  have i := line_inj a inj
  have e : Exact (line a) (line b) := by
    intro w
    constructor
    · intro hw
      choose v hv using fun j => (ex j (w j)).mp (congrFun hw j)
      exact ⟨v,funext hv⟩
    rintro ⟨v,rfl⟩
    exact funext fun j => (ex j _).mpr ⟨v j,rfl⟩
  have zero (v) : line b (line a v)=0 := (e _).mpr ⟨v,rfl⟩
  have l (u) : line b (line s u) = u := funext fun j => lift j (u j)
  obtain ⟨v,hv⟩ := (e (Q.d (line s z))).mp (by rw [down,l,hz.closed])
  refine ⟨v,⟨?_,?_,?_,?_⟩,hv⟩
  · intro j hj
    apply inj j
    rw [map_zero]
    have t : At B W n (line s z) := fun k g =>
      (congrArg (s k) (hz.level k g)).trans (map_zero _)
    exact (congrFun hv j).trans (Q.next t j hj)
  · apply i
    rw [up,hv,Q.square,map_zero]
  · intro x hx
    obtain ⟨w,hw⟩ := h (line a x) (by rw [←up,hx,map_zero])
    obtain ⟨c,y,hc⟩ := hz.spans (line b w) (by rw [←down,hw,zero])
    obtain ⟨t,ht⟩ := (e (w - (c • line s z + Q.d (line s y)))).mp
      (by rw [map_sub,map_add,map_smul,l,down,l,hc,sub_self])
    refine ⟨c,t,i ?_⟩
    rw [map_add,map_smul,up,ht,map_sub,map_add,map_smul,Q.square,add_zero,hw,←hv]
    abel
  intro c y hc
  have f := congrArg (line a) hc
  rw [map_smul,hv,up] at f
  obtain ⟨u,hu⟩ := h (c • line s z - line a y) (by rw [map_sub,map_smul,f,sub_self])
  refine hz.free c (line b u) ?_
  rw [←down,hu,map_sub,map_smul,l,zero,sub_zero]

end Diagram
end SharpPeriods.PureBott
