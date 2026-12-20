module

public import PeriodPureBott.Constants

@[expose] public section

/-! # Generators supported exactly in the diagonal bidegrees of projective space. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureBott
open Koszul

namespace Diagram
variable {J : Type} [Fintype J] {B : Cartan.Index J} {V W : J → Type}
  [∀j,AddCommGroup (V j)] [∀j,Module ℂ (V j)] [∀j,AddCommGroup (W j)] [∀j,Module ℂ (W j)]
  (P : Diagram B V) (Q : Diagram B W)
  (a : ∀j,V j →ₗ[ℂ] W j)

theorem transfer (iso : ∀j,Bijective (a j)) (up : ∀x,line a (P.d x)=Q.d (line a x))
    {n : ℕ} {z : Space W} (hz : Q.Generator n z) : ∃x,P.Generator n x ∧ line a x = z := by
  have i := line_inj a (fun j => (iso j).1)
  have s := line_surj a (fun j => (iso j).2)
  obtain ⟨v,hv⟩ := s z
  refine ⟨v,⟨?_,?_,?_,?_⟩,hv⟩
  · intro j h
    exact (iso j).1 ((congrFun hv j).trans ((hz.level j h).trans (map_zero _).symm))
  · apply i
    rw [up,hv,hz.closed,map_zero]
  · intro x hx
    obtain ⟨c,y,hy⟩ := hz.spans (line a x) (by rw [←up,hx,map_zero])
    obtain ⟨u,rfl⟩ := s y
    exact ⟨c,u,i (by rw [map_add,map_smul,hv,up,hy])⟩
  intro c y hy
  exact hz.free c (line a y) (by rw [←hv,←map_smul,hy,up])
end Diagram

open PureEuler PureTwists PureBott.Diagram
variable {ι : Type} [LinearOrder ι] [Fintype ι] {S T U' : Face ι} (n : ℕ)
attribute [local instance] addV modV addY modY addZ modZ

def empty (ι : Type) : Term ι 0 := ⟨∅,Finset.card_empty⟩

local instance (ι : Type) : Unique (Term ι 0) :=
  ⟨⟨empty ι⟩,fun t => Subtype.ext (Finset.card_eq_zero.mp t.prop)⟩

def initial (S : Face ι) : Z 0 S →ₗ[ℂ] V 0 S :=
  (coeff 0 (empty ι) S).comp (upper S 0)

theorem bij_initial (S : Face ι) : Bijective (initial S) :=
  (((LinearEquiv.funUnique (Term ι 0) ℂ (V 0 S)).bijective).comp (frame 0 S).bijective).comp (bij S)

theorem base [Nonempty ι] : ∃v,(forms (ι:=ι) 0).Generator 0 v ∧ line initial v = constant := by
  refine (forms 0).transfer (twists 0) initial bij_initial ?_ scalar
  refine (forms (ι:=ι) 0).commute (twists 0) _ (fun {i j} h x => ?_)
  let b : i≤j := h
  exact (congrArg (coeff 0 (empty ι) j) (up b 0 x).symm).trans (natural 0 _ b _)

def sectionMap (S : Face ι) := lift S n (pivot S) (pivot_mem S)

theorem connect {z : Space (Z (ι:=ι) n)} (hz : (forms n).Generator n z)
    (h : n+1 < Fintype.card ι) :
    ∃v,(forms (ι:=ι) (n+1)).Generator (n+1) v ∧
      line (fun j : Face ι => upper j (n+1)) v = (middle (ι:=ι) (n+1)).d (line (sectionMap (ι:=ι) n) z) := by
  let A := forms (ι:=ι) (n+1)
  let C := forms (ι:=ι) n
  let B := middle (ι:=ι) (n+1)
  refine A.connecting B C (fun j : Face ι => upper j (n+1)) (fun j => lower j n) (sectionMap (ι:=ι) n)
    (fun j => inj j _) (fun j => sequence j n) (fun j => lift_at j n _ _) ?_ ?_
    (acyclic (n+1) (by omega) h) hz
  · exact A.commute B _ (fun t x => (up t (n+1) x).symm)
  exact B.commute C _ (fun t x => down t n x)

theorem generator (h : n<Fintype.card ι) : ∃v,(forms (ι:=ι) n).Generator n v := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  induction n with
  | zero => exact base.imp fun _ t => t.1
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih (by omega)
    exact (connect n hz h).imp fun _ t => t.1
end SharpPeriods.PureBott
