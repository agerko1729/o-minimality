module

public import PeriodDeligneMarkedFaces

@[expose] public section

/-! # Comparing a marked Čech complex with a cone of two unmarked complexes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCone
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open Cech (Index shape)
open DeligneMarkedFaces
open DeligneLine (G edge)
variable {m:ℕ}

abbrev Terms (m:ℕ) := G.Node → Block (shape m)
abbrev Edges (B:Terms m) := ∀i j,G.Edge i j → Map (B i).total (B j).total
abbrev block (B:Terms m) (f:Edges B) : Block G where
  X i := (B i).total
  map := f
  cancel i j _ := by
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun d _ => ?_
    have h : (1:G.Node)=0 := (DelignePairs.endpoints e).2.symm.trans (DelignePairs.endpoints d).1
    exact (one_ne_zero h).elim

structure Charts (A:Block (shape m)) (B:Terms m) (f:Edges B) where
  map : ∀i (j:Index m),Map (A.X (atNode i j)) ((B i).X j)
  empty : ∀i (j:Index m),¬Plain j → Subsingleton ((B i).X j).E
  main : ∀(j l:Index m) (_:Plain l) (e:Edge j l),Map.Commutes (A.map _ _ e) ((B 0).map _ _ e) (map 0 j) (map 0 l)
  mark : ∀(j l:Index m) (h:Plain l) (e:Edge j l),
    Map.Commutes (A.map _ _ (upperEdge h e)) ((B 1).map _ _ e) (map 1 j) (map 1 l)
  outer : ∀(j:Index m) (h:Plain j) (x:A.E),
    (map 1 j).f ((A.map _ _ (boundary h)).f (x j)) =
      (f 0 1 edge).f (fun l => (map 0 l).f (x l)) j

namespace Charts
variable {A:Block (shape m)} {B:Terms m} {f:Edges B} (t:Charts A B f)
def lin : A.total.E →ₗ[ℂ] (block B f).total.E where
  toFun v i j := (t.map i j).f (v (atNode (m:=m) i j))
  map_add' _ _ := funext fun i => funext fun j => map_add (t.map i j).f _ _
  map_smul' _ _ := funext fun i => funext fun j => map_smul (t.map i j).f _ _

theorem entry (x i) (j:Index m) : t.lin x i j=(t.map i j).f (x (atNode i j)) := rfl

theorem horizontal (x:A.E) (j:Index m) (hj:Plain j) :
    t.lin (A.h x) 1 j=(f 0 1 edge).f (t.lin x 0) j-(B 1).h (t.lin x 1) j := by
  change (t.map 1 j).f (A.h x (raise j))=_
  rw [A.horiz,Block.horiz]
  simp only [map_sum,map_smul]
  change ∑i,∑e,Cech.coefficient i (raise j) • (t.map 1 j).f ((A.map i (raise j) e).f (x i))=_
  rw [incidence hj]
  refine congrArg₂ (· - ·) (t.outer j hj x) ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => congrArg (_ • ·) (t.mark i j hj e _)

theorem right (x:A.E) (j:Index m) (hj:Plain j) :
    t.lin (A.d x) 1 j= -((B 1).d (t.lin x 1) j) := by
  have v : (shape m).sign (raise j)= -(shape m).sign j := by
    change (-1:ℂ)^Cech.level (raise j)= -((-1:ℂ)^Cech.level j)
    rw [raised hj,pow_succ,mul_neg_one]
  change (t.map 1 j).f (A.d x (raise j))=_
  rw [A.vert,Block.vert,v,map_smul,neg_smul]
  exact congrArg (fun a => -((shape m).sign j • a)) ((t.map 1 j).chain (x (raise j))).symm
end Charts

end SharpPeriods.DeligneCone


end

/-! ## The map on complexes and the criterion for bijectivity -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCone
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open Cech (Index shape)
open DeligneMarkedFaces
open DeligneLine (G edge)
variable {m:ℕ}

namespace Charts
variable {A:Block (shape m)} {B:Terms m} {f:Edges B} (t:Charts A B f)
theorem low (x:A.E) (j:Index m) (hj:Plain (m:=m) j) : t.lin (A.h x) 0 j=(B 0).h (t.lin x 0) j := by
  change (t.map 0 j).f (A.h x j)=_
  rw [A.horiz,Block.horiz]
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => congrArg (_ • ·) (t.main i j hj e _)
theorem left (x:A.E) (j:Index m) : t.lin (A.d x) 0 j=(B 0).d (t.lin x 0) j := by
  change (t.map 0 j).f (A.d x j)=_
  rw [A.vert,Block.vert,map_smul]
  exact congrArg (_ • ·) ((t.map 0 j).chain _).symm

def total : Map A.total (block B f).total where
  f := t.lin
  chain x := by
    change (block B f).total.d (t.lin x)=t.lin (A.d x+A.h x)
    rw [map_add]
    funext i j
    by_cases h:Plain (m:=m) j
    swap
    · exact @Subsingleton.elim _ (t.empty i j h) _ _
    fin_cases i
    · change (block B f).total.d (t.lin x) 0 j=t.lin (A.d x) 0 j+t.lin (A.h x) 0 j
      rw [DeligneLine.left,t.left,t.low x j h]
      rfl
    change (block B f).total.d (t.lin x) 1 j=t.lin (A.d x) 1 j+t.lin (A.h x) 1 j
    rw [DeligneLine.right,t.right x j h,t.horizontal x j h]
    change (f 0 1 edge).f (t.lin x 0) j - ((B 1).d (t.lin x 1) j+(B 1).h (t.lin x 1) j)=_
    abel

theorem injective (h:∀i (j:Index m),Plain (m:=m) j → Injective (t.map i j).f) : Injective t.total.f := by
  intro x y e
  funext l
  obtain ⟨⟨i,⟨j,hj⟩⟩,rfl⟩ := (match' (m:=m)).2 l
  exact h i j hj (congrFun (congrFun e i) j)

theorem surjective (h:∀i (j:Index m),Plain (m:=m) j → Surjective (t.map i j).f) : Surjective t.total.f := by
  intro x
  let e := Equiv.ofBijective _ (match' (m:=m))
  have g (u:G.Node × {j:Index m // Plain (m:=m) j}) :
      ∃v:(A.X (e u)).E,(t.map u.1 u.2.val).f v=x u.1 u.2.val := h _ _ u.2.prop _
  choose v hv using g
  let a := Equiv.piCongrLeft (fun i => (A.X i).E) e
  refine ⟨a v,funext fun i => funext fun j => ?_⟩
  by_cases w:Plain (m:=m) j
  · let u:G.Node × {j:Index m // Plain (m:=m) j} := (i,⟨j,w⟩)
    have b : a v (e u) = v u := congrFun (a.symm_apply_apply v) u
    exact (congrArg (t.map i j).f b).trans (hv u)
  exact @Subsingleton.elim _ (t.empty i j w) _ _
end Charts

end SharpPeriods.DeligneCone


end

/-! ## The degree shift from the marked term -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCone
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open Cech (Index shape)
open DeligneMarkedFaces
open DeligneLine (G edge)
variable {m:ℕ}

variable {V:ℕ→Type} [∀n,AddCommGroup (V n)] [∀n,Module ℂ (V n)]
theorem plus (a b k:ℕ) (x:∀n,V n) :
    Series.cut (a+b) (k+b) x = Series.cut a k x := by
  funext n
  change (if n+(a+b)=k+b then x n else 0)=(if n+a=k then x n else 0)
  simp only [←add_assoc,Nat.add_right_cancel_iff]
theorem before (a b k:ℕ) (e:k<b) (x:∀n,V n) : Series.cut (a+b) k x=0 := by
  funext n
  exact ite_eq_right (show n+(a+b)≠k by omega)

namespace Charts
open DeligneShift
variable {A:Block (shape m)} {B:Terms m} {f:Edges B} (t:Charts A B f)
  (P:Partition A) (Q:∀i,Partition (B i)) (R:Partition (block B f))
  (s:Shifted (fun i => (Q i).grade) R)
def Aligned :=
  ∀i (j:Index m),Plain j → ∀k x,(t.map i j).f (P.cut (atNode i j) (k+G.level i) x)=
    (Q i).cut j k ((t.map i j).f x)
def Low :=
  ∀i (j:Index m),Plain j → ∀k,k<G.level i → ∀x,P.cut (atNode i j) k x=0

include s in
theorem grade (a:t.Aligned P Q) (b:Low P) : P.grade.Preserves R.grade t.total := by
  intro k x
  funext i j
  by_cases h:Plain (m:=m) j
  swap
  · exact @Subsingleton.elim _ (t.empty i j h) _ _
  change ((DeligneDiagram.row R i).part k (t.lin x i)) j=
    (t.map i j).f (P.cut (atNode (m:=m) i j) k _)
  by_cases w:k<G.level i
  · rw [(s i).before k w,b i j h k w,map_zero,LinearMap.zero_apply];rfl
  obtain ⟨l,rfl⟩ : ∃l,k=l+G.level i := ⟨k-G.level i,by omega⟩
  rw [(s i).part]
  exact (a i j h _ _).symm
end Charts

structure Claims : Prop where
  cone : ∀{m:ℕ}{A:Block (shape m)} {B:Terms m} {f:Edges B} (t:Charts A B f),
    (∀i (j:Index m),Plain j → Bijective (t.map i j).f) → Bijective t.total.f
  degree : ∀{m:ℕ}{A:Block (shape m)} {B:Terms m} {f:Edges B} (t:Charts A B f)
    (P:Partition A) (Q:∀i,Partition (B i)) (R:Partition (block B f)),
    DeligneShift.Shifted (fun i => (Q i).grade) R → t.Aligned P Q → Charts.Low P → P.grade.Preserves R.grade t.total
theorem verified : Claims := ⟨fun t h => ⟨t.injective (fun i j w => (h i j w).1),
    t.surjective (fun i j w => (h i j w).2)⟩,@Charts.grade⟩

end SharpPeriods.DeligneCone
