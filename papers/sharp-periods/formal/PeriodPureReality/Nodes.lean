module

public import PeriodPureReality.Cochains

@[expose] public section

/-! # Endpoint and overlap values of a primitive in the total singular complex. -/

noncomputable section

open Set Function Filter
open scoped Topology Classical
namespace SharpPeriods.PureReality
open Deligne DeligneComplex DeligneDiagram DeligneColumns AlgebraicBundleDiagram
variable {G : Diagram.Shape} (S : Rings ℂ G) (E : S.Presentation)

open AlgebraicBundleSheet Cycles.Chains
open scoped AffineRings
theorem base (B : Block G) (v : B.E) {i : G.Node} (hi : G.level i=0) :
    B.total.d v i=(B.X i).d (v i) := by
  have z : B.h v i=0 := by
    rw [Block.horiz]
    exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun e _ => by have := G.order j i e; omega
  change B.d v i+B.h v i=_
  rw [z,add_zero,Block.vert,Diagram.Shape.sign,hi,pow_zero,one_smul]

def node (v : (complex S E).E) (i : G.Node) (x : S.space.X i) :=
  v i 0 (Discrete.simplex (frame (E i)).map 0 x)

theorem node_eval (v : (complex S E).E) (i : G.Node) (σ : ((S.tame E).sets i).pick 0) :
    v i 0 σ = node S E v i (σ.val (.single 0)) := by
  apply congrArg (v i 0)
  apply Subtype.ext
  exact ContinuousMap.ext (fun _ => congrArg σ.val (Subsingleton.elim _ _))

theorem edge (v : (complex S E).E) (i : G.Node) (hi : G.level i=0)
    (σ : ((S.tame E).sets i).pick 1) :
    (complex S E).d v i 1 σ = node S E v i (σ.val (.single 1))-node S E v i (σ.val (.single 0)) := by
  rw [base _ _ hi]
  change (∑j : Fin 2, sign j * v i 0 ⟨face σ.val j,_⟩)=_
  rw [Fin.sum_univ_two,node_eval S E v,node_eval S E v]
  simp [face,Cycles.Chains.sign,sub_eq_add_neg]

theorem point (v : (complex S E).E) (j : G.Node) (x : S.space.X j) :
    node S E ((complex S E).d v) j x =
      ∑i,∑a:G.Edge i j,G.weight i j a * node S E v i (S.space.map i j a x) := by
  let B := (S.tame E).block S.square
  let p := Discrete.simplex (frame (E j)).map 0 x
  let b : (B.X j).E →ₗ[ℂ] ℂ := {
    toFun := fun z => z 0 p
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  change b (B.d v j+B.h v j)=_
  rw [map_add,Block.vert,Block.horiz,map_smul]
  have h : b ((B.X j).d (v j))=0 := rfl
  rw [h,smul_zero,zero_add,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]
  rfl

theorem closed (z : S.absolute.Z) (i : G.Node) (hi : G.level i=0) :
    DeRham.d ℂ (S.R i) 1 (z.val i 1)=0 := by
  have h : S.absolute.d z.val i=0 := congrFun z.prop i
  rw [base _ _ hi] at h
  exact congrFun h 2

end SharpPeriods.PureReality
