module

public import PeriodBoundarySplitting.Integral

@[expose] public section

/-!
# Correcting logarithms by potentials on the image curve
-/

namespace SharpPeriods.BoundarySplitting

open Set Function Filter Topology CategoryTheory RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Endpoint periods that disappear when auxiliary marks are forgotten
-/

section d35correct

open scoped Classical
open BoundaryPinching (Labeled)
open PathCocycles (Arc)
open PathHomology (path image Returns)
open MarkedLine (Line V Cuts)
open DeligneLineHodge (F₁ W₀)
open DeligneLineExtension (Torsion normalized)
open PuncturePeriods (turn)
variable {S X:Type}[TopologicalSpace S][TopologicalSpace X]{m n:ℕ}
  {F:MarkedMotion.Family S n m}{B:Family S X}
  (q:Labeled F B)(x:S)

abbrev idx (a:B.bundle.space x) : Option (B.bundle.space x) :=
  if a∈Labeled.small x then none else some a

theorem same_idx (i j:Fin (m+1)) : idx x (q.tag x i)=idx x (q.tag x j) ↔ Tie q x i j :=by
  unfold Tie idx
  by_cases ha:q.tag x i∈Labeled.small x <;> by_cases hb:q.tag x j∈Labeled.small x <;>
    simp [ha,hb] <;> grind

variable (b:Option (B.bundle.space x)→ℂ)
def potential (a:B.bundle.space x) := b (idx x a)-b none
def differences (p:Arc (B.bundle.space x)) : ℂ := potential x b (p 1)-potential x b (p 0)
theorem relative : PathHomology.Cocycle (q.markedPair.pair x) (differences x b) := by
  refine ⟨PathCocycles.Primitive.closed (v:=potential x b) (fun _=>rfl),?_⟩
  let _:=q.separated x
  let _:=(q.finite x).to_subtype
  change ∀a:Arc (q.big x),_
  intro a
  change potential x b (a 1).val-potential x b (a 0).val=0
  rw [show a 1=a 0 from PreconnectedSpace.constant inferInstance a.continuous,sub_self]

def errorTerm:=PathHomology.period (q.markedPair.pair x) ℂ (relative q x b)
def adjust : V (F.a x) (F.b x):=q.compare 1 x (errorTerm q x b)
theorem removed : q.field 1 x (adjust q x b)=0:=by
  have h:pull 1 (add q x) (errorTerm q x b)=0:=by
    refine (PathHomology.restriction (add q x) (relative q x b)).trans
      (PathHomology.exact_zero _ ℂ _ (potential x b) (fun _=>rfl) ?_)
    rintro z ⟨v,rfl⟩
    change potential x b v.val=0
    rw [potential,idx,ite_eq_left v.property,sub_self]
  exact (evaluate q x (errorTerm q x b)).trans (by rw [h,map_zero])

theorem adjustment (p:Arc (Line (F.a x)))(e:Returns (F.space.pair x) p) :
    adjust q x b (path _ ℂ p e)=b (idx x (q.f x (p 1)))-b (idx x (q.f x (p 0))):=by
  have a:=congrArg (errorTerm q x b) (PathHomology.map_path ℂ (push q x) p e)
  have c:=PathHomology.value (q.markedPair.pair x) ℂ (relative q x b) (transit q x p) (e.image _)
  refine (a.trans c).trans ?_
  change b _-b none-(b _-b none)=_
  exact sub_sub_sub_cancel_right _ _ _

variable (s:Cuts (F.distinct x))
theorem circle (i:Fin n):adjust q x b (s.cycle ℂ (.inr i))=0:=by
  refine (adjustment q x b _ (s.returns (.inr i))).trans ?_
  change b (idx x (q.f x ((s.radius i).loop 1)))-b (idx x (q.f x ((s.radius i).loop 0)))=0
  rw [(s.radius i).returns,sub_self]
theorem ray (j:Fin m):adjust q x b (s.cycle ℂ (.inl j))=b (idx x (q.tag x j.succ))-b (idx x (q.tag x 0)):=by
  refine (adjustment q x b _ (s.returns (.inl j))).trans ?_
  change b (idx x (q.f x ((s.rays j) 1)))-b (idx x (q.f x ((s.rays j) 0)))=_
  rw [(s.rays j).source,(s.rays j).target]

end d35correct

/-!
## Correcting logarithms by potentials on the image curve
-/

section d35logs

open scoped Classical
open BoundaryPinching (Labeled)
open PathCocycles (Arc)
open PathHomology (path image Returns)
open MarkedLine (Line V Cuts)
open DeligneLineHodge (F₁ W₀)
open DeligneLineExtension (Torsion normalized)
open PuncturePeriods (turn)
variable {S X:Type}[TopologicalSpace S][TopologicalSpace X]{m n:ℕ}
  {F:MarkedMotion.Family S n m}{B:Family S X}
  (q:Labeled F B)(x:S)

variable (s:Cuts (F.distinct x)) (i:Fin n)
def logs (j:Fin (m+1)) : ℂ:=Fin.cases 0 (fun k=>s.logs k i) j
theorem exp_logs (j:Fin (m+1)):Complex.exp (logs x s i j)=(F.b x j-F.a x i)/(F.b x 0-F.a x i):=by
  refine Fin.cases ?_ (fun k=>s.exp_logs k i) j
  exact Complex.exp_zero.trans (div_self (sub_ne_zero.mpr ((F.distinct x).avoids 0 i))).symm

variable (e:Test q x)
include e
theorem residual (j k:Fin (m+1))(h:Tie q x j k) :
    ∃c:ℚ,(c:ℂ)=turn⁻¹*logs x s i k-turn⁻¹*logs x s i j:=by
  rw [←mul_sub,←DeligneLineExtension.exponential,Complex.exp_sub,exp_logs,exp_logs]
  have a:=sub_ne_zero.mpr ((F.distinct x).avoids 0 i)
  have b:=sub_ne_zero.mpr ((F.distinct x).avoids j i)
  convert e j k h i using 1
  field_simp

theorem correction : ∃b:Option (B.bundle.space x)→ℂ,∀j:Fin (m+1),
    ∃r:ℚ,(r:ℂ)=turn⁻¹*logs x s i j-b (idx x (q.tag x j)):=by
  let o:=idx x ∘ q.tag x
  refine ⟨fun a=>turn⁻¹*logs x s i (BoundaryFamily.pick o a),fun j=>?_⟩
  exact residual q x s i e _ _ ((same_idx q x _ _).mp (BoundaryFamily.p_pick o j))

open RationalHodge
include s in
theorem fractions : q.field 1 x (normalized (F.distinct x) i)∈fractions (lattice (B.pair x) 1):=by
  obtain ⟨b,hb⟩:=correction q x s i e
  let v:=normalized (F.distinct x) i-adjust q x b
  have h:∀j:MarkedLine.Index n m,∃c:ℚ,(c:ℂ)=v (s.betti j):=by
    intro j
    rw [s.betti_apply]
    change ∃c:ℚ,(c:ℂ)=normalized (F.distinct x) i _-adjust q x b _
    rcases j with j|j
    · rw [DeligneLineExtension.ray,ray]
      obtain ⟨a,ha⟩:=hb j.succ
      obtain ⟨c,hc⟩:=hb 0
      change (a:ℂ)=turn⁻¹*s.logs j i-_ at ha
      change (c:ℂ)=turn⁻¹*0-_ at hc
      exact ⟨a-c,by rw [Rat.cast_sub,ha,hc];ring⟩
    rw [DeligneLineExtension.loop,circle,sub_zero]
    split
    · exact ⟨1,Rat.cast_one⟩
    exact ⟨0,Rat.cast_zero⟩
  choose c hc using h
  obtain ⟨d,hd,hc'⟩:=common c
  have z:d • v∈lattice (F.space.pair x) 1 := (s.lattice_iff _).mpr (fun j=>by
    change ∃u:ℤ,(u:ℂ)=d • v (s.betti j)
    rw [←hc];exact hc' j)
  have a:q.field 1 x v=q.field 1 x (normalized (F.distinct x) i):=
    (map_sub _ _ _).trans (by rw [removed,sub_zero])
  have he:=q.maps 1 x z
  have td:q.field 1 x (d • v)=d • q.field 1 x v:=map_nsmul (q.field 1 x) _ _
  rw [td,a] at he
  exact ⟨d,hd,he⟩

theorem sufficient : RationalHodge.Rational (lattice (B.pair x) 1) (upper q x) :=by
  apply (rational_iff _ _).mpr
  let f:V (F.a x) (F.b x)→ₗ[ℂ]B.V 1 x:=q.field 1 x
  change Rational _ ((F₁ (F.distinct x)).map f)
  rw [DeligneLineExtension.span_normalized,Submodule.map_span]
  apply DeligneTate.generated
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  exact fractions q x (MarkedLine.cuts _) i e

end d35logs

end
end SharpPeriods.BoundarySplitting
