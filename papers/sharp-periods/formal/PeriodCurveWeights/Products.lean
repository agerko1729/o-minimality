module

public import PeriodCurveWeights.Product

@[expose] public section

/-!
# Arbitrary products of marked path-connected curves have intrinsic mixed H¹
-/

noncomputable section

namespace SharpPeriods.CurveWeights

open Set Function CategoryTheory AlgebraicGeometry Schemes
open TopologicalSpace (Closeds)
open DeligneClosedSupports (source inclusion support)
open DeligneCurveDimension (Small)
open DeligneDimensionOne (degree)
open scoped Schemes Classical Topology
set_option autoImplicit false
open CurveComparisons (Site curve Agrees Sends)
open DeligneClosedSupports (complex)
open MixedSubobjects (ofMixed)
open CurveClosures (Narrow)
open CurveDetection (sub map)
open DeligneGeometry (Mixed)
open CurvePullbacks (Test step flag W F defect maximal arrow mixed)
open DeligneClosedSupports (Algebraic)

open CurveProducts (multiply first second)
variable (A B:Site)
def Complete := PathConnectedSpace (Point A.X) ∧ defect A=0 ∧ defect (absolute A)=0

theorem start (s:Small A.X) (p:PathConnectedSpace (Point A.X)) : Complete A :=
  ⟨p,(CurvePullbacks.verified.initial ⟨A,s⟩).choose,(CurvePullbacks.verified.initial ⟨absolute A,s⟩).choose⟩

theorem self_abs (e:A.M=∅) : A=absolute A := by
  cases A with
  | mk X M c => change M=∅ at e;subst M;rfl

theorem neutral : absolute (multiply A B)=multiply (absolute A) (absolute B) := by
  have e : (multiply (absolute A) (absolute B)).M=∅ :=
    subset_empty_iff.mp fun _ h => h.1.elim
  rw [self_abs _ e]
  rfl

theorem products (s:Complete A) (t:Complete B) : Complete (multiply A B) := by
  have := s.1
  have := t.1
  have a := CurveProducts.stable (absolute A) (absolute B) (.inl ⟨rfl,rfl⟩) s.2.2 t.2.2
  rw [←neutral] at a
  refine ⟨a.1,?_,a.2⟩
  by_cases v:(multiply A B).M.Nonempty
  · obtain ⟨z,b,c⟩ := v
    exact product (first A B) (second A B) (ProjectiveMotion.product A.X B.X).isHomeomorph rfl
      ⟨_,b⟩ ⟨_,c⟩ s.2.1 t.2.1
  rw [self_abs _ (Set.not_nonempty_iff_eq_empty.mp v)]
  exact a.2

inductive Generated : Site → Prop
  | initial (A:Site) : Small A.X → PathConnectedSpace (Point A.X) → Generated A
  | pair {A B:Site} : Generated A → Generated B → Generated (multiply A B)

theorem finite (v:Generated A) : Complete A := by
  induction v with
  | initial S s t => exact start S s t
  | pair _ _ h t => exact products _ _ h t


end SharpPeriods.CurveWeights
