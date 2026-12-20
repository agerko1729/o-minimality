module

public import PeriodCurvePullbacks.Bounds
public import PeriodCurvePullbacks.Degree

@[expose] public section

/-!
# An intrinsic numerical obstruction in relative degree one
-/

noncomputable section

namespace SharpPeriods.CurvePullbacks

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

open FiltrationDegree (rank weight reverse)
open KashiwaraNumbers (dim)
variable (A:Site)
def defect := 2*dim (⊤:Submodule ℂ (A.H 1))-dim (W A 0)-dim (W A 1)-2*dim (F A 1)

theorem first : FiltrationDegree.degree (fun k => dim (W A k))=
    2*dim (⊤:Submodule ℂ (A.H 1))-dim (W A 1)-dim (W A 0) := by
  rw [three _ (by intro k t;rw [(bounds A k).1 t];simp [dim]) (by
    intro k t;rw [(bounds A k).2.1 t,(bounds A 2).2.1 le_rfl])]
  rw [(bounds A 2).2.1 le_rfl]

theorem second : FiltrationDegree.degree (fun k => dim (F A (-k)))= -dim (F A 1) := by
  rw [two _ (by intro k t;rw [(bounds A _).2.2.2 (by omega)];simp [dim]) (by
    intro k t;rw [(bounds A _).2.2.1 (by omega),(bounds A _).2.2.1 (by omega)])]
  simp

theorem number {f:Test A}(h:Complete A f) : 0≤defect A ∧ ((ofMixed (mixed f)).Sub (arrow f).range ↔ defect A=0) := by
  let g := arrow f
  have b := (filtered A).2.2 2
  rw [(bounds A 2).2.1 le_rfl] at b
  have r := (f.2.rational 1).push b
  rw [Submodule.map_top] at r
  have l := FiltrationDegree.verified.rational (mixed f) g.range r
  have c (s k) : rank (step (mixed f) s) g.range k=dim (flag A s k) := by
    rw [rank,←Submodule.map_comap_eq,SaitoExact.dimension_map _ _ (complete_injective A h),h s k];rfl
  have u : rank (mixed f).W g.range=fun k => dim (W A k) := funext (c true)
  have v : rank (reverse (mixed f).F) g.range=fun k => dim (F A (-k)) := funext fun k => c false (-k)
  rw [weight,weight,u,v,first,second] at l
  rw [show defect A=2*dim (⊤:Submodule ℂ (A.H 1))-dim (W A 1)-dim (W A 0)+2*(-dim (F A 1)) by unfold defect;omega]
  exact l


end SharpPeriods.CurvePullbacks
