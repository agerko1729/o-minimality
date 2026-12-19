module

public import PeriodContinuation.Ordinary
public import PeriodContinuation.Sectors
public import PeriodGeometry.Patch

@[expose] public section

/-!
# Bounds for a rational pairing after an analytic change of parameters
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Continuation

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal Set Matrix Exponential

variable {k j r v b : ℕ} {U : Set (RealSpace k)} {p : RealSpace k → Space j}
  {B : Ordinary j r} {f : RealSpace k → RealSpace (v+v)}

/-- The output function is the only global datum. -/
def Paired (B : Ordinary j r) (U : Set (RealSpace k)) (p : RealSpace k → Space j)
    (Q : Horizontal.Pairing k r v b) (f : RealSpace k → RealSpace (v+v)) :=
  Transported B U p (fun y c => f y = Grid.split (Q.pair y c))

variable (P : Horizontal.Patch B U p) (Q : Horizontal.Pairing k r v b)

theorem paired_solution {X : RealSpace k → Horizontal.Vector r} (h : B.RealSolution U p X) :
    Paired B U p Q (Q.value X) := transported_of_solution h (fun _ _ => rfl)

theorem patch (h : Paired B U p Q f) (hq : Q.regular U) :
    Psi ((v+v)+k) (valueGraph P.source f) (P.format v) (P.degree b) := by
  have hv := Transported.chart h P.chart P.continuous_parameter
    (show ∀ y ∈ locus P.s P.relation, P.parameter y ∈ U ∧ p (P.parameter y) = P.chart.map (Grid.join y) from
      fun y hy => P.maps_parameter y hy.1 hy.2)
  let T := Q.system P.recover P.n P.m
  obtain ⟨E,hE,hu,hl⟩ := project P.rows T P.coefficients P.left P.circle P.signs hv
  have hc (w : RealSpace (v+v)) (x : RealSpace k) (z : Space P.n) :
      T.cartesian P.coefficients (Fin.append w x) z = Fin.append x (Grid.split z) :=
    Q.system_cartesian _ _ _ _ _
  have heq : valueGraph P.source f = E := by
    ext y
    let w := initial y
    let x := suffix y
    rw [show y = Fin.append w x from (append_split y).symm,mem_valueGraph]
    constructor
    · rintro ⟨⟨z,hz,hx⟩,he⟩
      obtain ⟨u,hr,hh⟩ := hl z hz _ hx (Grid.join_split x z)
      rw [P.parameter_append] at hr
      apply hh _ (hc w x z)
      exact (Q.equations_iff _ _ _ _ _ _ _ (P.identity z hz) (hq _ (P.maps _ _ hz hx).1)).mpr (he.trans hr)
    · intro hy
      obtain ⟨z,hz,hx,u,hr,he⟩ := hu _ hy
      rw [hc] at hx hr
      rw [P.parameter_append] at hr
      have hh := (Q.equations_iff _ _ _ _ _ _ _ (P.identity z hz) (hq _ (P.maps _ _ hz hx).1)).mp he
      exact ⟨⟨z,hz,hx⟩,hh.trans hr.symm⟩
  rwa [heq]


end SharpPeriods.Continuation
