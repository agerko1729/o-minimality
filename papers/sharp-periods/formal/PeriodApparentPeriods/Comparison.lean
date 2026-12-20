module

public import PeriodApparentPeriods.Links
public import PeriodGeometricPeriods.Recover

@[expose] public section

/-!
# The recovered derived comparison preserves every period
-/

namespace SharpPeriods.ApparentPeriods

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## Recovering the derived comparison from the cycle local system
-/

section gRecover

open scoped Classical Topology AlgebraicGeometry Schemes
open GeometricDiagram (FlatCycles)
open SharpLN.LN
variable {S X : Schemes.Space} [Smooth S.hom] (P : Pair S)

variable {P} {M : S.left.Modules} [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  {F : Connection M} (e : Link P id F)
namespace Link

def primal (x : Schemes.Point S) : P.space.V P.degree x ≃ₗ[ℂ] HodgeComparison.Fibre M x :=
  (e.cycle x).dualMap.symm

omit [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] in
theorem primal_eq (x : Schemes.Point S) (v : P.space.V P.degree x) (b : P.cycles x) :
    e.primal x v (e.cycle x b) = v b :=
  LinearMap.congr_fun ((e.cycle x).dualMap.apply_symm_apply v) b

theorem forward {x : Schemes.Point S} {v : ∀ y, P.space.V P.degree y} (hv : v ∈ P.germs x) :
    (fun y => e.primal y (v y)) ∈ HodgeComparison.kernel F x := by
  intro O hO w hw
  let b := (e.cycle x).symm (w x)
  obtain ⟨c,U,hc,hu,hx,hh,hv'⟩ := GeometricDiagram.local_cycles P.space P.degree P.stable
    (RelativeBetti.contracts_scheme S) x b
  change Cycles P at c
  have he : e.cycle x (c x) = w x := (congrArg (e.cycle x) hc).trans ((e.cycle x).apply_symm_apply _)
  have hd := AlgebraicBundle.unique F x (hu.mem_nhds hx) hO (e.flat U hu c hh) hw he
  filter_upwards [hd,hv' _ hv] with y hy hy'
  rw [← hy,← he,primal_eq,primal_eq]
  exact hy'.trans (congrArg (v x) hc.symm)

def comparison : HodgeComparison.Comparison P.germs F where
  toDR := e.primal
  flat x v := by
    refine ⟨e.forward,fun h => ?_⟩
    obtain ⟨s,hs,he⟩ := P.system.onto x (v x)
    apply (P.space.rule P.degree).congr hs
    have hu := HodgeComparison.kernel_unique (e.forward hs) h (congrArg (e.primal x) he)
    exact hu.mono fun y hy => (e.primal y).injective hy

def image (d : ℤ) : Image P := Image.ofComparison P F e.comparison d
end Link

end gRecover

/-!
## The recovered derived comparison preserves every period
-/

section gPeriod

open scoped Classical Topology AlgebraicGeometry Schemes
open GeometricDiagram (FlatCycles)
open SharpLN.LN
variable {S X : Schemes.Space} [Smooth S.hom] (P : Pair S)

variable {P} {M : S.left.Modules} [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  {F : Connection M} (e : Link P id F)

theorem Link.period (d : ℤ) {U : S.left.Opens} (w : Γ(M,U)) (x : Schemes.Point S) (b : P.cycles x) :
    (e.image d).period w x b = (e.cycle x b).eval w := by
  refine (Image.period_ofComparison P F e.comparison d w x b).trans ?_
  rw [← e.primal_eq]
  exact congrArg (fun z : HodgeComparison.Fibre M x => z (e.cycle x b)) ((e.primal x).apply_symm_apply _)

end gPeriod

end
end SharpPeriods.ApparentPeriods
