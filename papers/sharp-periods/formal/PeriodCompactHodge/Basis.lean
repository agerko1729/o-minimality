module

public import PeriodCompactHodge.Canonical
public import PeriodCompactHodge.Mixed

@[expose] public section

/-!
# The same absolute Hodge basis generates the relative step in every fiber
-/

noncomputable section

namespace SharpPeriods.CompactHodge

open Set Function Filter CategoryTheory AlgebraicGeometry PureCup
open Schemes (Space Point along affine)
open DeligneTerms (Pure)
open DeligneCech (points)
open DeligneRational (dual)
open DeligneMarked (Mark mixed)
open DelignePureAbsolute (absolute)
open RelativePotential (Gives)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable (X : Space) [Pure X] {U : Mark X} (t : U.Finite)


open GeometricPeriods (Pair)
open CompactRows (first)
open CompactMotion (Marking)
open DeligneStrata (Structure)
attribute [local instance] hausdorff
variable {X} {S : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}
  (L : Marking P.space (points X) n)

variable (h : Isomorphism L) (x : Point S)
abbrev select : H X →ₗ[ℂ] MixedComparison.V (first P) x :=
  (fiber L h x).toLinearMap.comp ((R X (L.finite x)).subtype.comp (lift X (L.finite x)).toLinearMap)

theorem injects : Injective (select L h x) :=
  (fiber L h x).injective.comp (Subtype.val_injective.comp (lift X (L.finite x)).injective)

theorem generates : (select L h x).range=(family L h x).F 1 := by
  rw [select,LinearMap.range_comp,LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,Submodule.range_subtype]
  exact (steps L h x _ (intrinsic L h) 1).1

variable (X)
abbrev size := Module.finrank ℂ (H X)
def basis : Module.Basis (Fin (size X)) ℂ (H X) := by
  have := RationalHodge.finite (absolute X 1).full
  exact Module.finBasis _ _
variable {X}
abbrev col (i : Fin (size X)) : RegularSections.Sect (first P) := fun x => select L h x (basis X i)
theorem free : LinearIndependent ℂ (fun i => col L h i x) :=
  (basis X).linearIndependent.map' (select L h x) (LinearMap.ker_eq_bot.mpr (injects L h x))

theorem span : DeligneStrata.F (family L h) 1=RegularSections.span (col L h) := by
  funext x
  change (family L h x).F 1=Submodule.span ℂ (range (select L h x ∘ basis X))
  rw [range_comp,←Submodule.map_span,(basis X).span_eq,Submodule.map_top,generates]

variable [CompactSpace (Point X)]
theorem period (v : H X) : select L h x v=L.period x (cocycle X v) (closed X v) := by
  rw [CompactMotion.Marking.period,formula];rfl

variable [UniversallyClosed X.hom] (b : Fin n → (S ⟶ X)) (r : ∀ j x,L.mark j x=along (b j) x)
include r
theorem regular (v : H X) {d : ℤ} (D : PerversePeriods.Realization (first P) d) :
    CompactRows.Regular (CompactRows.motion L b) (fun x => select L h x v) D := by
  have : Smooth X.hom := Pure.smooth (X:=X)
  simp only [period L h]
  exact CompactRows.global _ _ (CompactRows.follows L b r _ _ (analytic X v)) D

theorem model : CompactLimits.Model (col L h) (CompactRows.motion L b) (family L h) :=
  ⟨effective L h,fun x => (two L h x).2,fun x => (two L h x).1,span L h,fun i _ D => regular L h b r (basis X i) D⟩


end SharpPeriods.CompactHodge
