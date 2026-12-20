module

public import PeriodCompactHodge.Grades
public import PeriodCompactHodge.Basis

@[expose] public section

/-!
# Canonical filtrations and admissibility from the absolute degree-one polarization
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

variable (h : Isomorphism L)
local notation "M" => family L h

def HasFirst (X : Space) [Pure X] := Nonempty (PureDegeneration.Polarized (absolute X 1).full 1 (absolute X 1).F)

theorem layers (b : HasFirst X) : Nonempty (DeligneSystems.Layers M 0 2) := by
  have e (x) (j : Fin 2) : Nonempty (DeligneSystems.At M 0 2 x j) := by
    unfold DeligneSystems.At
    rw [DeligneSystems.lower,DeligneSystems.upper]
    apply DeligneLayers.construct (M x) (effective L h x)
    fin_cases j
    · exact DeligneGradedPolarization.neutral _ (effective L h x)
    exact DeligneGradedPolarization.highest _ _ (maps L h x) (kernel L h x) b
  exact ⟨fun x j => (e x j).some⟩

structure Result : Prop where
  unique : ∃! N,Intrinsic L N
  comparison : DeligneStrata.Variation M
  generators : DeligneStrata.F M 1=RegularSections.span (col L h) ∧
    ∀ x,LinearIndependent ℂ (fun i => col L h i x)
  deck : ∀ {d : ℤ} {D : PerversePeriods.Realization (first P) d} {c : ℝ} (u : BoundaryInvariance.Frame D c),u.Y.M=1
  boundary : HasFirst X → DeligneSystems.Admissible M 0 2

variable [CompactSpace (Point X)] [UniversallyClosed X.hom] (b : Fin n → (S ⟶ X)) (k : ∀ j x,L.mark j x=along (b j) x)
include k
theorem result : Result L h := by
  have a := model L h b k
  have v := a.variation (free L h) le_rfl
  refine ⟨⟨_,intrinsic L h,independent L h⟩,v,⟨span L h,free L h⟩,fun u => a.deck u,fun q => ?_⟩
  exact a.admissible (ConstantGrades.verified v (DeligneSystems.all _ v)
    (layers L h q) (fun j => ⟨loops L h j,paths L h j⟩))

end SharpPeriods.CompactHodge
