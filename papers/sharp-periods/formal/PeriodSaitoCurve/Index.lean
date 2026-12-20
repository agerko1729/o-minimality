module

public import PeriodSaitoVanishing.Theorem
public import PeriodSaitoNearby.Theorem

@[expose] public section

/-!
# Computing the relative weights on every nearby eigenspace of the geometric connection
-/

noncomputable section

namespace SharpPeriods.SaitoCurve

open Set Function AlgebraicGeometry AlgebraicBundle GeometricPeriods
open BoundaryMixed (matrix flagW flagF)
open BoundaryNearby (regular WG monodromy Passes RelativeAt centers)
open CurveTest.DiscGerm (O K)
open KashiwaraWeights (steps Chain)
open BoundaryV (Gr induced backward forward V higher)
open SaitoVanishing (direct intermediate Input Filtered Minimal Joint Compatible)
open scoped Schemes Classical CurveTest CurveTest.DiscGerm
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (b : C.ring →ₐ[ℂ] K)
local notation "A" => BoundaryMixed.matrix D C b
local notation "s" => BoundaryNearby.regular D C b
local notation "w" => flagW T D C b
local notation "F" => flagF T D C b
local notation "u" => BoundaryFiltered.hodge T D h C b


abbrev W := steps w (centers T)
abbrev M (α : ℚ) : ℤ → Submodule ℂ (Gr A α) := AdmissibleWeights.candidate (BoundaryNearby.monodromy D C b α) (WG w α) (centers T)
abbrev star := direct s (W T D C b) (M T D C b (0+1))
abbrev middle := SaitoVanishing.intermediate s (W T D C b) (M T D C b (0+1))

include h
theorem chain : Chain w (centers T) := by
  obtain ⟨_,m,_,_,a,c⟩ := BoundaryMixed.all_flags T D C h b
  exact ⟨a,c,m,SaitoNearby.strict_centers T⟩

theorem flat (i : Fin (l+1)) : MapsTo (BoundaryLattice.operator A) (w i) (w i) :=
  (BoundaryConnection.weight T D h C b i).2

theorem horizontal (i : ℤ) : MapsTo (BoundaryLattice.operator A) (W T D C b i) (W T D C b i) := by
  obtain ⟨j,e⟩ := (chain T D h C b).at_step i
  rw [W,e]
  exact flat T D h C b j

theorem relative (α : ℚ) (t : ∃ L,RelativeAt T D C b α L) :
    ∀ L,RelativeAt T D C b α L ↔ L=M T D C b α := by
  have e := AdmissibleWeights.result (BoundaryNearby.weight_grade T D h C b α).1 (BoundaryCycles.bound D C b α)
  obtain ⟨J,j⟩ := t
  exact fun _ => (e.formula _).trans (and_iff_right ((e.formula _).mp j).1)

theorem input (v : Passes T D C b) : Input s (W T D C b) (M T D C b (0+1)) :=
  SaitoVanishing.input _ _ (chain T D h C b) (flat T D h C b)
    ((relative T D h C b _ (BoundaryNearby.every T D h C b v _).2.exists _).mpr rfl)


end SharpPeriods.SaitoCurve
