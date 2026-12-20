module

public import PeriodSaitoCurve.Index

@[expose] public section

/-!
# Admissibility from the actual V-grades and filtered differential module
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

open KashiwaraGlue (Flag)
open BoundaryMinimal (grade Stable)
open SaitoDifferential (Localizes)
open BoundaryFiltered (Cut)
variable (L : Flag O (Fin C.r → K)) (B : Submodule O (Fin C.r → K))
def Extension := ∀ j,Stable A (L j) ∧ Localizes (L j) (W T D C b (j-1))

/-- Nearby cycles take the module weights shifted down by one. -/
def Relative (α : ℚ) (N : Flag ℂ (Gr A α)) :=
  KashiwaraGlue.Relative (BoundaryNearby.monodromy D C b α) (fun j => grade A α (L (j+1))) N

def Admissible := Extension T D C b L ∧ SaitoVanishing.Compatible u B L ∧
  ∀ α∈Ioc (0:ℚ) 1,∃ N,Relative D C b L α N

include h
theorem compare (e : Extension T D C b L) {α : ℚ} (y : 0<α) (N : Flag ℂ (Gr A α)) :
    Relative D C b L α N ↔ RelativeAt T D C b α N := by
  have g (j : ℤ) : grade A α (L (j+1))=induced A α (W T D C b j) := by
    obtain ⟨v,t⟩ := e (j+1)
    rw [add_sub_cancel_right] at t
    exact SaitoDifferential.plus_grade s (horizontal T D h C b j) v t y
  unfold Relative
  rw [funext g,W,SaitoVanishing.indexed (chain T D h C b)]
  exact (KashiwaraWeights.verified.chain (SaitoVanishing.induced_chain (chain T D h C b) α) _ _).symm

theorem detects (m : Cut A B) (e : Extension T D C b L) : Passes T D C b ↔ Admissible T D h C b L B := by
  have r := SaitoVanishing.detect s u B m (BoundaryMixed.all_flags T D C h b)
    (chain T D h C b) (flat T D h C b) L e
  constructor
  · intro v
    refine ⟨e,r.mp ((BoundaryEigen.c1 s (BoundaryMixed.all_flags T D C h b)).mpr v.1),fun α y => ?_⟩
    obtain ⟨N,t,_⟩ := (BoundaryNearby.every T D h C b v α).2
    exact ⟨N,(compare T D h C b L e y.1 _).mpr t⟩
  rintro ⟨_,v,z⟩
  apply (BoundaryNearby.criterion T D h C b).mpr
  intro α y
  obtain ⟨N,t⟩ := z α y
  have q := (compare T D h C b L e y.1 _).mp t
  have p := relative T D h C b α ⟨N,q⟩
  exact ⟨(BoundaryEigen.c1 s (BoundaryMixed.all_flags T D C h b)).mp (r.mpr v) α y,
    _,(p _).mpr rfl,fun _ => (p _).mp⟩

theorem all (m : Cut A B) (v : Admissible T D h C b L B) : Joint u B L ∧
    ∀ α,0<α → ∀ N,Relative D C b L α N ↔ N=M T D C b α := by
  have x := (detects T D h C b L B m v.1).mpr v
  exact ⟨(SaitoVanishing.strict s u B m (BoundaryMixed.all_flags T D C h b)
    (chain T D h C b) (flat T D h C b) L v.1
    ((BoundaryEigen.c1 s (BoundaryMixed.all_flags T D C h b)).mpr x.1)).2,
    fun α t N => (compare T D h C b L v.1 t N).trans
      (relative T D h C b α (BoundaryNearby.every T D h C b x α).2.exists N)⟩


end SharpPeriods.SaitoCurve
