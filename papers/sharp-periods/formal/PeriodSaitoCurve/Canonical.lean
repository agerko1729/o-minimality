module

public import PeriodSaitoCurve.Relative

@[expose] public section

/-!
# The unique admissible weights of the open and intermediate extensions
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
def Open := Admissible T D h C b L (V A 0) ∧ ∃ N,Relative D C b L (0+1) N ∧
  SaitoVanishing.Filtered s (W T D C b) N L

def Image := Admissible T D h C b L (higher A 0) ∧ ∃ N,Relative D C b L (0+1) N ∧
  SaitoVanishing.Minimal s (W T D C b) N L

include h
theorem open_iff : Open T D h C b L ↔ Passes T D C b ∧ L=star T D C b := by
  have cut : Cut A (V A 0) := Or.inl rfl
  constructor
  · rintro ⟨t,N,a,v⟩
    have p := (detects T D h C b L _ cut t.1).mpr t
    have f := ((all T D h C b L _ cut t).2 _ (by norm_num) _).mp a
    rw [f] at v
    exact ⟨p,((input T D h C b p).canonical _).mp v⟩
  rintro ⟨p,rfl⟩
  have v := (input T D h C b p).filtered
  have t := (detects T D h C b (star T D C b) _ cut v.1).mp p
  exact ⟨t,_,((all T D h C b _ _ cut t).2 _ (by norm_num) _).mpr rfl,v⟩

theorem image_iff : Image T D h C b L ↔ Passes T D C b ∧ L=middle T D C b := by
  have cut : Cut A (higher A 0) := Or.inr rfl
  constructor
  · rintro ⟨t,N,a,v⟩
    have p := (detects T D h C b L _ cut t.1).mpr t
    have f := ((all T D h C b L _ cut t).2 _ (by norm_num) _).mp a
    rw [f] at v
    exact ⟨p,((input T D h C b p).image_unique _).mp v⟩
  rintro ⟨p,rfl⟩
  have v := (input T D h C b p).minimal
  have t := (detects T D h C b (middle T D C b) _ cut (fun j => (v.1 j).2)).mp p
  exact ⟨t,_,((all T D h C b _ _ cut t).2 _ (by norm_num) _).mpr rfl,v⟩

theorem criterion :
    (Passes T D C b ↔ ∃! L,Open T D h C b L) ∧
    (Passes T D C b ↔ ∃! L,Image T D h C b L) := by
  refine ⟨⟨fun p => ⟨_,(open_iff T D h C b _).mpr ⟨p,rfl⟩,fun _ v => ((open_iff T D h C b _).mp v).2⟩,
    fun v => ((open_iff T D h C b _).mp v.exists.choose_spec).1⟩,?_⟩
  exact ⟨fun p => ⟨_,(image_iff T D h C b _).mpr ⟨p,rfl⟩,fun _ v => ((image_iff T D h C b _).mp v).2⟩,
    fun v => ((image_iff T D h C b _).mp v.exists.choose_spec).1⟩


end SharpPeriods.SaitoCurve
