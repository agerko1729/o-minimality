module

public import PeriodSaitoDiagrams.Flags

@[expose] public section

/-!
# Griffiths transversality detected by inverse images of any family of subbundles
-/

noncomputable section

namespace SharpPeriods.SaitoDiagrams

open Set Function Filter CategoryTheory AlgebraicGeometry GeometricPeriods
open Schemes (Space Point)
open DeligneStrata (Structure W F)
open DeligneSystems (slot index weights flags depth Span Layers At lo hi Flat Identifies Realized Admissible travel space lattice)
open DeligneDescentFlags (joint)
open DeligneMorphism (Parallel)
open RationalHodge (Agrees)
open DeligneEffective (Effective)
open MixedComparison (V)
open scoped Classical Topology Schemes
set_option autoImplicit false
variable {S : Space} [Smooth S.hom] {P : Pair S} {M : Structure P} {d l : ℕ} {x y : Point S}
open MixedProducts (Generates Separates)
open BoundaryProjection (Map)
open SaitoPolarizations (Ordinary Column Ready All Preserved)
open DeligneDescentFlags (Maps)
open scoped BigOperators
variable {ι κ : Type} [Fintype ι] [Fintype κ] {Q : ι → Pair S} {R : κ → Pair S}
  {N : ∀i,Structure (Q i)} {H : ∀j,Structure (R j)}
  (f : ∀i,Map (Q i) P) (g : ∀j,Map P (R j))



open HodgeWeights (Flag)
open MixedFlags (sections)
open scoped AlgebraicGeometry
variable {s : ℤ} (D : PerversePeriods.Realization P s) (U T : Flag P) (A B : ∀j,Flag (R j))

omit [Fintype κ] in
theorem transverse (u : HodgeFlags.Step D.image U) (t : HodgeFlags.Step D.image T) (e : U≤T)
    (a : ∀x z,z∈U x → ∀j,(g j).field x z∈A j x) (b : ∀x z,(∀j,(g j).field x z∈B j x) → z∈T x)
    (c : ∀j,let E := (PerversePeriods.canonical (R j) 0).image
      HodgeFlags.Step E (A j) ∧ HodgeFlags.Step E (B j) ∧ HodgeFlags.Transverse E (A j) (B j)) :
    HodgeFlags.Transverse D.image U T := by
  have l := HodgeFlags.realizes D.image _ u
  have k := HodgeFlags.realizes D.image _ t
  apply HodgeFlags.transverse D.image _ _ _ _ l k e
  intro J δ z
  let p := HodgeBundles.Map.app (HodgeFlags.part D.image _ u).i J.val z
  have r : p∈sections D.image U J.val := by
    rw [sections,←HodgeWeights.sections D.image _ l]
    exact ⟨_,rfl⟩
  change (D.image.F.affine J).apply δ p∈_
  rw [HodgeWeights.sections D.image _ k]
  refine (MixedFlags.mem _ _).mpr fun x hx => b _ _ fun i => ?_
  let E := PerversePeriods.canonical (R i) 0
  obtain ⟨m,⟨s,h⟩,_⟩ := (g i).algebraic D E
  have α := HodgeFlags.realizes E.image _ (c i).1
  have β := HodgeFlags.realizes E.image _ (c i).2.1
  have q := HodgeFlags.lowers E.image _ _ _ _ (c i).2.2 α β
  have w : m.app J.val p∈sections E.image (A i) J.val := by
    refine (MixedFlags.mem _ _).mpr fun y hy => ?_
    rw [s _ y hy p]
    exact a _ _ ((MixedFlags.mem _ _).mp r y hy) i
  have v : (E.image.F.affine J).apply δ (m.app J.val p)∈sections E.image (B i) J.val := by
    rw [sections,←HodgeWeights.sections E.image _ α] at w
    rw [sections,←HodgeWeights.sections E.image _ β]
    obtain ⟨y,hy⟩ := w
    rw [←hy]
    exact q J δ y
  have t' := (MixedFlags.mem _ _).mp v x hx
  rw [h,s] at t'
  exact t'


end SharpPeriods.SaitoDiagrams
