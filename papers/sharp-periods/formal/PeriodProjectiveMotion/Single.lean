module

public import PeriodProjectiveMotion.Line

@[expose] public section

/-!
# Comparison and admissibility in the other degrees of the marked curve
-/

noncomputable section

namespace SharpPeriods.ProjectiveMotion

open Set Function Filter CategoryTheory AlgebraicGeometry
open Schemes (Space Point along)
open GeometricPeriods (Pair)
open DeligneTerms (Pure)
open DeligneCech (points)
open PureAtlas (structureMap)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {S X A Z : Space} {n : ℕ}


open DeligneStrata (Structure W F)
namespace Line
variable [Smooth S.hom] {P : Pair S} {N : Structure P} (h : Line N) {d : ℤ} (D : PerversePeriods.Realization P d)
include h

theorem flat (j : ℤ) : HodgeFlags.Step D.image (W N j) ∧ HodgeFlags.Transverse D.image (W N j) (W N j) := by
  have a : HodgeWeights.Rational (W N j) := fun x => (RationalHodge.rational_iff _ _).mp ((N x).rational j)
  obtain ⟨Y,w,s⟩ := (HodgeWeights.correspondence D _ a).mp (CompactLimits.extreme (h.alt j))
  exact ⟨(HodgeFlags.criterion _ _).mpr ⟨Y,w⟩,HodgeFlags.transverse _ _ _ Y Y w w le_rfl (HodgeBundles.Preserves.stable _ s)⟩

theorem step (p : ℤ) : HodgeFlags.Step D.image (F N p) := by
  rw [h.filt]; split_ifs
  · rw [←h.upper le_rfl];exact (h.flat D _).1
  rw [←h.bottom (j:=-1) (by omega)];exact (h.flat D _).1

theorem filtered : HodgeFlags.Variation D (F N) :=
  ⟨fun _ x => (N x).down (by omega),h.step D,LogarithmicFlags.transverse _ _ h.narrow⟩

theorem variation : DeligneStrata.Variation N where
  effective x := by
    have k : F N 0=⊤ := by rw [h.filt,ite_eq_left (by omega)]
    exact ⟨congrFun (h.bottom (j:=-1) (by omega)) x,congrFun k x⟩
  top := h.pos
  joint _ Q j p := by
    have t := (h.filtered Q).transverse (p-1)
    rw [sub_add_cancel] at t
    refine ⟨?_,CompactLimits.transverse (h.flat Q j).2 t⟩
    rcases h.alt j with s|s
    · rw [s,bot_inf_eq,←s];exact (h.flat Q j).1
    rw [s,top_inf_eq];exact h.step Q p
  accepted _ Q _ w g := ⟨fun i x => (N x).up (g (Fin.castSucc_le_succ i)),
    fun i => CompactLimits.extreme (h.alt (w i)),h.filtered Q⟩
end Line

open DeligneMarked (mixed)
open DeligneStrata (Structure Variation)
variable [Smooth S.hom] [LocallyOfFiniteType A.hom] [CompactSpace A.left]
  (p : A ⟶ S) (i : Z ⟶ A) [IsClosedImmersion i.left]
  (D : GraphProduct.Product (Y:=Point X) (along p) (range (along i)) n)
  [T2Space (Point X)]

variable [Pure X] (a : DeligneProfiles.Profile X) (k : ℕ) (z : k≠1)
include a z
theorem other (x : Point S) : DeligneMarkedFiber.Other (U:=DeligneRelativeCup.marks (pair p i D k) x)
    (k:=k) (M p i D k x) :=
  DeligneMarkedFiber.Other.push (T:=DeligneRelativeCup.marks (pair p i D k) x)
    (X:=points X) (U:=(labels p i D).marked x) (iso p i D x) (matches_iso p i D k x)
    (DeligneMarkedFiber.other X a ((labels p i D).finite x) k z)

theorem single : Variation (M p i D k) ∧ DeligneSystems.Admissible (M p i D k) k 1 := by
  have w (x : Point S) : (M p i D k x).W k=⊤ := by
    have h := ((matches_iso p i D k x).identifies (equiv p i D k x).surjective k).2
    have g : (original p i D k x).W k=⊤ := by
      rw [(DeligneMarked.present _).weights,DelignePairWeights.W,ite_eq_left le_rfl]
    rw [←h,g,Submodule.map_top,LinearEquiv.range]
  have r := other p i D a k z
  have j : Line (M p i D k) := ⟨fun x => (r x).kernel,w,fun x => (r x).rank⟩
  exact ⟨j.variation,DeligneMarkedFiber.single _ _ j.variation r⟩

end SharpPeriods.ProjectiveMotion
