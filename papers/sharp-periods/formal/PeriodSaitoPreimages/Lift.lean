module

public import PeriodSaitoPreimages.Rank

@[expose] public section

/-!
# Lifting simultaneous algebraic sections by a family of independent columns
-/

noncomputable section

namespace SharpPeriods.SaitoPreimages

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
open HodgeWeights (Flag)
open MixedFlags (rank sections read Constant Generated)
open KashiwaraNumbers (dim)
open BoundaryProjection (Map)
open DeligneInjection (pre)
open scoped BigOperators AlgebraicGeometry


variable {Q : Pair S} (f : Map P Q) (X : Flag P) (Y : Flag Q)
  {r t : ℤ} (D : PerversePeriods.Realization P r) (E : PerversePeriods.Realization Q t)

open AlgebraicBundle HodgeBundles
variable (m : D.image.M ⟶ E.image.M) (h : f.Reads D.image E.image m)
abbrev both (U : S.left.Opens) := DeligneMorphism.sub D.image E.image m X U ⊔ sections E.image Y U

include h in
theorem generate (a : Generated D.image X) (b : Generated E.image Y) (c : Constant (target f X Y)) :
    Generated D.image (source f X Y) := by
  intro x O hx v hv
  obtain ⟨J,hy,j,he⟩ := MixedFlags.constant_chart E.image _ c hx
  let W := both X Y D E m
  have r (U) : W U ≤ sections E.image (target f X Y) U :=
    sup_le ((DeligneMorphism.inside f _ _ m h X U).trans (MixedFlags.shift _ _ _ le_sup_left))
      (MixedFlags.shift _ _ _ le_sup_right)
  have ht : ∀v∈target f X Y x,∃u∈W J.U.val,read E.image x hy u=v := by
    intro t e
    obtain ⟨_,⟨y,ey,rfl⟩,z,ez,rfl⟩ := Submodule.mem_sup.mp e
    obtain ⟨w,g,rfl⟩ := a x J.U hy y ey
    obtain ⟨u,k,rfl⟩ := b x J.U hy z ez
    exact ⟨_,Submodule.add_mem_sup ⟨w,g,rfl⟩ k,by rw [map_add];exact congrArg (· + _) (h _ _ hy w)⟩
  obtain ⟨B,hB,z,hc⟩ := MixedFlags.choose E.image _ J hy _ (r _) ht
  have full : B.Full := fun y l => ((he y (B.k l)).trans hB.symm).le
  have e (i) : B.vec i∈W B.O.val := by
    obtain ⟨t,et,u,eu,w⟩ := Submodule.mem_sup.mp (hc i)
    change Stalk.cut E.image.M B.k (B.gen i)∈_
    rw [←w,map_add]
    exact Submodule.add_mem_sup (DeligneMorphism.restrict _ _ m X B.k et) (MixedFlags.restrict _ _ B.k eu)
  obtain ⟨s,hs,ha⟩ := a x B.O z v hv.1
  obtain ⟨t,ht,hb⟩ := b x B.O z (f.field x v) hv.2
  let m' := HodgeBundles.Map.app m B.O.val
  have q : m' s-t∈W B.O.val := (W _).sub_mem (Submodule.mem_sup_left ⟨s,hs,rfl⟩) (Submodule.mem_sup_right ht)
  obtain ⟨l,el⟩ := B.expansion full _ (r _ q)
  have hz (i) : MixedStalks.scalar x z (l i)=0 := by
    apply Fintype.linearIndependent_iff.mp (B.good z) (fun i => MixedStalks.scalar x z (l i)) _ i
    have eh := congrArg (read E.image x z) el
    rw [map_sum,map_sub,show read E.image x z (m' s)=_ from h _ x z s,ha,hb,sub_self] at eh
    simpa only [MixedFlags.scalar,MixedFlags.Columns.v,comp_apply] using eh
  choose p hp q hq hr using fun i => Submodule.mem_sup.mp (e i)
  choose u hu eu using hp
  let w := s-∑i,l i • u i
  have tw : m' w=t+∑i,l i • q i := by
    simp only [←hr,smul_add,Finset.sum_add_distrib] at el
    have k (i) : m' (u i)=p i := eu i
    simp only [w,map_sub,map_sum,map_smul,k]
    rw [←sub_eq_zero,show m' s - _ - (t + _) = (m' s-t) - ((∑i,l i • p i)+(∑i,l i • q i)) by abel,el,sub_self]
  have hw : w∈sections D.image (source f X Y) B.O.val := by
    have u : w∈sections D.image X B.O.val :=
      Submodule.sub_mem _ hs (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu i))
    have k : m' w∈sections E.image Y B.O.val := by
      rw [tw];exact Submodule.add_mem _ ht (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hq i))
    refine (MixedFlags.mem _ _).mpr fun y hy => ⟨(MixedFlags.mem _ _).mp u y hy,?_⟩
    change f.field y (read D.image y hy w)∈Y y
    rw [←h _ y hy w];exact (MixedFlags.mem _ _).mp k y hy
  obtain ⟨d,hd,td⟩ := MixedFlags.global _ _ O hx z hw
  refine ⟨d,hd,?_⟩
  simp only [td,w,map_sub,map_sum,MixedFlags.scalar,hz,zero_smul,Finset.sum_const_zero,sub_zero,ha]

theorem step (s : HodgeFlags.Step D.image X) (t : HodgeFlags.Step E.image Y) (c : Constant (source f X Y)) :
    HodgeFlags.Step D.image (source f X Y) := by
  obtain ⟨m,⟨h,_⟩,_⟩ := f.algebraic D E
  exact MixedFlags.algebraic _ _ (generate f X Y D E m h (MixedFlags.generated _ _ s)
    (MixedFlags.generated _ _ t) (constant f X Y (MixedFlags.locally_constant _ _ s) (MixedFlags.locally_constant _ _ t) c)) c


end SharpPeriods.SaitoPreimages
