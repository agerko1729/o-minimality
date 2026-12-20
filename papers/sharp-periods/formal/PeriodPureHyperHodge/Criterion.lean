module

public import PeriodPureHyperHodge.Action
public import PeriodPureRotation

@[expose] public section

/-! # Canonical polarizability of every degree from the holomorphic rotation -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureHyperHodge
open PureCurve PureDouble PureHyperelliptic
open Schemes PureAtlas PureCech PureDegeneration PureFibers PureTwoRows
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {X Y : Space} (p : X ⟶ affine ℂ) (b : Y ⟶ X)
variable [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    [IsSeparated p.left] [CompactSpace X.left]

abbrev Ready (k : ℕ) := Nonempty (Polarized (PureAtlas.full p b k) k (canonical p b k))

/-- The canonical form filtration is strict and integrates to the
filtration of an integral polarized Hodge structure in every degree. -/
structure Curve (g : ℕ) : Prop where
  strict : PureFibers.strict p b
  numbers : Numbers p b g
  purity : ∀k,Ready p b k ∧ Opposed (PureAtlas.full p b k) k (canonical p b k)

theorem zero : Ready p b 0 := by
  refine diagonal_polarized _ _ 0 fun j => ?_
  split
  · exact (bounded ..).2.1 _ (by omega)
  exact (bounded ..).2.2 _ (by omega)

variable {g : ℕ} (c : Numbers p b g)
include c

theorem two : Ready p b 2 := by
  refine diagonal_polarized _ _ 1 fun j => ?_
  have d := (bounded p b 2).1
  split
  · exact top_unique (le_trans c.top.ge (d (by omega)))
  exact bot_unique (le_trans (d (by omega)) c.bottom.le)

omit [Smooth (b ≫ p).left] in
theorem higher {k : ℕ} (e : 2<k) : Ready p b k := by
  have := RationalHodge.finite (PureAtlas.full p b k)
  have v : Module.finrank ℂ (Dual (b:=b) p k idPoint) = 0 := by
    rw [c.rank,bettiNumber,ite_eq_right (by omega),ite_eq_right (by omega)]
  have := Module.finrank_zero_iff.mp v
  exact ⟨PureDegeneration.empty ..⟩

theorem all (a : PureFibers.strict p b) (e : Ready p b 1) : Curve p b g := by
  have q (k) : Ready p b k := by
    rcases k with _ | _ | _ | n
    · exact zero p b
    · exact e
    · exact two p b c
    exact higher p b c (by omega)
  exact ⟨a,c,fun k => ⟨q k,(q k).some.opposed⟩⟩

end SharpPeriods.PureHyperHodge
end

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureHyperHodge
open PureCurve PureDouble PureHyperelliptic
namespace Rotation
variable {g : ℕ} {H : Data g} (M : Rotation H)
open Schemes PureActions PureAtlas PureCech PureGraded PureForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {X Y : Space} (F : Two X H.u H.v) (p : X ⟶ affine ℂ) (b : Y ⟶ X) [IsEmpty Y.left]
variable [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    [IsSeparated p.left] [CompactSpace X.left]

def Spectrum (m : ℕ) := 0<m ∧ ∀i<g,(M.character i)^m=1 ∧ 0<(M.character i).im

theorem result (m : ℕ) (t : M.Spectrum m) :
    PureRotation.Result (PureAtlas.full p b 1) (M.T F p b) m (PureFibers.canonical p b 1) := by
  have q := (PureHyperelliptic.curve p b H F).2
  let a := PureFibers.bounded p b 1
  refine PureRotation.result _ _ m _ a.2.1 a.2.2 ⟨t.1,M.integral F p b,?_,?_⟩
  · rw [q.forms,q.rank];rfl
  have := locallyFinite p
  have := separated p
  let U := F.cover.regions b
  let E := PureFibers.layout p b U
  let z : Fin (Length (Data.canonical g)) → PureRotation.Root m :=
    fun i => ⟨M.character i.val,t.2 i.val (by have h:=i.isLt;unfold Length Data.canonical at h;omega)⟩
  exact PureRotation.coordinate (M.T F p b) m (holomorphic p b H F U E) z (M.action F p b U E)

include F in
theorem hodge (m : ℕ) (t : M.Spectrum m) : PureHyperHodge.Curve p b g := by
  obtain ⟨a,c⟩ := PureHyperelliptic.curve p b H F
  exact all p b c a (M.result F p b m t).polarized

end Rotation
end SharpPeriods.PureHyperHodge
