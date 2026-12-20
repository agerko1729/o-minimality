module

public import PeriodCompactRows.Global

@[expose] public section

/-!
# Specialization of extending period columns in the canonical lattice
-/

noncomputable section

namespace SharpPeriods.CompactRows

open Set Function Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods PureCup RegularSections
open Schemes (Space Point along)
open DeligneCech (points)
open Hodge (Vec)
open MixedComparison (V)
open AlgebraicBundle (Op)
open ProperPrimitives (route locus Patch)
open scoped Classical Schemes Topology AffineRings
set_option autoImplicit false
variable {S X : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}


open BoundaryInvariance (Frame)
open AlgebraicBundle.Arc (logCoord)
open Matrix
variable {d : ℤ} {D : PerversePeriods.Realization P d} {c : ℝ} (u : Frame D c)

variable {B : Motion P X n} {v : Sect P} {r : ℂ → Vec u.C.r} (t : Extends u B v r)
include t

theorem unique {s : ℂ → Vec u.C.r} (h : Extends u B v s) : r 0=s 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq (l:=𝓝[≠] 0)
    (t.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (h.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  obtain ⟨a,_,p⟩ := t.2
  obtain ⟨b,_,q⟩ := h.2
  filter_upwards [lift (c:=c) (max a b) 1 one_pos] with z hz
  obtain ⟨w,_,hw,_,e⟩ := hz
  rw [pow_one] at e
  rw [←e,←(p w ((le_max_left _ _).trans_lt hw)).1,←(q w ((le_max_right _ _).trans_lt hw)).1]

variable {e : ℕ} {he : 0<e} {I : Set ℚ} (hi : BoundaryLattice.Separate I) (g : 0∈I) (Q : u.Chart he I)
  {F : HodgeWeights.Flag P} (s : HodgeFlags.Step D.image F) (m : ∀ x,v x∈F x)
include hi g s m

theorem belongs : r 0∈u.Limit Q F := by
  let a := fun w : ℂ => w^e
  have j : a 0=0 := zero_pow he.ne'
  have f : AnalyticAt ℂ (r ∘ a) 0 := (j.symm ▸ t.1).comp (analyticAt_id.pow e)
  rw [←j]
  apply (BoundaryMixed.realizes_frame D u.C u.A.toGerm Q s).value f
  obtain ⟨b,_,p⟩ := t.2
  obtain ⟨d,_,q⟩ := fixed u B t
  filter_upwards [lift (c:=c) (max b d) e he,BoundaryDisc.near (c:=c/e)] with w hw h
  obtain ⟨z,hz,l,k,y⟩ := hw
  change r (w^e)∈u.Actual Q F w
  rw [u.reads Q h hz k,←y,←(p z ((le_max_left _ _).trans_lt l)).1]
  refine ⟨value u v z,?_,?_⟩
  · change (u.cover.b z) (value u v z)∈F (u.cover.p z)
    rw [value,LinearEquiv.apply_symm_apply];exact m _
  have a' : value u v z ᵥ* BoundaryDisc.power Q.B Exponential.turn=value u v z := by
    rw [Q.deck];exact iterate (q z ((le_max_right _ _).trans_lt l)) e
  exact (invariant hi g Q.labels a').2 _

end SharpPeriods.CompactRows
