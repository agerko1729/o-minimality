module

public import PeriodCompactRows.Residue

@[expose] public section

/-!
# Meromorphic sections in the original algebraic frame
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

variable {B : Motion P X n} {v : Sect P} {r : ℂ → Vec u.C.r}
open BoundaryLattice (Chart Separate)
abbrev read (v : Sect P) (t : ℂ) := BoundaryMixed.read D.image u.C (u.A.point t) (v (u.p t))

theorem relation {I : Set ℚ} (hi : Separate I) (g : 0∈I) (Q : Chart u.Y I)
    (q : Extends u B v r) :
    (fun t => read u v t ᵥ* BoundaryDisc.frame u.Y Q.B t)=ᶠ[𝓝[≠] 0] r := by
  obtain ⟨a,_,h⟩ := fixed u B q
  obtain ⟨b,_,k⟩ := q.2
  filter_upwards [lift (c:=c) (max a b) 1 one_pos] with t ht
  obtain ⟨z,hz,hz',_,e⟩ := ht
  rw [pow_one] at e
  rw [←e,atDisc,BoundaryDisc.frame_exp _ _ Q.deck (AlgebraicBundle.Arc.left hz),
     BoundaryDisc.untwist,←vecMul_vecMul]
  have w : value u v z=read u v (Complex.exp (logCoord c z)) ᵥ* u.Y.Y (logCoord c z) :=
    BoundaryTransport.coordinate D.image u.C u.A u.Y hz _
  rw [←w]
  have j : value u v z ᵥ* BoundaryDisc.power Q.B Exponential.turn=value u v z := by
    rw [Q.deck];exact h z ((le_max_left _ _).trans_lt hz')
  exact ((invariant hi g Q.labels j).2 _).trans (k z ((le_max_right _ _).trans_lt hz')).1

theorem meromorphic (q : Extends u B v r) (i : Fin u.C.r) :
    MeromorphicAt (row D.image u.C v i ∘ u.A.point) 0 := by
  obtain ⟨Q⟩ := BoundaryRegular.unramified u.A.toGerm (BoundaryMixed.rational D u.C) u.Y
    (BoundaryLattice.represents_left 0)
  let L := BoundaryDisc.frame u.Y Q.B
  have k := relation u (BoundaryLattice.left_closed 0) (by simp) Q q
  have a : MeromorphicAt (fun t => (r t ᵥ* (L t)⁻¹) i) 0 :=
    MeromorphicAt.fun_sum (s:=Finset.univ) fun j _ => (analyticAt_pi_iff.mp q.1 j).meromorphicAt.mul ((Q.rep.inv Q.unit) j i).meromorphic
  apply a.congr
  filter_upwards [k,BoundaryDisc.near (c:=c)] with t h t'
  have p := (isUnit_iff_isUnit_det _).mp (BoundaryDisc.invertible u.Y Q.B t')
  change read u v t ᵥ* L t=r t at h
  rw [←h,vecMul_vecMul,mul_nonsing_inv (L t) p,vecMul_one]
  rfl

end SharpPeriods.CompactRows
