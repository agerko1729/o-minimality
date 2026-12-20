module

public import PeriodCompactLimits.Rank
public import PeriodDeligneSystems

@[expose] public section

/-!
# Presentation of an effective two-weight geometric variation
-/

noncomputable section

namespace SharpPeriods.CompactLimits

open Set Function Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods PureCup RegularSections
open Schemes (Space Point along)
open DeligneCech (points)
open Hodge (Vec)
open MixedComparison (V)
open AlgebraicBundle (Op)
open CompactRows (Motion High value Extends Move line Regular)
open HodgeWeights (Flag)
open BoundaryInvariance (Frame)
open Matrix
open scoped Classical Schemes Topology AffineRings
set_option autoImplicit false
variable {S X : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}
variable {d : ℤ} {D : PerversePeriods.Realization P d} {c : ℝ} (u : Frame D c)
  {ι : Type} [Fintype ι] (b : ι → Sect P) (B : Motion P X n)
  {e : ℕ} {he : 0<e} (Q : u.Chart he {0})



open DeligneStrata (Structure)
open DeligneSystems (Admissible Realized Identifies index)
variable (M : Structure P)

structure Model : Prop where
  effective : ∀ x,DeligneEffective.Effective (M x)
  top : ∀ x,(M x).W 1=⊤
  bottom : ∀ x,(M x).W 0=Endpoints B x
  hodge : DeligneStrata.F M 1=span b
  regular : ∀ i,∀ (d : ℤ) (D : PerversePeriods.Realization P d),Regular B (b i) D

namespace Model
variable {b B M} (a : Model b B M)
include a
section
omit [Fintype ι]
theorem down {p : ℤ} (h : p≤0) : DeligneStrata.F M p=⊤ :=
  funext fun x => (a.effective x).flag (M x) false h
theorem up {p : ℤ} (h : 1<p) : DeligneStrata.F M p=⊥ := by
  funext x
  have j := DeligneDimension.vanishes (M x) (a.effective x) 1 h
  change (M x).F p⊓(M x).W 1=⊥ at j
  rwa [a.top,inf_top_eq] at j
theorem low {i : ℤ} (h : i<0) : DeligneStrata.W M i=⊥ :=
  funext fun x => (a.effective x).low (M x) h
theorem high {i : ℤ} (h : 0< i) : DeligneStrata.W M i=⊤ :=
  funext fun x => top_unique ((a.top x).symm.le.trans ((M x).up (by omega)))
theorem disjoint : DeligneStrata.F M 1⊓DeligneStrata.W M 0=⊥ :=
  funext fun x => (a.effective x).neutral (M x) false one_pos
theorem large {i : ℤ} (h : 0≤ i) (x : Point S) : Endpoints B x≤(M x).W i :=
  (a.bottom x).symm.le.trans ((M x).up h)
theorem continuation (i : ι) : ∃ r,Extends u B (b i) r := (a.regular i _ D).2 c u

end

theorem intersection {i p : ℤ} (w : HodgeFlags.Step D.image (DeligneStrata.W M i))
    (f : HodgeFlags.Step D.image (DeligneStrata.F M p)) (q : Parallel (DeligneStrata.W M i)) :
    Stable u Q (DeligneStrata.F M p) (DeligneStrata.W M i) := by
  by_cases k : i<0
  · exact zero u Q w q (a.low k)
  apply stable u Q f w q
  by_cases j : p=1
  · subst p
    exact images u b B Q (a.continuation u) a.hodge f w (a.large (by omega))
  have h : Parallel (DeligneStrata.F M p) := extreme (by
    rcases lt_or_gt_of_ne j with m|m
    · exact Or.inr (a.down (by omega))
    exact Or.inl (a.up m))
  exact (fixed u Q f h).mono fun _ g => g.le.trans le_sup_left

theorem free {l d' : ℕ} {T : MixedFlags.System P l (index d')} (k : Identifies M d' l T)
    (h : MixedFlags.Accepted T D) : u.Free T Q := by
  apply (BoundaryMixed.rank_iff T D _ _ Q h).mpr
  intro i p
  have w := BoundaryMixed.weight T h i
  have f := h.filtered.step p
  have s := h.parallel i
  rw [k.1] at w s
  rw [k.2.1] at f
  rw [k.1,k.2.1]
  exact a.intersection u Q w f s
end Model

end SharpPeriods.CompactLimits
