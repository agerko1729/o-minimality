module

public import PeriodCompactLimits.Span

@[expose] public section

/-!
# No jump in intersections with the endpoint filtration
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



open BoundaryLattice (zero_separate)
variable {W F : Flag P}
abbrev Parallel (W : Flag P) := Hodge.Parallel P.germs fun x v => v∈W x
abbrev Stable (F W : Flag P) := BoundarySpaces.StableDimension (u.Actual Q F) (u.Actual Q W) (u.Limit Q F) (u.Limit Q W)

theorem fixed (w : HodgeFlags.Step D.image W) (p : Parallel W) :
    ∀ᶠ z in 𝓝[≠] 0,u.Actual Q W z=u.Limit Q W := by
  filter_upwards [BoundaryDisc.near (c:=c/e)] with z hz
  exact (BoundaryTransport.untwisted D _ _ _ Q p zero_separate hz).trans
    (BoundaryTransport.limit D _ _ _ Q p zero_separate w).symm

theorem joint {r : ℕ} (A B C : Submodule ℂ (Vec r)) (v : A≤B⊔C)
    (k : KashiwaraNumbers.dim A=KashiwaraNumbers.dim B)
    (h : KashiwaraNumbers.dim (A⊓C)≤KashiwaraNumbers.dim (B⊓C)) :
    Module.finrank ℂ ↥(A⊓C)=Module.finrank ℂ ↥(B⊓C) := by
  have g := Submodule.finrank_mono (show A⊔C≤B⊔C from sup_le v le_sup_right)
  have q := Submodule.finrank_sup_add_finrank_inf_eq A C
  have t := Submodule.finrank_sup_add_finrank_inf_eq B C
  unfold KashiwaraNumbers.dim at k h
  omega

theorem stable (f : HodgeFlags.Step D.image F) (w : HodgeFlags.Step D.image W) (p : Parallel W)
    (j : ∀ᶠ z in 𝓝[≠] 0,u.Actual Q F z≤u.Limit Q F⊔u.Limit Q W) : Stable u Q F W := by
  have a := BoundaryMixed.realizes_frame D u.C u.A.toGerm Q f
  have b := BoundaryMixed.realizes_frame D u.C u.A.toGerm Q w
  filter_upwards [fixed u Q w p,j,KashiwaraRank.fixed a,KashiwaraRank.bounded a b] with z hz v k h
  let X := u.Actual Q F z
  let Y := u.Limit Q F
  let Z := u.Limit Q W
  change KashiwaraNumbers.dim (X⊓u.Actual Q W z)≤KashiwaraNumbers.dim (Y⊓Z) at h
  rw [hz] at h ⊢
  exact joint X Y Z v k h

theorem zero (w : HodgeFlags.Step D.image W) (p : Parallel W) (k : W=⊥) : Stable u Q F W := by
  have r : u.Limit Q W=⊥ := by
    change BoundaryMixed.limit _ _ _ _ _=_
    rw [BoundaryTransport.limit _ _ _ _ Q p zero_separate w]
    change (W (u.cover.p Complex.I)).comap (u.cover.b Complex.I).toLinearMap=⊥
    rw [k,Pi.bot_apply,Submodule.comap_bot,LinearEquiv.ker]
  filter_upwards [fixed u Q w p] with z t
  rw [t,r,inf_bot_eq,inf_bot_eq]

theorem extreme (k : F=⊥ ∨ F=⊤) : Parallel F := by
  apply BettiModel.parallel P.space P.degree P.stable (RelativeBetti.contracts_scheme S).joins
  intro x y γ v
  rcases k with rfl|rfl
  · exact (Move P γ).map_eq_zero_iff
  exact iff_of_true (Submodule.mem_top) (Submodule.mem_top)

end SharpPeriods.CompactLimits
