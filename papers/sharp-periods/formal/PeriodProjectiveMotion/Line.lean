module

public import PeriodProjectiveMotion.Actual

@[expose] public section

/-!
# The Hodge filtration of a rational pure space of dimension at most one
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


open DeligneGeometry (Mixed)
theorem cut {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (N : Mixed L) (k : ℤ)
    (s : N.prev k=⊥) (t : N.W k=⊤) (a : Module.finrank ℂ V≤1) (p : ℤ) :
    N.F p=if 2*p≤k then ⊤ else ⊥ := by
  have := RationalHodge.finite N.full
  have b := DeligneDimension.balance N k p
  change N.W (k-1)=⊥ at s
  rw [s,t] at b
  simp only [KashiwaraNumbers.jump,inf_bot_eq,inf_top_eq] at b
  simp only [KashiwaraNumbers.dim,finrank_bot,finrank_top] at b
  split_ifs with j
  · have r := Submodule.finrank_mono (N.down (show p≤k+1-p by omega))
    apply Submodule.eq_top_of_finrank_eq
    omega
  have r := Submodule.finrank_mono (N.down (show k+1-p≤p by omega))
  apply Submodule.finrank_eq_zero.mp
  omega

open DeligneStrata (Structure W F)
variable [Smooth S.hom] {P : Pair S} (N : Structure P)
structure Line : Prop where
  neg : ∀ x,(N x).prev P.degree=⊥
  pos : ∀ x,(N x).W P.degree=⊤
  rank : ∀ x,Module.finrank ℂ (MixedComparison.V P x)≤1

namespace Line
variable {N} (h : Line N)
include h

theorem bottom {j : ℤ} (t : j<P.degree) : W N j=⊥ := by
  funext x
  exact bot_unique (((N x).up (show j≤(P.degree:ℤ)-1 by omega)).trans (h.neg x).le)
theorem upper {j : ℤ} (t : (P.degree:ℤ)≤j) : W N j=⊤ :=
  funext fun x => top_unique ((h.pos x).ge.trans ((N x).up t))
theorem filt (j : ℤ) : F N j=if 2*j≤(P.degree:ℤ) then ⊤ else ⊥ := by
  funext x
  have k := cut (N x) _ (h.neg x) (h.pos x) (h.rank x) j
  split_ifs at k ⊢ <;> exact k

theorem alt (j : ℤ) : W N j=⊥ ∨ W N j=⊤ :=
  (lt_or_ge j P.degree).imp (fun t => h.bottom t) (fun t => h.upper t)
theorem narrow : LogarithmicFlags.Narrow (F N) := by
  intro p
  by_cases j : 2*p≤(P.degree:ℤ)
  · rw [h.filt,ite_eq_left j];exact Or.inl fun _ => rfl
  right
  rw [h.filt,ite_eq_right (show ¬2*(p+1)≤(P.degree:ℤ) by omega)]
  exact fun _ => rfl
end Line

end SharpPeriods.ProjectiveMotion
