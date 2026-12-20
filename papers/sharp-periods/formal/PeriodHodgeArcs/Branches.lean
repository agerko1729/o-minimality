module

public import PeriodHodgeArcs.Roots
public import PeriodHodgeRoots.Theorem

@[expose] public section

/-!
# All geometric sheets have meromorphic lifts after a common power substitution
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeArcs

open HodgeCurves RationalEtale RationalFunctions
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R}
  (T : Table t) (γ : ℂ → V n)

def Arc (x : ℂ → Pt R) : Prop := ∀ b : R,MeromorphicAt (fun z => x z b) 0

theorem branches (h : Curve T γ) :
    ∃ D : Sheets T γ,∀ i,Arc (fun z => D.x z i) := by
  obtain ⟨a,hp⟩ := primitive T γ h
  have hr (i) : HodgeCurves.Rational (equation T γ a i) := by
    have hu := rational_coordinates T γ a (a^T.m) h i
    exact extension.mpr ⟨fun z => (hu.1 z).neg,hu.2.neg⟩
  obtain ⟨e,v,he,hv,eq⟩ := HodgeRoots.enumerate _ hr
  have good := (HodgeRoots.powersNE he).eventually ((h.inside.and hp).filter_mono (nhdsNE_le_cofinite 0))
  let Q (z : ℂ) (x : Fin T.m → Pt R) :=
    (∀ i,coords t (x i) = γ (z^e) ∧ x i a = v z i) ∧ (T.mat x).det ≠ 0
  have hw : ∀ᶠ z in 𝓝[≠] 0,∃ x,Q z x := (good.and eq).mono fun z hz =>
    ordering T γ a hz.1.1 hz.1.2 hz.2
  let x (z : ℂ) := if e : ∃ x,Q z x then e.choose else hw.exists.choose_spec.choose
  have hb : ∀ᶠ z in 𝓝[≠] 0,Q z (x z) := hw.mono fun z hz => by
    rw [show x z = hz.choose from dite_eq_left hz]
    exact hz.choose_spec
  have hm (i) : Arc (fun z => x z i) := by
    intro b
    have u : MeromorphicAt (fun z => ∑ j,coordinates T γ a b (z^e) j * v z i ^ j.val) 0 :=
      MeromorphicAt.fun_sum fun j _ => ((power he).mpr ((rational_coordinates T γ a b h j).1 0)).mul ((hv i).pow _)
    apply u.congr
    filter_upwards [good,hb] with z hz hu
    rw [← (hu.1 i).2]
    exact (evaluation T γ a b hz.1 hz.2 (hu.1 i).1).symm
  let D : Sheets T γ := ⟨e,he,x,(good.and hb).mono fun z hz =>
    ⟨hz.1.1,fun i => (hz.2.1 i).1,hz.2.2⟩,fun i j => hm i (T.b j)⟩
  exact ⟨D,hm⟩

end SharpPeriods.HodgeArcs
