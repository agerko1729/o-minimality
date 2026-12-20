module

public import PeriodRelativeBettiDisc.Germs
public import PeriodRelativeBettiDisc.FieldPoint
public import PeriodSchemes.Finite

@[expose] public section

/-!
# A meromorphic germ eventually has the locally closed memberships of its generic point
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.DiscMonodromy

open scoped BigOperators

open Set Filter Function CategoryTheory AlgebraicGeometry AlgebraicBundle CurveTest
open scoped Classical Topology Schemes CurveTest.DiscGerm

variable {A L : Type} [CommRing A] [Algebra ℂ A] [Field L] [Algebra ℂ L]

theorem basic (p : A →ₐ[ℂ] L) (a : A) :
    (Schemes.specMap p).left (IsLocalRing.closedPoint L) ∈ PrimeSpectrum.basicOpen a ↔ p a ≠ 0 := by
  change p a ∉ IsLocalRing.maximalIdeal L ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot,Ideal.mem_bot]

variable [Algebra.FiniteType ℂ A]

theorem matches_open (G : Germ A) {W : Set (PrimeSpectrum A)} (hw : IsOpen W) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), (Schemes.specMap (G.point z)).left (IsLocalRing.closedPoint ℂ) ∈ W ↔
      (Schemes.specMap G.germ).left (IsLocalRing.closedPoint DiscGerm.K) ∈ W := by
  let _ := Algebra.FiniteType.isNoetherianRing ℂ A
  obtain ⟨s,hs⟩ := Schemes.finite_basic hw
  have h (a : A) : ∀ᶠ z in 𝓝[≠] (0:ℂ), G.point z a ≠ 0 ↔ G.germ a ≠ 0 := by
    by_cases ha : G.germ a = 0
    · filter_upwards [(G.germ_rep a).eq DiscGerm.Rep.zero ha] with z hz
      simp [ha,hz]
    filter_upwards [(G.germ_rep a).ne ha] with z hz
    exact iff_of_true hz ha
  filter_upwards [eventually_all.mpr (fun a : s => h a)] with z hz
  refine (hs _).trans (Iff.trans ?_ (hs _).symm)
  refine exists_congr fun a => and_congr_right fun ha => ?_
  exact (basic _ a).trans ((hz ⟨a,ha⟩).trans (basic _ a).symm)

variable {T : Schemes.Space} (U : Op T) [Algebra.FiniteType ℂ (Op.ring U)] (G : Germ (Op.ring U))
  {W : Set T.left}

theorem agrees_open (hw : IsOpen W) : ∀ᶠ z in 𝓝[≠] (0:ℂ), Schemes.origin (Op.point U (G.point z)) ∈ W ↔
    (FieldPoint.ofMap U G.germ).center ∈ W :=
  matches_open G (hw.preimage (Op.chart U).enter.left.continuous)

theorem locally_closed (hw : IsLocallyClosed W) : ∀ᶠ z in 𝓝[≠] (0:ℂ),
    Schemes.origin (Op.point U (G.point z)) ∈ W ↔ (FieldPoint.ofMap U G.germ).center ∈ W := by
  obtain ⟨E,F,hE,hF,rfl⟩ := hw
  filter_upwards [agrees_open U G hE,agrees_open U G hF.isOpen_compl] with z he hf
  exact and_congr he (not_iff_not.mp hf)

end SharpPeriods.RelativeBetti.DiscMonodromy
