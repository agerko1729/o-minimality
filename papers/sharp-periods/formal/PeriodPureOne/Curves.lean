module

public import PeriodPureOne.Elliptic
public import PeriodPureHyperHodge
public import PeriodPureCompact

@[expose] public section

/-! # A dimension criterion for purity and the canonical Riemann form in rank two. -/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureOne
open AlgebraicBundleCech Schemes Cycles.Transport Deligne
open PureDegeneration PureFibers PureHyperHodge PureTwoRows PureCech
attribute [local instance] PureAtlas.smooth PureFibers.smooth PureFibers.compact joint_smooth
variable {X Y : Space} (p : X ⟶ affine ℂ) (b : Y ⟶ X)
  [IsClosedImmersion b.left] [AlgebraicGeometry.Smooth p.left] [AlgebraicGeometry.Smooth (b ≫ p).left]
  [IsSeparated p.left] [CompactSpace X.left] [CompactSpace (Point X)]

abbrev halfRank := Module.finrank ℂ (Dual (b:=b) p 1 idPoint) = 2*Module.finrank ℂ (canonical p b 1 1)
abbrev opposed (k : ℕ) := Opposed (PureAtlas.full p b k) k (canonical p b k)
abbrev principal := ∃!B,IntegralArea (PureAtlas.full p b 1) B ∧
  PureRotation.Riemann (PureAtlas.full p b 1) (canonical p b 1 1) B

theorem dimension : 2*Module.finrank ℂ (canonical p b 1 1) ≤ Module.finrank ℂ (Dual (b:=b) p 1 idPoint) := by
  have := RationalHodge.finite (PureAtlas.full p b 1)
  rw [←double _ _ (PureReality.canonical p b)]
  exact Submodule.finrank_le _

theorem criterion : opposed p b 1 ↔ halfRank p b :=
  opposition _ _ (bounded p b 1).2.1 (bounded p b 1).2.2 (PureReality.canonical p b)

theorem rank_two (r : Module.finrank ℂ (Dual (b:=b) p 1 idPoint)=2)
    (s : Module.finrank ℂ (canonical p b 1 1)=1) : principal p b ∧ Ready p b 1 := by
  have h := elliptic (PureAtlas.full p b 1) _ r s (PureReality.canonical p b)
  obtain ⟨B,_,t⟩ := h.exists
  exact ⟨h,⟨t.polarization _ (bounded p b 1).2.1 rfl (bounded p b 1).2.2⟩⟩

structure Pure (g : ℕ) : Prop where
  strict : PureFibers.strict p b
  numbers : Numbers p b g
  opposed : ∀k,opposed p b k
  tate : ∀k,k≠1 → Ready p b k

theorem curve {g : ℕ} (c : Numbers p b g) (s : PureFibers.strict p b) : Pure p b g := by
  have h : ∀k,k≠1 → Ready p b k := by
    intro k hk
    rcases k with _ | _ | _ | n
    · exact PureHyperHodge.zero p b
    · contradiction
    · exact PureHyperHodge.two p b c
    exact PureHyperHodge.higher p b c (by omega)
  refine ⟨s,c,fun k => ?_,h⟩
  by_cases e : k=1
  · subst k
    exact (criterion p b).mpr (by unfold halfRank; rw [c.forms,c.rank]; rfl)
  exact (h k e).some.opposed

theorem genus_one (c : Numbers p b 1) (s : PureFibers.strict p b) : principal p b ∧ Curve p b 1 := by
  obtain ⟨a,t⟩ := rank_two p b (c.rank 1) c.forms
  exact ⟨a,PureHyperHodge.all p b c s t⟩

end SharpPeriods.PureOne
