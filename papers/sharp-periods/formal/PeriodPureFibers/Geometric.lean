module

public import PeriodPureFibers.Polarization

@[expose] public section

/-! # Intrinsic real structure and the Hodge condition at a geometric point -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureFibers
open AlgebraicBundleCech PureForms PureCech Schemes CoverIndependence LocalPeriods

open PureDegeneration

theorem smooth {S X : Space} (p : X ⟶ S) (x : Point S) [Smooth p.left] :
    Smooth (pr₂ p x).left := inferInstanceAs (Smooth (pullback.snd p.left x.left))

theorem compact {S X : Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (x : Point S)
    [CompactSpace X.left] : CompactSpace (pull p x).left :=
  RelativeBetti.IntegralChains.compact (Y:=Schemes.fiber p x) (Schemes.inclusion p x)

attribute [local instance] smooth compact joint_smooth joint_mono

variable {S : Space} [Smooth S.hom] (P : GeometricPeriods.Pair S) (x : Point S)
  [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left]

abbrev geometric : ℤ → Submodule ℂ (P.space.V P.degree x) := flag P.p P.i x P.degree

/-- The real structure and all integral conditions use the
lattice of classes integral on the actual integral cycles. -/
def Conclusion := Strict P.p P.i x ∧
  Nonempty (Polarized (P.lattice.full x) P.degree (geometric P x)) ∧
  ∀ j,IsCompl (geometric P x j) ((geometric P x ((P.degree:ℤ)+1-j)).comap (MixedStrictness.starV P x))

omit [Smooth (P.i ≫ P.p).left] in
theorem conclusion (hs : Strict P.p P.i x) (hf : Polarizable P.p P.i x P.degree) :
    Conclusion P x := by
  obtain ⟨A⟩ := hf
  exact ⟨hs,⟨A⟩,A.opposed⟩

theorem zero_weight (hk : P.degree = 0) :
    Nonempty (Polarized (P.lattice.full x) P.degree (geometric P x)) ∧
      ∀ j, IsCompl (geometric P x j) ((geometric P x ((P.degree:ℤ)+1-j)).comap (MixedStrictness.starV P x)) := by
  have h : Polarizable P.p P.i x P.degree := hk.symm ▸ degree_zero P.p P.i x
  obtain ⟨A⟩ := h
  exact ⟨⟨A⟩,A.opposed⟩

theorem of_rows {m} {C : Cover (pull P.p x) m} (T : Regions C (pullMap P.p x P.i))
    (h : ∀ k n : ℕ,2*n ≠ k → RowExact (diagram T (pr₂ P.p x)) k n) : Conclusion P x := by
  obtain ⟨hs,hf⟩ := rows P.p P.i x T h
  exact conclusion P x hs (hf _)

end SharpPeriods.PureFibers
