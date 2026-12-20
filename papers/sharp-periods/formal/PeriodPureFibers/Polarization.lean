module

public import PeriodPureFibers.Fiber
public import PeriodPureDegeneration

@[expose] public section

/-! # Purity and integral polarizability of diagonal fibers and zeroth cohomology -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureFibers
open AlgebraicBundleCech PureForms PureCech Schemes CoverIndependence LocalPeriods
variable {S X Y : Space} (p : X ⟶ S) (b : Y ⟶ X) (x : Point S)

open PureDegeneration
variable [LocallyOfFiniteType S.hom] [IsClosedImmersion b.left]
  [Smooth (pr₂ p x).left] [Smooth (pr₂ (b ≫ p) x).left]
  [IsSeparated (pr₂ p x).left] [CompactSpace (pull p x).left]
attribute [local instance] joint_smooth joint_mono

abbrev lattice (k : ℕ) : Set (classes p b x k) := RelativeBetti.lattice (Schemes.actual p b x) k

omit [Smooth (pr₂ (b ≫ p) x).left] [IsSeparated (pr₂ p x).left] in
theorem full (k : ℕ) : Hodge.Full (lattice p b x k) := by
  have h : ∀{U V : Space} (q : U ⟶ V) [Smooth q.left],LocallyOfFiniteType q.left :=
    fun _ _ => inferInstance
  have : LocallyOfFiniteType (Schemes.fiber p x).hom := h (pr₂ p x)
  have : CompactSpace (Schemes.fiber p x).left := inferInstanceAs (CompactSpace (pull p x).left)
  have : Module.Finite ℤ (RelativeBetti.HZ (Schemes.actual p b x) k) :=
    RelativeBetti.IntegralChains.finite_closed (fiberMap p x b) k
  exact RelativeBetti.full _ k

abbrev Polarizable (k : ℕ) := Nonempty (Polarized (full p b x k) k (flag p b x k))

theorem degree_zero : Polarizable p b x 0 := by
  refine diagonal_polarized (full p b x 0) (flag p b x 0) 0 fun j => ?_
  split
  · exact (limits p b x _).2.1 j (by omega)
  exact (limits p b x _).2.2 j (by omega)

variable {m} {C : Cover (pull p x) m} (T : Regions C (pullMap p x b))
  (E : AffineRings.Layout (T.covering (pr₂ p x)).cochains)

include E in
theorem diagonal (h : Diagonal (filtration (diagram T (pr₂ p x)))) :
    Strict p b x ∧ ∀ k,Polarizable p b x k := by
  refine ⟨(strict_on _ _ T).mpr (strict_diag _ h),fun k => ?_⟩
  unfold Polarizable
  rw [computed p b x T E k]
  exact polarizable _ _ h (PureForms.bounded _ k) _

theorem rows (h : ∀ k n : ℕ,2*n ≠ k → RowExact (diagram T (pr₂ p x)) k n) :
    Strict p b x ∧ ∀ k,Polarizable p b x k :=
  diagonal p b x T (layout (pr₂ p x) _ T) ((diagonal_iff _).mpr h)

end SharpPeriods.PureFibers
