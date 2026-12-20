module

public import PeriodRelativeBetti.Derived

@[expose] public section

/-!
# Intrinsic integral, complex and flat Betti comparison for scheme pairs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open AlgebraicGeometry CategoryTheory Set Filter
open scoped Schemes Topology AlgebraicGeometry

/-- The algebraic hypotheses imply finite generation and the existence
of the lattice. Local topological triviality is required on the base
where the flat system is used. -/
structure Claims : Prop where
  coefficients : ∀ (P : TopPair.{0}) (k : ℕ),
    Nonempty (cohom ℂ P k ≃ₗ[ℂ] Cohomology P k) ∧
      (identify P k) '' range (coefficientClass P k) = lattice P k ∧
      (Module.Finite ℤ (HZ P (k-1)) →
        ∀ z : cohom ℤ P k, coefficientClass P k z = 0 ↔ z ∈ Submodule.torsion ℤ (cohom ℤ P k))
  finite : ∀ (S X Y : Schemes.Space) [LocallyOfFiniteType S.hom] [LocallyOfFiniteType X.hom]
    [CompactSpace X.left] (p : X ⟶ S) (f : Y ⟶ X) [IsClosedImmersion f.left] (k : ℕ),
    (family p f).IntegralFinite k
  system : ∀ (S X Y : Schemes.Space) [LocallyOfFiniteType S.hom] [LocallyOfFiniteType X.hom]
    [CompactSpace X.left] (p : X ⟶ S) (f : Y ⟶ X) [IsClosedImmersion f.left] (k : ℕ),
    (family p f).Trivializes →
      ((family p f).rule k).System ∧ Nonempty (Hodge.LatticeSystem ((family p f).rule k).atPoint) ∧
        Nonempty ((family p f).cochainSheaves.homology k ≅ ((family p f).rule k).sheaf)
  endpoint : ∀ (S X Y : Schemes.Space) [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X) (k : ℕ),
    (family p f).Trivializes → ∀ (x y : Schemes.Point S) (γ : Path x y)
      (a : Schemes.betti p f x k) (b : Schemes.betti p f y k),
      Schemes.Travels p f k γ a b ↔ ∃! z : ∀ i, Schemes.betti p f (γ i) k,
        (family p f).Carries k γ z ∧
          (family p f).atTime k γ z 0 γ.source = a ∧ (family p f).atTime k γ z 1 γ.target = b
  comparison : ∀ (S X Y : Schemes.Space) [Smooth S.hom] [LocallyOfFiniteType X.hom]
    [CompactSpace X.left] (p : X ⟶ S) (f : Y ⟶ X) [IsClosedImmersion f.left] (k : ℕ)
    (h : (family p f).Trivializes) (M : S.left.Modules)
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (D : AlgebraicBundle.Connection M)
    (d : ℤ) (e : AnalyticDR.Realizes D (sheaf p f k) d),
      (∀ (O : S.left.Opens) (a : Γ(M,O)) (x : Schemes.Point S) (z : Schemes.betti p f x k),
        (dual p f k D h e x z).eval a = (fromDerived p f k D h e).sectionClass a x z) ∧
      (∀ (x y : Schemes.Point S) (γ : Path x y) (w : ∀ i, Schemes.betti p f (γ i) k),
        AlgebraicBundle.Along D γ (fun i => dual p f k D h e (γ i) (w i)) ↔
          ∀ i j, Variation.Paths.includeClass p f k γ i rfl (w i) =
            Variation.Paths.includeClass p f k γ j rfl (w j))

theorem verified : Claims where
  coefficients P k := ⟨⟨identify P k⟩,cohomology_lattice P k,fun h => letI := h; torsion_kernel P k⟩
  finite _ _ _ _ _ _ p f _ k := finite_fibers p f k
  system S _ _ _ _ _ p f _ k h :=
    ⟨(family p f).system k h (contracts_scheme S).joins,⟨integralSystem p f k h⟩,
      ⟨(family p f).cohomologySheaf k h (contracts_scheme S)⟩⟩
  endpoint _ _ _ _ p f k h _ _ γ a b := (family p f).endpoint k γ h a b
  comparison _ _ _ _ _ _ p f _ k h _ _ _ D _ e :=
    ⟨fun _ a x z => eval_class p f k D h e a x z,fun _ _ γ w => parallel_iff p f k D h e γ w⟩

end SharpPeriods.RelativeBetti
