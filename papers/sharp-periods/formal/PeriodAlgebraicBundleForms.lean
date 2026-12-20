module

public import PeriodAlgebraicBundleForms.Diagram

@[expose] public section

/-! # Canonical finite-dimensional Gauss–Manin systems on ordinary diagrams -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleForms

attribute [local instance] Coframe.termsModule seriesModule

theorem finiteType {L R : Type} [Field L] [CommRing R] [Algebra L R] (P : Spread.Local L R) : Algebra.FiniteType L R := by
  let f : MvPolynomial (Fin P.patch.m) L →ₐ[L] R :=
    { P.patch.poly with commutes' := P.scalar }
  exact Algebra.FiniteType.of_surjective f P.onto

variable {K L J : Type} [Field K] [Field L] [CharZero K] [CharZero L] [Algebra K L] [Fintype J]
    {B : Cartan.Index J} {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
    [∀ j, Algebra L (R j)] [∀ j, IsScalarTower K L (R j)] {T : Spread.Family L B R}
    (o : Coframe.Ordinary T) {n : ℕ} (Q : Coframe.Coordinates K L (Fin n))

omit [CharZero K] [∀ j, Algebra K (R j)] [∀ j, IsScalarTower K L (R j)] in
theorem ordinary : Module.Finite L (o.complex Q).groups.Cohomology := by
  let _ (j) := finiteType (T.patch j).toLocal
  exact Diagram.ordinary Q o

/-- A system of ordinary algebraic forms represents all the classes.
The connecting map gives its connection matrix. -/
theorem reduction :
    ∃ (r : ℕ) (F : Descent.Basis L (o.complex Q).groups.Cohomology r),
      Nonempty (Coframe.Reduction (K := K) (Coframe.algebraic T) Q.x ((o.connection Q).matrix F)) := by
  let _ := ordinary o Q
  let F := (Module.finBasis L (o.complex Q).groups.Cohomology).equivFun
  exact ⟨_,F,(o.connecting Q).basis F⟩

end SharpPeriods.AlgebraicBundleForms


end

/-! ## Finite-dimensional algebraic de Rham cohomology on finite coordinate diagrams -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleForms

attribute [local instance] seriesModule Coframe.termsModule

structure Claims : Prop where
  affine : ∀ (K R I : Type) [Field K] [CharZero K] [CommRing R] [Algebra K R] [Fintype I] [Algebra.FiniteType K R],
    Coframe.Coordinates K R I → Nonempty (Representation K (Coframe.Series K R) Coframe.differential)
  diagram : ∀ (J K : Type) [Fintype J] [Field K] [CharZero K] (B : Cartan.Index J) (R I : J → Type)
    [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] [∀ j, Fintype (I j)] [∀ j, Algebra.FiniteType K (R j)]
    (T : Coframe.Diagram K B R) (h : T.Complex), (∀ j, Coframe.Coordinates K (R j) (I j)) → Module.Finite K h.groups.Cohomology
  matrix : ∀ (K L J : Type) [Field K] [Field L] [CharZero K] [CharZero L] [Algebra K L] [Fintype J]
    (B : Cartan.Index J) (R : J → Type) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
    [∀ j, Algebra L (R j)] [∀ j, IsScalarTower K L (R j)] (T : Spread.Family L B R)
    (o : Coframe.Ordinary T) n (Q : Coframe.Coordinates K L (Fin n)),
    Module.Finite L (o.complex Q).groups.Cohomology ∧
    ∃ (r : ℕ) (F : Descent.Basis L (o.complex Q).groups.Cohomology r),
      Nonempty (Coframe.Reduction (K := K) (Coframe.algebraic T) Q.x ((o.connection Q).matrix F))

theorem verified : Claims where
  affine _ _ _ _ _ _ _ _ _ P := affine P
  diagram _ _ _ _ _ _ _ _ _ _ _ _ _ h P := Diagram.finite h P
  matrix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o _ Q := ⟨ordinary o Q,reduction o Q⟩

end SharpPeriods.AlgebraicBundleForms
