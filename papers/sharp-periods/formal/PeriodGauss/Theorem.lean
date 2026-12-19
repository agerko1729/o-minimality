module

public import PeriodDescent.Theorem
public import PeriodGauss.Connecting
public import PeriodGauss.Finite

@[expose] public section

/-!
# The characteristic-zero cochain criterion
-/

namespace SharpPeriods.Gauss

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Gauss–Manin subquotients and period graph regularity
-/

section Origin

open SharpPeriods.Lattice Descent Horizontal.Principal AlgebraicChart

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
  {n a r d : ℕ} {D : Calculus K (Fin n)} (B : Descent.Connection D M)

/-- An integral cochain model of geometric origin. All differential
identities in the input are in characteristic zero. -/
def Origin : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V) (C : Groups K V) (S : Subring K) (Λ : Submodule S V)
    (L : Lift C D), C.Finite S Λ ∧ Nonempty (Subquotient L.connection B) ∧
      ∃ (s : ℕ) (J : Type) (degree : J → Fin s) (R : J → Type) (_ : ∀ j, CommRing (R j))
        (A : Type) (_ : CommRing A) (X : ∀ j, Coordinates A (R j)) (T : Charts L Λ degree R), T.Ordinary X

variable {B} [Algebra (FunctionField n) K] (E : Descent.Basis (FunctionField n) K d) (hD : Extends D ordinary)
  (F : Descent.Basis K M r)

include E hD in
theorem Origin.arithmetic (h : Origin B) : B.Arithmetic F := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap (FunctionField n) K).injective
  obtain ⟨_,_,_,C,S,Λ,L,hf,⟨N⟩,_,_,_,_,_,_,_,X,T,ho⟩ := h
  let : Module.Finite K C.Cohomology := hf.dimension
  let H := (Module.finBasis K C.Cohomology).equivFun
  exact N.arithmetic H F E hD (T.arithmetic X E hD H ho hf)

variable [Module (FunctionField n) M] [IsScalarTower (FunctionField n) K M]
  {A : Affine n a} {G : Generic D A} (T : ∀ i, Entries G (B.matrix F i))

include E in
theorem Origin.intrinsic (h : Origin B) (hg : G.Generates) : Intrinsic A (actual T) :=
  ⟨d,K,M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,D,G,E,B,F,T,
    hg,h.arithmetic E G.liftDeriv F,rfl⟩

include E in
theorem Origin.open_graph (h : Origin B) (hg : G.Generates) : Regular A (actual T) ∧ PrincipalGraphs A (actual T) :=
  (h.intrinsic E F T hg).open_graph

end Origin

/-!
## The characteristic-zero cochain criterion
-/

section Claims

open SharpPeriods.Lattice Descent Horizontal.Principal AlgebraicChart

variable {n a r : ℕ} (A : Affine n a) (Y : LocalCoeffs n a r)

/-- The regular entries of a differential module arising from
the integral cochain presentation. -/
def Geometric : Prop :=
  ∃ (d : ℕ) (K M : Type) (_ : Field K) (_ : Algebra (FunctionField n) K)
    (_ : AddCommGroup M) (_ : Module K M) (_ : Module (FunctionField n) M)
    (_ : IsScalarTower (FunctionField n) K M) (D : Calculus K (Fin n)) (G : Generic D A)
    (_ : Descent.Basis (FunctionField n) K d) (B : Descent.Connection D M)
    (F : Descent.Basis K M r) (T : ∀ i, Entries G (B.matrix F i)), G.Generates ∧ Origin B ∧ actual T = Y

theorem Geometric.intrinsic {A : Affine n a} {Y : LocalCoeffs n a r} (h : Geometric A Y) : Intrinsic A Y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,E,_,F,T,g,ha,rfl⟩ := h
  exact ha.intrinsic E F T g

structure Claims : Prop where
  coordinates : ∀ (C R : Type) [CommRing C] [CommRing R] (A : Coordinates C R) (s : Set (Fin A.m))
    (h : A.Smooth s) (i : ↥(sᶜ)) (p : ℕ), p.Prime → ∀ x, ∃ y : R, (h.lift i).op^[p] x = p • y
  arithmetic : ∀ (n d r : ℕ) (K M : Type) [Field K] [Algebra (FunctionField n) K] [AddCommGroup M] [Module K M]
    (D : Calculus K (Fin n)) (_ : Descent.Basis (FunctionField n) K d) (B : Descent.Connection D M)
    (F : Descent.Basis K M r), Extends D ordinary → Origin B → B.Arithmetic F
  graphs : ∀ n a r (A : Affine n a) (Y : LocalCoeffs n a r), Geometric A Y → Regular A Y ∧ PrincipalGraphs A Y

theorem verified : Claims where
  coordinates _ _ _ _ _ _ h i _ hp x := h.divisible i hp x
  arithmetic _ _ _ _ _ _ _ _ _ _ E _ F hD h := h.arithmetic E hD F
  graphs _ _ _ _ _ h := h.intrinsic.open_graph

end Claims

end
end SharpPeriods.Gauss
