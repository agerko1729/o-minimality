module

public import PeriodCoframe.Connecting
public import PeriodFiltered.Pair

@[expose] public section

/-!
# Geometric connections on ordinary algebraic differential forms
-/

namespace SharpPeriods.Coframe

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Smooth projective layers and open strata
-/

section Geometric

open Descent SharpPeriods.Lattice
open scoped Classical
attribute [local instance] termsModule

variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L] [Algebra K L]
  {n : ℕ} (Q : Coordinates K L (Fin n))

section Layers

variable {s : ℕ} {ι : Fin s → Type} [∀ i, LinearOrder (ι i)] [∀ i, Fintype (ι i)]
  {B : Cartan.Index (Σ i, Koszul.Face (ι i))} {R : (Σ i, Koszul.Face (ι i)) → Type}
  [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] [∀ j, Algebra L (R j)] [∀ j, IsScalarTower K L (R j)]
  {T : Spread.Family L B R} (o : Ordinary T)

theorem projective (h : Filtered.Projective T) :
    Connecting (K := K) (o.complex Q) Q.x (o.connection Q) ∧ Mixed.Origin (o.connection Q) :=
  ⟨o.connecting Q,o.origin Q (h.origin Q.commuting)⟩

end Layers

variable {ι : Type} [LinearOrder ι] [Fintype ι]

section Single

variable {R : Koszul.Face ι → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] [∀ j, Algebra L (R j)]
  [∀ j, IsScalarTower K L (R j)] {T : Spread.Family L (Koszul.index ι) R} (o : Ordinary T)

theorem proper (X : Proper.Atlas T) :
    Connecting (K := K) (o.complex Q) Q.x (o.connection Q) ∧ Mixed.Origin (o.connection Q) :=
  ⟨o.connecting Q,o.origin Q (.proper (X.full Q.commuting))⟩

theorem basis_exists (X : Proper.Atlas T) :
    ∃ (r : ℕ) (F : Descent.Basis L (o.complex Q).groups.Cohomology r),
      Nonempty (Reduction (K := K) (algebraic T) Q.x ((o.connection Q).matrix F)) := by
  let : Module.Finite L (T.absolute Q.commuting).groups.Cohomology := X.finite Q.commuting
  let F := ((o.model Q.commuting).cohomology).trans
    (Module.finBasis L (T.absolute Q.commuting).groups.Cohomology).equivFun
  exact ⟨_,F,(o.connecting Q).basis F⟩

end Single

section Pairs

variable {R : Filtered.Product (Fin 2) (Koszul.Face ι) → Type} [∀ j, CommRing (R j)]
  [∀ j, Algebra K (R j)] [∀ j, Algebra L (R j)] [∀ j, IsScalarTower K L (R j)]
  (T : Filtered.SmoothPair (K := L) R)

omit [CharZero L] in
theorem ordinary_pair : Ordinary T.family := fun j => (T.smooth j).choose_spec

theorem smooth_pair :
    Connecting (K := K) ((ordinary_pair T).complex Q) Q.x ((ordinary_pair T).connection Q) ∧
      Mixed.Origin ((ordinary_pair T).connection Q) :=
  ⟨(ordinary_pair T).connecting Q,(ordinary_pair T).origin Q (T.origin Q.commuting)⟩

end Pairs

end Geometric

/-!
## Geometric connections on ordinary algebraic differential forms
-/

section Claims

open Descent SharpPeriods.Lattice AlgebraicChart
open scoped Classical
attribute [local instance] termsModule

structure Claims : Prop where
  coframe : ∀ (K R I : Type) [Field K] [CharZero K] [CommRing R] [Algebra K R] [Fintype I] (P : Coordinates K R I),
    ∃ e : ∀ n, DeRham.Omega K R n ≃ₗ[R] Proper.Ω I R n,
      ∀ n z, (e (n+1) (DeRham.d K R n z)).val = Cartan.exterior P.frame (e n z).val
  canonical : ∀ (K L J : Type) [Field K] [Field L] [CharZero K] [CharZero L] [Algebra K L] [Fintype J]
    (B : Cartan.Index J) (R : J → Type) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] [∀ j, Algebra L (R j)]
    [∀ j, IsScalarTower K L (R j)] (T : Spread.Family L B R) (o : Ordinary T) (n : ℕ) (Q : Coordinates K L (Fin n)),
    (∃! C : Connection Q.calculus (o.complex Q).groups.Cohomology, Connecting (K := K) (o.complex Q) Q.x C) ∧
    (Mixed.Origin (T.connection Q.commuting) → Mixed.Origin (o.connection Q))
  branches : ∀ (n a r : ℕ) (A : Affine n a) (S : Point.Component A) (P : Point.Equation A r)
    (s : ℕ) (ι : Fin s → Type) [∀ i, LinearOrder (ι i)] [∀ i, Fintype (ι i)]
    (B : Cartan.Index (Σ i, Koszul.Face (ι i))) (R : (Σ i, Koszul.Face (ι i)) → Type)
    [∀ j, CommRing (R j)] [∀ j, Algebra ℂ (R j)] [∀ j, Algebra S.K (R j)] [∀ j, IsScalarTower ℂ S.K (R j)]
    (T : Spread.Family S.K B R), General.Semialgebraic A → Filtered.Projective T → Ordinary T →
    Reduction (K := ℂ) (algebraic T) (parameter S).x (P.atPoint S) → GraphsOn A P.localMatrix 1

theorem verified : Claims where
  coframe _ _ _ _ _ _ _ _ P := ⟨P.forms,fun _ => P.derivative⟩
  canonical _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o _ Q := ⟨o.existsUnique Q,o.origin Q⟩
  branches _ _ _ _ S P _ _ _ _ _ _ _ _ _ _ _ ha hp ho X := unrestricted S ho P ha (hp.origin S.commutes) X

end Claims

end
end SharpPeriods.Coframe
