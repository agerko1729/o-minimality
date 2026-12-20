module

public import PeriodRelativeBetti.QuasiCompact
public import PeriodRelativeBetti.Schemes
public import PeriodRelativeBetti.Integral

@[expose] public section

/-!
# Finite generation of relative Betti homology on every algebraic fiber
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry
open Cycles.Transport
open scoped Classical Schemes

namespace IntegralChains

theorem finite_pair (P : TopPair.{0}) (h : FiniteType P.right) (h' : FiniteType P.left) (k : ℕ) :
    Module.Finite ℤ (HZ P k) := by
  let A := singularPair P
  let _ : Module.Finite ℤ (A.right.homology (C := ModuleCat.{0} ℤ) Z k) := h k
  change Module.Finite ℤ (A.homology (C := ModuleCat.{0} ℤ) Z k)
  cases k with
  | zero =>
    exact Module.Finite.of_surjective (A.homologyπ Z 0).hom
      ((ModuleCat.epi_iff_surjective (A.homologyπ Z 0)).mp inferInstance)
  | succ k =>
    let _ : Module.Finite ℤ (A.left.homology (C := ModuleCat.{0} ℤ) Z k) := h' k
    exact Extension.finite (A.homologyπ Z (k+1)).hom (A.homologyδ Z (k+1) k rfl).hom
      ((A.homology_exact₃ Z (k+1) k rfl).moduleCat_range_eq_ker.ge)

variable {X Y : Schemes.Space} (f : Y ⟶ X) [IsClosedImmersion f.left]

include f in
theorem of_closed [LocallyOfFiniteType X.hom] : LocallyOfFiniteType Y.hom := by
  rw [← f.w]
  infer_instance

include f in
theorem compact [CompactSpace X.left] : CompactSpace Y.left :=
  isCompact_univ_iff.mp (f.left.isClosedEmbedding.isCompact_preimage isCompact_univ)

/-- Integral relative homology of any finite-type complex scheme
and any closed subscheme, in every degree. -/
theorem finite_closed [LocallyOfFiniteType X.hom] [CompactSpace X.left] (k : ℕ) :
    Module.Finite ℤ (HZ (pair (range (Schemes.along f))) k) := by
  let _ := of_closed f
  let _ := compact f
  exact finite_pair (pair (range (Schemes.along f))) (finite_scheme X)
    ((finite_scheme Y).homeo (Schemes.closed_embedding f).isEmbedding.toHomeomorph) k

end IntegralChains

variable {S X Y : Schemes.Space} (p : X ⟶ S) (f : Y ⟶ X) [IsClosedImmersion f.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left] [∀ s : Schemes.Point S, IsClosedImmersion s.left]

theorem finite_fibers (k : ℕ) : (family p f).IntegralFinite k := by
  intro s
  let _ := IntegralChains.of_closed (Schemes.inclusion p s)
  let _ := IntegralChains.compact (Schemes.inclusion p s)
  exact IntegralChains.finite_closed (Schemes.fiberMap p s f) k

def integralSystem [LocallyOfFiniteType S.hom] (k : ℕ) (hb : (family p f).Trivializes) :
    Hodge.LatticeSystem ((family p f).rule k).atPoint :=
  (family p f).latticeSystem k hb (contracts_scheme S).joins (finite_fibers p f k)

end SharpPeriods.RelativeBetti
