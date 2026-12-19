module

public import PeriodDescent.Open

@[expose] public section

/-!
# Finite algebraic strata with globally nilpotent connections
-/

namespace SharpPeriods.Descent

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

open SharpLN SharpLN.LN Boxes AlgebraicChart Horizontal Horizontal.Principal SharpPeriods.Lattice

variable {n a r : ℕ} (A : Affine n a) (Y : LocalCoeffs n a r)

/-- The local equation of a finite algebraic differential
module. The nilpotence test is asked only of its original
basis over the algebraic field. -/
def Intrinsic : Prop :=
  ∃ (d : ℕ) (L M : Type) (_ : Field L) (_ : Algebra (FunctionField n) L)
    (_ : AddCommGroup M) (_ : Module L M) (_ : Module (FunctionField n) M)
    (_ : IsScalarTower (FunctionField n) L M) (H : Calculus L (Fin n)) (G : Generic H A)
    (_ : Basis (FunctionField n) L d) (B : Connection H M) (F : Basis L M r) (T : ∀ i, Entries G (B.matrix F i)),
    G.Generates ∧ B.Arithmetic F ∧ actual T = Y

theorem Intrinsic.open_graph {A : Affine n a} {Y : LocalCoeffs n a r} (h : Intrinsic A Y) :
    Regular A Y ∧ PrincipalGraphs A Y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,E,_,_,T,g,ha,rfl⟩ := h
  exact ⟨regular T,principal_graphs T E g ha⟩

structure Claims : Prop where
  descent : ∀ (n d r : ℕ) (L M : Type) [Field L] [Algebra (FunctionField n) L]
    [AddCommGroup M] [Module L M] [Module (FunctionField n) M] [IsScalarTower (FunctionField n) L M]
    (H : Calculus L (Fin n)) (E : Basis (FunctionField n) L d) (B : Connection H M) (F : Basis L M r)
    (h : Extends H ordinary), B.Arithmetic F → (B.restrict h).Arithmetic (induced E F)
  ordinary : ∀ (n d r : ℕ) (L M : Type) [Field L] [Algebra (FunctionField n) L]
    [AddCommGroup M] [Module L M] [Module (FunctionField n) M] [IsScalarTower (FunctionField n) L M]
    (H : Calculus L (Fin n)) (E : Basis (FunctionField n) L d) (B : Connection H M) (F : Basis L M r)
    (h : Extends H Horizontal.Principal.ordinary), B.Arithmetic F →
    ∃ P C, ∃ R : Realization (B.restrict h) (induced E F) P C,
      Nonempty (NilModel P C) ∧ Continuation.Uniform R.system P
  graphs : ∀ n a r (A : Affine n a) (Y : LocalCoeffs n a r), Intrinsic A Y → Regular A Y ∧ PrincipalGraphs A Y

theorem verified : Claims where
  descent _ _ _ _ _ _ _ _ _ _ _ _ E B F h := restrict_arithmetic E B F h
  ordinary _ _ _ _ _ _ _ _ _ _ _ _ E B F h := restrict_realization E B F h
  graphs _ _ _ _ _ h := h.open_graph

end
end SharpPeriods.Descent
