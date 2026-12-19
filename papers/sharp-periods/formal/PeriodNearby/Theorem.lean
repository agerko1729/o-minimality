module

public import PeriodNearby.Origin
public import PeriodNearby.Descent

@[expose] public section

/-!
# Transported algebraic periods from transverse filtrations on a projective atlas
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Nearby

open scoped BigOperators

open SharpPeriods.Lattice Set Descent SharpLN SharpLN.LN Boxes AlgebraicChart Horizontal Exponential

open Horizontal.Principal Stokes.Description

variable {n a l r : ℕ} {A : Affine n a} {P : CPoly n} {C : Ordinary.Numerators n l}

def Transverse (Y : Alteration.Projective.Atlas P) (C : Ordinary.Numerators n l) :=
  ∀ b (D : (Y.W b).V.Disc) (i : Fin n) (hi : i.val < D.s),
    Origin D i hi ((Y.W b).action D C)

theorem Transverse.regular {Y : Alteration.Projective.Atlas P} (h : Transverse Y C) :
    Continuation.Regular P C :=
  .inr (.inl ⟨Y,fun b D i hi => (h b D i hi).tame⟩)

variable {L : Type} [Field L] [Algebra (FunctionField n) L] [Module.Finite (FunctionField n) L]
  {H : Calculus L (Fin n)} {G : Generic H A} {M : Type*} [AddCommGroup M] [Module L M]
  [Module (FunctionField n) M] [IsScalarTower (FunctionField n) L M]
  {B : Connection H M} {F : Basis L M r} {E : Basis (FunctionField n) M l}
  (T : ∀ i, Entries G (B.matrix F i))
  (R : Realization (B.restrict G.liftDeriv) E P C)

include R in
/-- The base cut may lie on the exceptional locus of the generic basis.
Only the evaluated scalar germ needs to have path-independent transport. -/
theorem periods (g : G.Generates) (hs : Described (· ∈ Etale.base A 0))
    {Y : Alteration.Projective.Atlas P} (h : Transverse Y C) : GraphsOn A (actual T) 1 :=
  unrestricted T R g hs h.regular

end SharpPeriods.Nearby
