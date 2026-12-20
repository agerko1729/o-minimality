module

public import PeriodLogarithmicRows.Algebraic

@[expose] public section

/-!
# Canonical logarithmic frames for all regular realizations
-/

noncomputable section

namespace SharpPeriods.LogarithmicRows

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open RegularSections (Sect)
open RelativeBetti.Monodromy (forms)
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n : ℕ}


open RelativeBetti.DiscMonodromy (Germ)

structure Claims : Prop where
  sections : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n : ℕ}
    (A : Frame P m n) (D : Image P),AlgebraicBundle.Rational D.F →
    (∀ i,RegularSections.Algebraic D (A.v i)) ∧ (∀ s,HodgeFlags.Step D (A.sub s))
  boundary : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n : ℕ}
    (A : Frame P m n) (D : Image P) (C : Chart D.M) (e : Slots C.r m n)
    (g : Germ C.ring),CurveTest.Test C.t (C.matrix D.F) → Nonempty (A.Lattice D C e g)

theorem verified : Claims where
  sections A D r := ⟨A.algebraic D r,A.part D r⟩
  boundary A D C e g := A.lattice D C e g


end SharpPeriods.LogarithmicRows
