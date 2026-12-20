module

public import PeriodAdmissibleTate.Finite

@[expose] public section

/-!
# Relative monodromy with separated labels and polarized grades
-/

noncomputable section

namespace SharpPeriods.AdmissibleTate

open Set Function RelativeBetti
open Hodge.Decomposition
open scoped ComplexOrder
set_option autoImplicit false

open AlgebraicGeometry GeometricPeriods AdmissibleBetti
open scoped Schemes

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {depth : Fin l → ℕ}
  {z : MixedComparison.Data P depth} {s : Schemes.Point S} {γ : Path s s}
  (w : RationalHodge.Weights z) (r : RationalHodge.RationalData z)
open AdmissibleGraded (level Spaced Drops)
open RelativeMonodromy (Relative)
variable {c : Fin l → ℤ}
include r

theorem criterion (q : Monodromy.Conclusion P γ) (h : Typed w γ) (a : Monotone c) :
    C2 γ z.1.W c ↔ Drops (TQ P γ ^ e P s-1) (rational z.1.W s) c := by
  have u := from_graded w r a
  have t := (result u q).q
  exact (exists_congr t.difference).trans (AdmissibleGraded.result
    (AdmissibleOperator.chain_diff (u.stalk γ) _) (trivialQ w r q h)).criterion

theorem spaced (q : Monodromy.Conclusion P γ) (h : Typed w γ) (a : Monotone c)
    (b : Spaced c) :
    C2 γ z.1.W c ∧ MQ γ z.1.W c=level (rational z.1.W s) c ∧
      MC γ z.1.W c=level (z.1.W s) c := by
  have u := from_graded w r a
  have t := result u q
  have e := (AdmissibleGraded.result (AdmissibleOperator.chain_diff (u.stalk γ) _)
    (trivialQ w r q h)).spaced b
  have f := (AdmissibleGraded.result (AdmissibleOperator.chain_diff (u.complex γ) _)
    (trivial w r q h)).spaced b
  have x := (t.rational _).mp ((t.q.difference _).mpr e)
  have y := (t.solution _).mp ((t.complex.difference _).mpr f)
  exact ⟨x.1,x.2.symm,y.2.symm⟩


end SharpPeriods.AdmissibleTate
