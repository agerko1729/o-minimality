module

public import PeriodLogarithmicRows.Existence

@[expose] public section

/-!
# Global algebraic sections from the logarithmic period law
-/

noncomputable section

namespace SharpPeriods.LogarithmicRows

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open RegularSections (Sect)
open RelativeBetti.Monodromy (forms)
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n : ℕ}


namespace Frame
variable (A : Frame P m n)
variable (D : Image P) (C : Chart D.M)
open RelativeBetti.DiscMonodromy (Germ)

theorem meromorphic (t : CurveTest.Test C.t (C.matrix D.F)) (i : Fin m ⊕ Fin n) (j : Fin C.r) :
    RegularSections.onArcs D C (RegularSections.row D C (A.v i) j) := by
  intro u hu
  let g : Germ C.ring := ⟨u,hu⟩
  let e := A.slots D C (u 0)
  obtain ⟨V⟩ := A.lattice D C e g t
  have h := (V.rep (e.symm i) j).meromorphic
  simpa only [matrix,comp_def,Equiv.apply_symm_apply] using h

theorem algebraic (r : AlgebraicBundle.Rational D.F) (i : Fin m ⊕ Fin n) :
    RegularSections.Algebraic D (A.v i) :=
  (RegularSections.criterion D _).mpr fun J k =>
    ⟨A.holomorphic D J i k,A.meromorphic D J ((rational_iff _).mp r J) i k⟩

def sub (s : Set (Fin m ⊕ Fin n)) : HodgeWeights.Flag P :=
  fun x => Submodule.span ℂ (A.b x '' s)

theorem part (r : AlgebraicBundle.Rational D.F) (s : Set (Fin m ⊕ Fin n)) :
    HodgeFlags.Step D (A.sub s) := by
  let b := fun i : s => A.v i.val
  have e : A.sub s=RegularSections.span b := by
    funext x
    change Submodule.span ℂ (A.b x '' s)=Submodule.span ℂ (range (A.b x ∘ Subtype.val))
    rw [range_comp,Subtype.range_val]
  rw [e]
  exact RegularSections.subbundle D b (fun i => A.algebraic D r i.val)
    (fun x => (A.b x).linearIndependent.comp Subtype.val Subtype.val_injective)
end Frame


end SharpPeriods.LogarithmicRows
