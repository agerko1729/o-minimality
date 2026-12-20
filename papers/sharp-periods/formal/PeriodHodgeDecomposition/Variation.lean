module

public import PeriodHodgeDecomposition.Weights

@[expose] public section

/-!
# Griffiths transversality and the local monodromy theorem from graded polarization
-/

noncomputable section

open Set Filter Function Module Matrix SharpPeriods.Exponential
open scoped Classical Topology Matrix.Norms.Operator ComplexOrder

namespace SharpPeriods.Hodge.Decomposition

open AlgebraicGeometry AlgebraicBundle HodgeBundles HodgeComparison
open scoped AlgebraicGeometry Schemes
variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}
  {V : Schemes.Point X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {A : Hodge.Germs V} (C : Comparison A F) {l : ℕ} {depth : Fin l → ℕ}
  (B : Bifiltered F depth)
variable [AlgebraicGeometry.Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

namespace Graded
variable {C B} (P : Graded C B)

def filtered (x : Schemes.Point X) : Filtered (V x) l where
  W := weight C B x
  first := P.first x
  last := P.last x
  increasing := increases C B x
  step i j := if j ≤ depth i+1 then (B.H i j).space C x else weight C B x i.castSucc
  contains i j := by
    split
    · rename_i hj
      apply Part.le_space
      intro U
      rw [B.induced i j hj U]
      exact le_sup_left
    · rfl
  form i a b := (P.H x i).form (classOf C B x i a) (classOf C B x i b)
  descends i _ _ _ _ ha hb h₁ h₂ := by rw [class_eq C B ha h₁,class_eq C B hb h₂]

theorem realizes : HodgeBundles.Realizes C B.filtration P.filtered where
  weight _ _ := rfl
  step x i j hj := by
    change _ = (if j ≤ depth i+1 then _ else _)
    simp only [hj,ite_true]
    rfl

theorem induces (x) (i) : Induces (P.filtered x) i (P.H x i).pure where
  pairing v w := by
    change (P.H x i).form (classOf C B x i v.val) (classOf C B x i w.val) = _
    rw [class_mem C B v.property,class_mem C B w.property]
    rfl
  step j hj v := by
    rw [← P.realizes.step x i j hj]
    exact P.induced x i j hj v

def polarized : HodgeBundles.Polarized C depth where
  algebraic := B.filtration
  L := P.filtered
  realizes := P.realizes
  form i x a ha b hb hv hw := (P.flat i x a ha b hb hv hw).mono
    (fun _ he => congrArg (Complex.I^(depth i) * ·) he)
  point x i := by
    have := finite C x
    exact presentation (P.filtered x) i (P.induces x i)

include P in
theorem quasi (T : Hodge.LatticeSystem A) : AlgebraicBundle.Quasi F := P.polarized.quasi T

include P in
theorem rational (T : Hodge.LatticeSystem A) (h : RegularSingular F) : Rational F :=
  P.polarized.rational T h

end Graded

end SharpPeriods.Hodge.Decomposition
