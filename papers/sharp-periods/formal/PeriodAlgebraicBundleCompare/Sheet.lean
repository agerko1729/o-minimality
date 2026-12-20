module

public import PeriodAlgebraicBundleSlice
public import PeriodAlgebraicBundleThom.Theorem
public import PeriodDiscrete

@[expose] public section

/-! # Complex comparison on affine sheets of every dimension -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCompare

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleForms Filter
open scoped Topology AffineRings Matrix
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
def Result (J : Type) [Fintype J] : Prop := ∀ (R : Type) [CommRing R] [Algebra ℂ R],
    ∀ (X : Sheet ℂ R J) (E : Emb R), Compared E X

theorem step (h : Result I) : Result (Option I) := by
  intro R _ _ X
  let Q : AlgebraicBundleLog.Factor.Property ℂ I := fun {S} _ _ Y => ∀ E : Emb S, Compared E Y
  have hi : AlgebraicBundleLog.Factor.Transport Q := fun {A B} _ _ _ _ {Y Z} L hb hz E =>
    transport E Y (standard Z) Z L hb (hz _)
  have hf : AlgebraicBundleLog.Factor.Fill Q := fun {A} _ _ Y a hh E =>
    AlgebraicBundleThom.reinsert E (h _ _ _) (hh _)
  obtain ⟨p,B,hp,hB⟩ := AlgebraicBundleSlice.exists_fibration X
  exact AlgebraicBundleLog.Factor.polynomial Q hi hf X p (hp ▸ B.nz)
    (fun E => AlgebraicBundleSlice.punctured B E hB (fun _ _ => h _ _ _))

theorem dimensions : Result I := by
  apply Fintype.induction_empty_option (P := Result) _ _ _ I
  · intro A B _ e h R _ _ X E
    let : Fintype A := Fintype.ofEquiv B e.symm
    exact permute E X e (h _ _ _)
  · intro R _ _ X E
    exact Discrete.comparison X E _ (fun w x => constant E X univ w (Discrete.simplex (frame E).map 0 x))
  exact fun _ _ => step

theorem sheets (X : Sheet ℂ R I) (E : Emb R) : Compared E X := dimensions _ X E

end SharpPeriods.AlgebraicBundleCompare
