module

public import PeriodRelativeBetti.Free
public import PeriodRelativeBetti.Pairing
public import PeriodRelativeBetti.Functorial
public import PeriodRelativeBetti.Dual

@[expose] public section

/-!
# Universal coefficients for actual relative singular cochains
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open CategoryTheory Module Cycles.Transport

namespace Kronecker

variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  (K : ChainComplex (ModuleCat.{0} R) ℕ) (h : ∀ j, Module.Free R (K.X j)) (k : ℕ)

include h in
theorem surj : Function.Surjective (evaluate K k) := by
  let _ : Module.Free R (K.sc k).X₃ := h _
  exact surjective (K.sc k)

include h in
theorem extension [Module.Finite R (K.homology (k-1))] :
    ∃ c : R, c ≠ 0 ∧ Extends (K.sc k).g c := by
  change ∃ c : R, c ≠ 0 ∧ Extends (K.d k ((ComplexShape.down ℕ).next k)) c
  cases k with
  | zero =>
    rw [K.shape _ _ (by simp)]
    exact ⟨1,one_ne_zero,extends_zero _ _⟩
  | succ k =>
    let _ : Module.Free R (K.sc k).X₃ := h _
    let _ : Module.Finite R (K.sc k).homology :=
      inferInstanceAs (Module.Finite R (K.homology (k+1-1)))
    obtain ⟨c,hc,he⟩ := multiple (K.sc k)
    change Extends (K.d ((ComplexShape.down ℕ).prev k) k) c at he
    have hn : (ComplexShape.down ℕ).next (k+1) = k := ComplexShape.next_eq' _ (by simp)
    have hp : (ComplexShape.down ℕ).prev k = k+1 := ComplexShape.prev_eq' _ (by simp)
    rw [hp] at he
    rw [hn]
    exact ⟨c,hc,he⟩

include h in
theorem tor [Module.Finite R (K.homology (k-1))] :
    (evaluate K k).ker = Submodule.torsion R ((cochain K).homology k) := by
  obtain ⟨c,hc,he⟩ := extension K h k
  exact ker_eq_torsion (K.sc k) hc he

end Kronecker

variable (R : Type) [CommRing R] (P : TopPair.{0}) (k : ℕ)

abbrev chainFunctor : TopPair.{0} ⥤ ChainComplex (ModuleCat.{0} R) ℕ :=
  singularPairs ⋙ (SSetPair.chainComplexFunctor _).obj (ModuleCat.of R R)

def cochainFunctor : TopPair.{0}ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℕ :=
  (chainFunctor R).op ⋙ Kronecker.cochainFunctor

abbrev cochains := (cochainFunctor R).obj (Opposite.op P)

abbrev cohom := (cochains R P).homology k

def evaluate : cohom R P k →ₗ[R] Dual R (((chainFunctor R).obj P).homology k) :=
  Kronecker.evaluate ((chainFunctor R).obj P) k

def identify : cohom ℂ P k ≃ₗ[ℂ] Cohomology P k :=
  Kronecker.equivalence (((chainFunctor ℂ).obj P).sc k)

theorem identify_natural {Q : TopPair.{0}} (f : P ⟶ Q) (a : cohom ℂ Q k) :
    identify P k (HomologicalComplex.homologyMap ((cochainFunctor ℂ).map f.op) k a) =
      pull k f (identify Q k a) :=
  LinearMap.ext fun x => Kronecker.evaluate_natural _ ((chainFunctor ℂ).map f) k a x

theorem integral_surj : Function.Surjective (evaluate ℤ P k) :=
  Kronecker.surj _ (Relative.free (singularPairs.obj P) ℤ) k

theorem integral_kernel [Module.Finite ℤ (HZ P (k-1))] :
    (evaluate ℤ P k).ker = Submodule.torsion ℤ (cohom ℤ P k) := by
  let _ : Module.Finite ℤ (((chainFunctor ℤ).obj P).homology (k-1)) :=
    inferInstanceAs (Module.Finite ℤ (HZ P (k-1)))
  exact Kronecker.tor ((chainFunctor ℤ).obj P) (Relative.free (singularPairs.obj P) ℤ) k

end SharpPeriods.RelativeBetti
