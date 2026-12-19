module

public import PeriodAffineSphere.Generation
public import PeriodAlgebraicPairs.Points

@[expose] public section

/-!
# An explicit coordinate presentation of the affine scheme
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

open Set DeRham
open scoped Classical

open Sphere MvPolynomial
variable {a n q : ℕ} (P : System a n q)

def baseFrame (a : ℕ) : AffineRings.Affine (K a) := ⟨a,AlgHom.id ℂ _,Function.surjective_id⟩

def list := Fin.append (parameter P) (Fin.append (y P) P.zGen)

theorem spans : Function.Surjective (aeval (list P) : MvPolynomial _ ℂ →ₐ[ℂ] P.CoverRing) := by
  intro x
  let A := (aeval (list P) : MvPolynomial _ ℂ →ₐ[ℂ] P.CoverRing).range
  have h (i) : list P i ∈ A := ⟨X i,aeval_X _ i⟩
  apply all_mem P A
  rintro ((i|i)|i)
  · simpa only [coordinates,Sum.elim_inl,list,Fin.append_left] using h (Fin.castAdd (arity n q) i)
  · simpa only [coordinates,Sum.elim_inl,Sum.elim_inr,list,Fin.append_left,Fin.append_right] using
      h (Fin.natAdd a (Fin.castAdd q i))
  · simpa only [coordinates,Sum.elim_inr,list,Fin.append_right] using h (Fin.natAdd a (Fin.natAdd (n+1) i))

def frame : AffineRings.Affine P.CoverRing := ⟨a+arity n q,aeval (list P),spans P⟩

theorem gen (i) : (frame P).gen i = list P i := aeval_X _ i

theorem base_store (s : CSpace a) : (baseFrame a).store (aeval s) = AffineRings.encode s :=
  congrArg AffineRings.encode (funext (aeval_X s))
end SharpPeriods.AlgSphere
