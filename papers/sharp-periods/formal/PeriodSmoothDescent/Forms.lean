module

public import PeriodCoframe.Diagram
public import PeriodAlgebraicBundleLine.Projection

@[expose] public section

/-!
# The ordinary algebraic de Rham complex
-/

namespace SharpPeriods.SmoothDescent

open Set Function AlgebraicBundleLine

set_option autoImplicit false

noncomputable section

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

abbrev scalar : Module K (Coframe.Series K R) := inferInstance
attribute [local instance] scalar

def deriv : Module.End K (Coframe.Series K R) where
  toFun := Coframe.differential
  map_add' u v := by
    funext k
    cases k with
    | zero => exact (zero_add _).symm
    | succ n => exact map_add (DeRham.d K R n) (u n) (v n)
  map_smul' a v := by
    funext k
    cases k with
    | zero => exact (smul_zero a : a • (0:DeRham.Omega K R 0) = 0).symm
    | succ n =>
      change DeRham.d K R n (a • v n) = a • DeRham.d K R n (v n)
      rw [← IsScalarTower.algebraMap_smul R a,DeRham.leibniz,DeRham.wedge_base,
        LinearMap.zero_apply,add_zero,IsScalarTower.algebraMap_smul]

theorem square (v : Coframe.Series K R) : deriv K R (deriv K R v) = 0 := by
  funext k
  obtain _|_|n := k
  · rfl
  · exact map_zero (DeRham.d K R 0)
  · exact DeRham.d_squared K (v n)

abbrev total : AlgebraicBundleLine.Complex K 0 where
  E := Coframe.Series K R
  add := inferInstance
  scalar := inferInstance
  d := deriv K R
  square := square K R
  ops := (unmarked (deriv K R) (square K R)).ops
  linear i := by cases i <;> rename_i i <;> exact Fin.elim0 i

variable {K R} {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  (f : R →ₐ[K] S)

def transform : Coframe.Series K R →ₗ[K] Coframe.Series K S where
  toFun v n := DeRham.pull f n (v n)
  map_add' u v := funext fun n => map_add (DeRham.pull f n) (u n) (v n)
  map_smul' a v := funext fun n => by
    change DeRham.pull f n (a • v n) = a • DeRham.pull f n (v n)
    rw [← IsScalarTower.algebraMap_smul R a,DeRham.pull_smul,f.commutes,IsScalarTower.algebraMap_smul]

def pull : Map (total K R) (total K S) where
  f := transform f
  chain v := by
    funext k
    cases k with
    | zero => exact (map_zero (DeRham.pull f 0)).symm
    | succ n => exact (DeRham.pull_d f n _).symm

theorem composition (g : S →ₐ[K] T) (v) : (pull (g.comp f)).f v = (pull g).f ((pull f).f v) :=
  funext fun n => DeRham.pull_comp f n g (v n)

theorem identity (v) : (pull (AlgHom.id K R)).f v = v :=
  funext fun n => DeRham.pull_id n (v n)

theorem equivalent (e : R ≃ₐ[K] S) : Bijective (pull e.toAlgHom).f := by
  refine ⟨LeftInverse.injective (g := (pull e.symm.toAlgHom).f) ?_,
    RightInverse.surjective (g := (pull e.symm.toAlgHom).f) ?_⟩
  · intro x; rw [← composition,show e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K R by ext; simp,identity]
  · intro x; rw [← composition,show e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id K S by ext; simp,identity]

variable {I : Type} [Fintype I] [CharZero K] (X : Coframe.Coordinates K R I)

def encode : Map (total K R) (Forms.total X) where
  f := (X.mixed.restrictScalars K).toLinearMap
  chain v := Subtype.ext (X.bundle_d v).symm

theorem encode_bijective : Bijective (encode X).f := X.mixed.bijective

end
end SharpPeriods.SmoothDescent
