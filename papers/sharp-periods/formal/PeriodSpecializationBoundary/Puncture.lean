module

public import PeriodSpecializationBoundary.Coordinate

@[expose] public section

/-!
# A full regular interval on a punctured curve
-/

namespace SharpPeriods.SpecializationBoundary

open FormalConnection SharpPeriods.Lattice Nearby SpecializationModules SpecializationEtale

set_option autoImplicit false

noncomputable section

/-!
## The normal Euler operator on sections over a punctured curve
-/

section Open

variable {A : Type} [CommRing A] [Algebra ℂ A] {g : A} (h : Coordinate g)

abbrev Open (g : A) := Localization.Away g

abbrev into (g : A) := IsScalarTower.toAlgHom ℂ A (Open g)

variable (P : Differential (Open g)) [Module A P.sections] [IsScalarTower A (Open g) P.sections]

theorem product (a : A) (x : P.sections) :
    P.connection.apply h.away.derivative (a • x) =
      h.derivative a • x + a • P.connection.apply h.away.derivative x := by
  rw [← IsScalarTower.algebraMap_smul (Open g),P.connection.leibniz,← h.related,
    IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul]

/-- Only the coefficient ring of the Euler operator changes on the puncture. -/
def onOpen : EulerOp A P.sections where
  t := g
  constants := (algebraMap ℂ A).comp (Rat.castHom ℂ)
  op := g • P.connection.apply h.away.derivative
  linear a x := by
    change g • P.connection.apply h.away.derivative (algebraMap ℂ A (a:ℂ) • x) =
      algebraMap ℂ A (a:ℂ) • g • P.connection.apply h.away.derivative x
    rw [product h,h.derivative.map_algebraMap,zero_smul,zero_add,smul_comm]
  shift x := by
    change g • P.connection.apply h.away.derivative (g • x) = g • x + g • g • P.connection.apply h.away.derivative x
    rw [product h,h.normal,one_smul,smul_add]

theorem residual : Specialization.Residual (onOpen h P) := by
  intro c x
  refine ⟨h.derivative c,?_⟩
  change g • P.connection.apply h.away.derivative (c • x) - c • g • P.connection.apply h.away.derivative x =
    h.derivative c • g • x
  rw [product h,smul_add,smul_comm g c,add_sub_cancel_right,smul_comm]

end Open

/-!
## Specialization of a genuine algebraic extension across the missing point
-/

section Boundary

variable {A : Type} [CommRing A] [Algebra ℂ A] {g : A} (h : Coordinate g)
  (P : Differential (Open g)) (Q : Differential A)

def Across : Prop :=
  ∃ Q : Differential A, Pullback (into g) Q P ∧ Nonempty (Specializable Q g h.derivative h.normal)

/-- Extension by an object of the class across a curve puncture and
rational graph specialization of that extension. -/
structure Boundary (C : Class) : Prop where
  extend : ∀ {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A]
    (g : A) (h : Coordinate g) (P : Differential (Open g)) [Module.Finite (Open g) P.sections],
    C P → Across h P

variable [Module A P.sections] [IsScalarTower A (Open g) P.sections] (T : Change Q P)

theorem ordinary (x : Q.sections) :
    T.map (Q.connection.apply h.derivative x) = P.connection.apply h.away.derivative (T.map x) := by
  have hx (d : Derivation ℂ A A) :
      Q.connection.apply d x = ∑ _i : Fin 1, d g • Q.connection.apply h.derivative x := by
    conv_lhs => rw [h.expand d]
    rw [map_smul,AddMonoidHom.smul_apply,Fin.sum_univ_one]
  rw [T.horizontal x 1 (fun _ => g) (fun _ => Q.connection.apply h.derivative x) hx,
    Fin.sum_univ_one,h.away.normal,one_smul]

theorem morphism : Nearby.Morphism (Q.euler g h.derivative h.normal) (onOpen h P) T.map where
  t := rfl
  scalar := rfl
  op x := by
    change T.map (g • Q.connection.apply h.derivative x) = g • P.connection.apply h.away.derivative (T.map x)
    rw [map_smul,ordinary h]

include Q T in
theorem weighted (V : Specializable Q g h.derivative h.normal) : Specialization.Weighted (onOpen h P) :=
  ⟨Q.sections,Q.group,Q.mod,Q.euler g h.derivative h.normal,T.map,
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers g) (Open g) T.map).mpr T.base,
    morphism h P Q T,V.graph,⟨V.weights⟩⟩

end Boundary

/-!
## A full regular interval on a punctured curve
-/

section OnCurve

theorem canonical {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [i : Algebra A B] [IsScalarTower ℂ A B] {Q : Differential A} {P : Differential B}
    [j : Module A P.sections] [IsScalarTower A B P.sections]
    (hf : Pullback (IsScalarTower.toAlgHom ℂ A B) Q P) : Nonempty (Change Q P) := by
  let f := IsScalarTower.toAlgHom ℂ A B
  have hi : f.toRingHom.toAlgebra = i := Algebra.algebra_ext _ _ fun _ => rfl
  have hj : Module.compHom P.sections f.toRingHom = j := Module.ext' _ _ fun a x =>
    IsScalarTower.algebraMap_smul B a x
  let W (s : Algebra A B) (m : Module A P.sections) : Prop :=
    letI := s
    letI := m
    ∀ [IsScalarTower A B P.sections], Nonempty (Change Q P)
  have hu : W f.toRingHom.toAlgebra (Module.compHom P.sections f.toRingHom) := by intro; exact hf
  rw [hi,hj] at hu
  exact @hu inferInstance

variable {A : Type} [CommRing A] [Algebra ℂ A] {g : A} {h : Coordinate g}
  {P : Differential (Open g)}

def localEuler (h : Coordinate g) (P : Differential (Open g)) :
    letI := Module.compHom P.sections (algebraMap A (Open g))
    EulerOp A P.sections := by
  letI := Module.compHom P.sections (algebraMap A (Open g))
  haveI : IsScalarTower A (Open g) P.sections := .of_algebraMap_smul fun _ _ => rfl
  exact onOpen h P

theorem Across.interval (ha : Across h P) [Module.Finite (Open g) P.sections] :
    letI := Module.compHom P.sections (algebraMap A (Open g))
    Nonempty (Nearby.Interval (localEuler h P)) := by
  let := Module.compHom P.sections (algebraMap A (Open g))
  have : IsScalarTower A (Open g) P.sections := .of_algebraMap_smul fun _ _ => rfl
  have := h.smooth
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  obtain ⟨Q,hb,⟨V⟩⟩ := ha
  obtain ⟨T : Change Q P⟩ := canonical hb
  exact (weighted h P Q T V).extension.interval (finite_on (U := Open g) g) (residual h P)

end OnCurve

end
end SharpPeriods.SpecializationBoundary
