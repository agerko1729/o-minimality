module

public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Smooth.Basic
public import PeriodPoint.Field
public import PeriodPoint.Quotient
public import PeriodProper.Reverse

@[expose] public section

/-!
# Construction and uniqueness of the generic point and its derivatives
-/

namespace SharpPeriods.Point

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Lifting parameter derivatives through a formally smooth field
-/

section Lift

open SharpPeriods.Lattice

variable (K L : Type) [Field K] [Field L] [Algebra K L]

theorem smooth_derivative [Algebra.FormallySmooth K L] (D : RingDerivative K) :
    ∃ E : RingDerivative L, ∀ a, E.op (algebraMap K L a) = algebraMap K L (D.op a) := by
  let T := TrivSqZeroExt L L
  let : Algebra K T := (Proper.jet (algebraMap K L) D).toAlgebra
  let f : T →ₐ[K] L := { (TrivSqZeroExt.fstHom ℤ L L).toRingHom with commutes' := fun _ => rfl }
  have hf : Function.Surjective f := fun a => ⟨(a,0),rfl⟩
  have hz : IsNilpotent (RingHom.ker f) := by
    refine ⟨2,?_⟩
    rw [Submodule.pow_succ,Submodule.pow_one]
    refine le_bot_iff.mp (Ideal.mul_le.mpr (fun x hx y hy => ?_))
    change x.fst = 0 at hx
    change y.fst = 0 at hy
    change x*y = 0
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul,hx,zero_mul]; rfl
    · rw [TrivSqZeroExt.snd_mul,hx,hy]; simp
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K L) f hf hz
  have hv (x : L) : (g x).fst = x := Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id K L) f hf hz x
  let E : RingDerivative L :=
    { op := (TrivSqZeroExt.sndHom L L).toAddMonoidHom.comp g.toRingHom.toAddMonoidHom
      product a b := by
        change (g (a*b)).snd = (g a).snd * b + a * (g b).snd
        rw [map_mul,TrivSqZeroExt.snd_mul,hv,hv,add_comm]
        rfl }
  exact ⟨E,fun a => congrArg TrivSqZeroExt.snd (g.commutes a)⟩

theorem calculus [Algebra.FormallySmooth K L] {I : Type} (D : Calculus K I) :
    ∃ E : Calculus L I, Descent.Extends E D := by
  choose U h using fun i => smooth_derivative K L ⟨D.diff i,D.product i⟩
  exact ⟨⟨fun i => (U i).op,fun i => (U i).product⟩,h⟩

end Lift

/-!
## Construction and uniqueness of the generic point and its derivatives
-/

section Generic

open Descent AlgebraicChart Horizontal.Principal SharpPeriods.Lattice

namespace Coordinates

variable {n a : ℕ} {L : Type} [Field L] [Algebra (FunctionField n) L] {A : Affine n a}
  (T : Coordinates L A) {D H : Calculus L (Fin n)}

def generic (h : Extends D ordinary) : Generic D A :=
  ⟨T.pol,T.constants,T.params,T.equations,T.points,h⟩

theorem generates_generic (h : Extends D ordinary) : (T.generic h).Generates := T.generates

include T in
theorem unique (hne : A.part.Nonempty) (h : Extends D ordinary) (g : Extends H ordinary) : D = H := by
  have he : D.diff = H.diff := by
    funext i
    refine AddMonoidHom.ext fun x => ?_
    let u : RingDerivative L := ⟨D.diff i - H.diff i,fun a b => by
      change D.diff i (a*b) - H.diff i (a*b) = (D.diff i a - H.diff i a)*b + a*(D.diff i b - H.diff i b)
      rw [D.product,H.product]; ring⟩
    apply sub_eq_zero.mp
    refine T.kills (T.unit hne) u (fun y => ?_) x
    change D.diff i (algebraMap _ _ y) - H.diff i (algebraMap _ _ y) = 0
    rw [h,g,sub_self]
  cases D; cases H; cases he; rfl

end Coordinates

namespace Component

variable {n a : ℕ} {A : Affine n a} (T : Component A)

theorem extension : ∃ D : Calculus T.K (Fin n), Extends D ordinary := by
  let : Algebra.FormallyEtale (FunctionField n) T.K := Algebra.FormallyEtale.of_isSeparable _ _
  exact calculus (FunctionField n) T.K ordinary

def D := T.extension.choose

theorem extension_rule : Extends T.D ordinary := T.extension.choose_spec

theorem commutes : Spread.Commuting T.D := Spread.commute_base T.frame T.extension_rule

theorem unique {E : Calculus T.K (Fin n)} (h : Extends E ordinary) : E = T.D :=
  T.coordinates.unique T.nonempty h T.extension_rule

def generic : Generic T.D A := T.coordinates.generic T.extension_rule

theorem generates : T.generic.Generates := T.fractions

end Component

end Generic

end
end SharpPeriods.Point
