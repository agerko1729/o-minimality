module

public import PeriodBaseChange.Cell

@[expose] public section

/-!
# Pullback commutes with the horizontal and vertical differentials
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBase

open Set Function
open scoped Classical

open Cech AlgebraicPairs DeRham Hartshorne

namespace Arrow

variable {m : ℕ} {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  [CommRing M] [Algebra ℂ M] {u : K →ₐ[ℂ] L} {v : L →ₐ[ℂ] M}
  {A : Covering m K} {B : Covering m L} {C : Covering m M} (f : Arrow u A B) (g : Arrow v B C)

def total : A.cochains.Cochain →ₛₗ[u.toRingHom] B.cochains.Cochain where
  toFun x n i := f.cell n i (x n i)
  map_add' _ _ := funext (fun _ => funext (fun _ => (f.cell _ _).map_add _ _))
  map_smul' _ _ := funext (fun _ => funext (fun _ => (f.cell _ _).map_smulₛₗ _ _))

variable (x : A.cochains.Cochain)

theorem component (n : ℕ) (i : (shape m).Node) : f.total x n i = f.cell n i (x n i) := rfl

theorem horizontal : f.total (A.cochains.H x) = B.cochains.H (f.total x) := by
  funext n i
  simp only [component,Algebras.H_apply,map_sum,edge]

theorem vertical : f.total (A.cochains.V x) = B.cochains.V (f.total x) := by
  funext n i
  have ht : u.toRingHom (Algebras.twist K i) = Algebras.twist L i := by simp [Algebras.twist]
  cases n with
  | zero => simp only [component,Algebras.V_zero,map_zero]
  | succ n => simp only [component,Algebras.V_succ,map_smulₛₗ,next,ht]

theorem differential : f.total (A.cochains.D x) = B.cochains.D (f.total x) := by
  simp only [Algebras.D,LinearMap.add_apply,map_add,horizontal,vertical]

theorem compose_total : (g.compose f).total x = g.total (f.total x) :=
  funext (fun n => funext (fun i => (f.atNode i).forward_comp (g.atNode i)
    (f.along i) (g.along i) ((g.compose f).along i) (x n i)))

theorem fixed_total {C : Covering m K} (a : Embeddings.Hom A C) : (fixed a).total x = a.total x :=
  funext (fun n => funext (fun i => Lift.fixed_forward (a.map i) (a.along i) (x n i)))

theorem identity_total : (identity A).total x = x :=
  (fixed_total x _).trans (Embeddings.Hom.total_id x)

end Arrow
end SharpPeriods.RelativeBase
