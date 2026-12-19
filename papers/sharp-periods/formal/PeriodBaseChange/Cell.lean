module

public import PeriodBaseChange.Arrow
public import PeriodEmbeddings.CohomologyMap

@[expose] public section

/-!
# Semilinear pullback on each completed de Rham term
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBase

open Set Function
open scoped Classical

open Cech AlgebraicPairs DeRham Hartshorne

namespace Arrow

variable {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {u : K →ₐ[ℂ] L} {A : Covering m K} {B : Covering m L}
  (f : Arrow u A B) (n : ℕ) (i j : (shape m).Node)

def cell : A.cochains.Space n i →ₛₗ[u.toRingHom] B.cochains.Space n i where
  toFun := (f.atNode i).forward (f.along i) n
  map_add' := ((f.atNode i).forward (f.along i) n).map_add
  map_smul' b x := by
    have he := (f.atNode i).scale (f.along i) x (algebraMap K (A.ring i) b)
    simpa only [Lift.base,IsScalarTower.algebraMap_smul] using he

theorem next (x : A.cochains.Space n i) :
    f.cell (n+1) i (A.cochains.next n i x) = B.cochains.next n i (f.cell n i x) :=
  (f.atNode i).differentiate (f.along i) x

theorem act (e : (shape m).Edge i j) (x : A.cochains.Space n i) :
    f.cell n j (A.cochains.act n i j e x) = B.cochains.act n i j e (f.cell n i x) := by
  let h := (adj e).subset
  let a := Lift.fixed (A.restrict i j h)
  let b := Lift.fixed (B.restrict i j h)
  let v := f.atNode i
  let w := f.atNode j
  have ha : A.ideal i ≤ (A.ideal j).comap a.map := A.along _ _ h
  have hb : B.ideal i ≤ (B.ideal j).comap b.map := B.along _ _ h
  have hi : A.ideal i ≤ (B.ideal i).comap v.map := f.along _
  have hj : A.ideal j ≤ (B.ideal j).comap w.map := f.along _
  have hc : A.ideal i ≤ (B.ideal j).comap (w.compose a).map := fun _ hx => hj (ha hx)
  have hd : A.ideal i ≤ (B.ideal j).comap (b.compose v).map := fun _ hx => hb (hi hx)
  have he := (w.compose a).forward_congr (b.compose v) (f.comm i j h) hc hd x
  rw [a.forward_comp w ha hj hc,v.forward_comp b hi hb hd] at he
  have hA := Lift.fixed_forward (A.restrict i j h) (A.along i j h) x
  have hB := Lift.fixed_forward (B.restrict i j h) (B.along i j h) (v.forward hi n x)
  exact (congrArg (w.forward hj n) hA.symm).trans (he.trans hB)

theorem edge (x : A.cochains.Space n i) :
    f.cell n j (A.cochains.edge n i j x) = B.cochains.edge n i j (f.cell n i x) := by
  have hw (r : ℂ) : u.toRingHom (algebraMap ℂ K r) = algebraMap ℂ L r := u.commutes r
  simp only [Algebras.edge_apply,map_sum,map_smulₛₗ,act,hw]

end Arrow
end SharpPeriods.RelativeBase
