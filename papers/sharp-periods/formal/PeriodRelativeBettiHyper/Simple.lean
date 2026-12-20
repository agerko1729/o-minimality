module

public import PeriodRelativeBettiHyper.Track
public import PeriodRelativeBettiHyper.Ordinal

@[expose] public section

/-!
# From natural vertex labellings to simplicial prisms
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Hypercover

structure Simple where
  space : ℕ → TopCat.{0}
  act : ∀ {m n}, Arrow m n → C(space n,space m)
  identity : ∀ n x, act (OrderHom.id : Arrow n n) x = x
  compose : ∀ {l m n} (f : Arrow l m) (g : Arrow m n) x, act f (act g x) = act (g.comp f) x

namespace Simple

variable (T : Simple)

abbrev obj : Object where
  X := T.space
  face _ i := T.act (skip i)
  law _ i j h x := by rw [T.compose,T.compose,skip_skip i j h]

variable (p : T.obj.Hom T.obj)

/-- A homotopy indexed by subsets of the vertex set. It commutes
with restrictions and repetitions of vertices. -/
structure Palette where
  paint : ∀ {n}, (Fin n → Prop) → C(T.space n,T.space n)
  full : ∀ n (x : T.space n), paint (fun _ => True) x = x
  empty : ∀ n x, paint (fun _ => False) x = p.app n x
  law : ∀ {m n} (u : Arrow m n) (c : Fin n → Prop) x,
    T.act u (paint c x) = paint (c ∘ u) (T.act u x)

variable {T p} (F : Palette T p)

def Palette.track : Object.Track p where
  step _ i := (F.paint (bright i)).comp (T.act (twice i))
  zero x := by
    rw [← F.empty,show (fun _ : Fin 0 => False) = (fun _ => True) from Subsingleton.elim _ _,F.full]
  first n x := by
    change T.act (skip 0) (F.paint (bright 0) (T.act (twice 0) x)) = _
    rw [F.law,T.compose,firstCut.1,firstCut.2,T.identity,F.full]
  last n x := by
    change T.act (skip (Fin.last (n+1))) (F.paint (bright (Fin.last n)) (T.act (twice (Fin.last n)) x)) = _
    rw [F.law,T.compose,lastCut.1,lastCut.2,T.identity,F.empty]
  left n i j h x := by
    change T.act (skip i.castSucc.castSucc) (F.paint (bright j.succ) (T.act (twice j.succ) x)) =
      F.paint (bright j) (T.act (twice j) (T.act (skip i.castSucc) x))
    rw [F.law,T.compose,T.compose,(leftCut i j h).1,(leftCut i j h).2]
  right n i j h x := by
    change T.act (skip j.succ.succ) (F.paint (bright i.castSucc) (T.act (twice i.castSucc) x)) =
      F.paint (bright i) (T.act (twice i) (T.act (skip j.succ) x))
    rw [F.law,T.compose,T.compose,(rightCut i j h).1,(rightCut i j h).2]
  middle n i x := by
    change T.act (skip i.succ.castSucc) (F.paint (bright i.succ) (T.act (twice i.succ) x)) =
      T.act (skip i.succ.castSucc) (F.paint (bright i.castSucc) (T.act (twice i.castSucc) x))
    rw [F.law,F.law,T.compose,T.compose,(middleCut i).1,(middleCut i).2]

end Simple

end SharpPeriods.Hyperdescent
