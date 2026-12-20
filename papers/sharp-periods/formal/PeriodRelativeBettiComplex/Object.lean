module

public import PeriodRelativeBettiComplex.Singular
public import PeriodRelativeBettiComplex.Comparison

@[expose] public section

/-!
# Augmented complexes of simplicial spaces
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open CategoryTheory

/-- Level zero is the space being resolved. Level n has n
ordered vertices, with an occurrence of each face map. -/
structure Object where
  X : ℕ → TopCat.{0}
  face : ∀ n, Fin (n+1) → C(X (n+1),X n)
  law : ∀ n (i j : Fin (n+1)), i ≤ j → ∀ x, face n i (face (n+1) j.succ x) =
    face n j (face (n+1) i.castSucc x)

namespace Object

variable (D : Object)

abbrev faces : Faces where
  obj n := singular (D.X n)
  face n i := send (D.face n i)
  law n i j h := send_eq _ _ _ _ (D.law n i j h)

abbrev rows := D.faces.rows
abbrev chains := D.rows.total
abbrev Exact := D.chains.Acyclic

theorem split (a : ∀ n, C(D.X n,D.X (n+1)))
    (h₀ : ∀ n x, D.face n 0 (a n x) = x)
    (hs : ∀ n (j : Fin (n+1)) x, D.face (n+1) j.succ (a (n+1) x) = a n (D.face n j x)) : D.Exact :=
  D.faces.split (fun i => send (a i)) (fun i => send_inverse _ _ (h₀ i))
    (fun i j => send_eq _ _ _ _ (hs i j))

structure Hom (E : Object) where
  app : ∀ i, C(D.X i,E.X i)
  natural : ∀ n j x, E.face n j (app (n+1) x) = app n (D.face n j x)

variable {D} {E F : Object}

def Hom.rows (f : D.Hom E) : D.rows.Hom E.rows :=
  D.faces.hom (fun i => send (f.app i)) fun n i => send_eq _ _ _ _ (f.natural n i)

def Hom.map (f : D.Hom E) : Map D.chains E.chains := f.rows.map

theorem Hom.apply (f : D.Hom E) (x : D.chains.V) (i j : ℕ) :
    f.map x i j = Cycles.Chains.mapping (f.app i) j (x i j) := rfl

def Hom.comp (g : E.Hom F) (f : D.Hom E) : D.Hom F :=
  ⟨fun i => (g.app i).comp (f.app i),fun _ i x => (g.natural _ i _).trans (congrArg (g.app _) (f.natural _ i x))⟩

def Hom.id (D : Object) : D.Hom D := ⟨fun i => ContinuousMap.id (D.X i),fun _ _ _ => rfl⟩

theorem Hom.map_comp (g : E.Hom F) (f : D.Hom E) : (g.comp f).map = g.map.comp f.map :=
  Map.ext fun x => funext fun i => funext fun j => Cycles.Chains.mapping_comp _ _ (x i j)

theorem Hom.map_id : (Hom.id D).map = Map.id D.chains :=
  Map.ext fun x => funext fun i => funext fun j => Cycles.Chains.mapping_id (x i j)

theorem move (e : ∀ i, D.X i ≃ₜ E.X i)
    (h : ∀ n j x, E.face n j (e (n+1) x) = e n (D.face n j x)) : D.Exact ↔ E.Exact :=
  let f : D.Hom E := ⟨fun i => ⟨e i,(e i).continuous⟩,h⟩
  (f.rows.quasi (fun i => send_homeo (e i))).across

end Object

end SharpPeriods.Hyperdescent
