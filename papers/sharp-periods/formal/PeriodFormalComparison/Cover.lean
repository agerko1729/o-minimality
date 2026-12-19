module

public import PeriodFormalComparison.Labels
public import PeriodFormalComparison.Smooth

@[expose] public section

/-!
# Canonical algebraic charts associated to a smooth projective pair
-/

namespace SharpPeriods.FormalComparison

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Realizing an ordinary diagram as a relative algebraic covering
-/

section Cover

open scoped Classical

namespace Pair

variable {m : ℕ}

variable {K : Type} [Field K] {R : Vertex m → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
  (S : Spread.Family K (Filtered.relative (Fin m)) R)

def Units := ∀ x (g : (Filtered.relative (Fin m)).below x x), S.map g = AlgHom.id K (R x)

def point (i : Cech.Index m) := (labels m).symm i

@[simp] theorem node_point (i : Cech.Index m) : node (point i) = i := (labels m).apply_symm_apply i

@[simp] theorem point_node (x : Vertex m) : point (node x) = x := (labels m).symm_apply_apply x

theorem above {i j : Cech.Index m} (h : AlgebraicPairs.Le i j) :
    (Filtered.relative (Fin m)).below (point i) (point j) :=
  (order _ _).mp (by rwa [node_point,node_point])

theorem below {x y : Vertex m} (he : x=y) : (Filtered.relative (Fin m)).below x y := by
  subst y; exact ⟨le_rfl,le_rfl⟩

variable (u : Units S)

def realization : AlgebraicPairs.Covering m K where
  ring i := R (point i)
  comm _ := inferInstance
  alg _ := inferInstance
  ideal _ := ⊥
  restrict _ _ h := S.map (above h)
  id _ := u _ _
  comp _ _ _ h k := S.comp (above h) (above k)
  along _ _ _ := bot_le

instance finite (i : Cech.Index m) : Algebra.FiniteType K ((realization S u).ring i) := Affine.finite (S.patch (point i))

instance smooth (i : Cech.Index m) : Algebra.FormallySmooth K ((realization S u).ring i) := Affine.smooth (S.patch (point i))

variable (h : Coframe.Ordinary S)

def reference : Probe (realization S u) S where
  toLabels := relative m
  ordinary := h
  map j := S.map (below (point_node j))
  zero j a ha := by
    change a = 0 at ha
    rw [ha]
    exact map_zero (S.map (below (point_node j)))
  natural i j g := by
    exact (S.comp (below (point_node i)) g).trans (S.comp (above ((order _ _).mpr g)) (below (point_node j))).symm

theorem invertible (j : Vertex m) : Function.Bijective ((reference S u h).map j) := by
  let f := S.map (below (point_node j))
  let g := S.map (below (point_node j).symm)
  have he : g.comp f = AlgHom.id K (R (point (node j))) := (S.comp _ _).trans (u _ _)
  have hg : f.comp g = AlgHom.id K (R j) := (S.comp _ _).trans (u _ _)
  have hl : Function.LeftInverse g f := fun b => AlgHom.congr_fun he b
  have hr : Function.RightInverse g f := fun b => AlgHom.congr_fun hg b
  exact ⟨hl.injective,hr.surjective⟩

end Pair

end Cover

/-!
## Canonical algebraic charts associated to a smooth projective pair
-/

section Chosen

open scoped Classical

namespace Pair

variable {m : ℕ}

variable {K : Type} [Field K] {R : Vertex m → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
  (S : Spread.Family K (Filtered.relative (Fin m)) R)

variable (T : Filtered.Embedded (K := K) Filtered.arrow R)

abbrev diagram : Spread.Family K (Filtered.relative (Fin m)) R := T.components.family

theorem units : Units (diagram T) := by
  rintro ⟨i,a⟩ g
  change ((T.components.space i).res le_rfl).comp (T.components.map (T.components.refl i) a) = _
  rw [T.components.identity,AlgHom.comp_id]
  exact AlgHom.ext fun x => (T.components.space i).id a x

theorem ordinary : Coframe.Ordinary (diagram T) := fun j => (T.smooth j).choose_spec

abbrev cover := realization (diagram T) (units T)

def probe : Probe (cover T) (diagram T) := reference (diagram T) (units T) (ordinary T)

theorem bijective (j : Vertex m) : Function.Bijective ((probe T).map j) :=
  invertible (diagram T) (units T) (ordinary T) j

end Pair

end Chosen

end
end SharpPeriods.FormalComparison
