module

public import PeriodRelativeBettiStack.Shape
public import PeriodRelativeBettiComplex.Quasi

@[expose] public section

/-!
# Homogeneous chains in a weighted system of graded complexes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Stack

open scoped BigOperators

variable {G : Diagram.Shape}

/-- The signed diagonal and the links of a finite weighted diagram.
Only cancellation in the range of comparison will be needed. -/
structure Block (G : Diagram.Shape) where
  row : G.Node → Complex
  link : ∀ i j, G.Edge i j → Map (row j) (row i)

namespace Block
variable (R : Block G)

abbrev V := ∀ i, (R.row i).V

def grade (k : ℤ) : Submodule ℂ R.V where
  carrier := {x | ∀ i, x i ∈ (R.row i).grade (k-G.level i)}
  zero_mem' _ := Submodule.zero_mem _
  add_mem' h h' i := Submodule.add_mem _ (h i) (h' i)
  smul_mem' a _ h i := Submodule.smul_mem _ a (h i)

def d : R.V →ₗ[ℂ] R.V where
  toFun x i := G.sign i • (R.row i).d (x i) + ∑ j, ∑ e, G.weight i j e • R.link i j e (x j)
  map_add' a b := by
    funext i
    simp only [Pi.add_apply,map_add,smul_add,Finset.sum_add_distrib]
    abel
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply,map_smul,smul_add,Finset.smul_sum,RingHom.id_apply,smul_smul,mul_comm a]

theorem d_eq (x : R.V) (i) : R.d x i =
    G.sign i • (R.row i).d (x i) + ∑ j, ∑ e, G.weight i j e • R.link i j e (x j) := rfl

theorem lowers {k : ℤ} {x : R.V} (h : x ∈ R.grade k) : R.d x ∈ R.grade (k-1) := by
  intro i
  rw [d_eq]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.sum_mem _ fun j _ =>
    Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_)
  · rw [show k-1-↑(G.level i) = k-↑(G.level i)-1 by omega]
    exact (R.row i).lowers (h _)
  rw [show k-1-↑(G.level i) = k-↑(G.level j) by have := G.order _ _ e; omega]
  exact (R.link i j e).graded (h _)

theorem drops {k : ℤ} {x : R.V} (h : x ∈ R.grade (k+1)) : R.d x ∈ R.grade k := by
  simpa only [add_sub_cancel_right] using R.lowers h

def nil (k : ℤ) := ∀ x ∈ R.grade k, R.d (R.d x) = 0

def short (n : ℕ) (x : R.V) := ∀ i, n ≤ G.level i → x i = 0

theorem short_grade {k : ℤ} {x : R.V} {n : ℕ} (h : x ∈ R.grade k) (hn : k < n) : R.short n x :=
  fun i hi => (R.row i).neg_zero (h i) (by omega)

theorem diagonal {n : ℕ} {x : R.V} (h : R.short (n+1) x) (i : G.Node) (hi : n ≤ G.level i) :
    R.d x i = G.sign i • (R.row i).d (x i) := by
  rw [d_eq,add_eq_left]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun e _ => ?_
  rw [h j (by have := G.order _ _ e;omega),Map.zero,smul_zero]

structure Hom (T : Block G) where
  map : ∀ i, Map (R.row i) (T.row i)
  law : ∀ i j e x, map i (R.link i j e x) = T.link i j e (map j x)

namespace Hom
variable {R} {T : Block G} (f : R.Hom T)

def total : R.V →ₗ[ℂ] T.V := LinearMap.pi fun i => (f.map i).toLinear.comp (LinearMap.proj i)

theorem apply (x : R.V) (i) : f.total x i = f.map i (x i) := rfl

theorem graded {k : ℤ} {x : R.V} (h : x ∈ R.grade k) : f.total x ∈ T.grade k :=
  fun i => (f.map i).graded (h i)

theorem commutes (x : R.V) : T.d (f.total x) = f.total (R.d x) := by
  funext i
  rw [apply,d_eq,d_eq,Map.add,Map.smul,← Map.commutes]
  congr 1
  simp only [map_sum,map_smul,apply]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ =>
    congrArg (G.weight i j e • ·) (f.law i j e _).symm

end Hom
end Block

end SharpPeriods.Hyperdescent.Stack
