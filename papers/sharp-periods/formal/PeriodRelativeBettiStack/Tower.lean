module

public import PeriodRelativeBettiStack.Block
public import PeriodRelativeBettiStack.Cancel
public import PeriodRelativeBettiResolve.Pack

@[expose] public section

/-!
# The augmented stack as a map of graded systems
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Stack

open scoped BigOperators

open CategoryTheory Cycles.Chains
variable {G : Diagram.Shape} (S : Diagram.System G)

abbrev original : Block G where
  row i := singular (S.X i)
  link i j e := send (S.map i j e)

/-- Interchange the node index and the simplex degree. -/
def reorder : (original S).V ≃ₗ[ℂ] S.Total where
  toFun x n i := x i n
  invFun x i n := x n i
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reorder_grade (k : ℕ) (x : (original S).V) :
    reorder S x ∈ S.grade k ↔ x ∈ (original S).grade k :=
  ⟨fun h i n hn => h n i (by omega),fun h n i hi => h i n (by omega)⟩

theorem reorder_d (x : (original S).V) : reorder S ((original S).d x) = S.diff (reorder S x) := by
  funext n i
  change (original S).d x i n = S.vert n _ i + S.horiz n _ i
  rw [Block.d_eq]
  simp only [Pi.add_apply,Pi.smul_apply,Finset.sum_apply,Diagram.System.horiz_apply,Diagram.System.edge_apply]
  rfl

theorem original_nil (hc : S.Cancel) (k : ℤ) : (original S).nil k := by
  intro x _
  apply (reorder S).injective
  rw [reorder_d,reorder_d,S.squared hc,map_zero]

structure Tower where
  obj : G.Node → Object
  link : ∀ i j, G.Edge i j → (obj j).Hom (obj i)
  base : ∀ i, (obj i).X 0 ≃ₜ S.X i
  natural : ∀ i j e x, base i ((link i j e).app 0 x) = S.map i j e (base j x)

namespace Tower
variable {S} (D : Tower S)

abbrev grid : Block G where
  row i := (D.obj i).rows.tail.total
  link i j e := (D.link i j e).tail

def lower : D.grid.Hom (original S) where
  map i := (send (asMap (D.base i))).comp (D.obj i).rows.augment
  law i j e x := by
    change send (asMap (D.base i)) ((D.obj i).rows.step 0 ((D.link i j e).rows.atRow 1 (x 0))) = _
    rw [(D.link i j e).rows.law]
    exact send_eq _ _ _ _ (D.natural i j e) _

def first (i : G.Node) : C((D.obj i).X 1,S.X i) := (asMap (D.base i)).comp ((D.obj i).face 0 0)

theorem lower_apply (x : D.grid.V) (i : G.Node) (n : ℕ) :
    D.lower.total x i n = mapping (D.first i) n (x i 0 n) := by
  change send (asMap (D.base i)) (alternating ((D.obj i).faces.face 0) (x i 0)) n = _
  rw [alternate_one]
  exact (mapping_comp _ _ _).symm

theorem quasi (i : G.Node) (h : (D.obj i).Exact) : (D.lower.map i).Quasi :=
  (send_homeo (D.base i)).comp ((D.obj i).rows.quasi h)

abbrev fragment (N : ℕ) : Ladder G N TopCat.{0} where
  level i := Pair.capped N (D.obj i)
  link i j e n _ := TopCat.ofHom ((D.link i j e).app (n+1))
  square i j e n _ t := TopCat.ext (fun x => ((D.link i j e).natural (n+1) t x).symm)

abbrev system (N : ℕ) := (D.fragment N).system

end Tower

end SharpPeriods.Hyperdescent.Stack
