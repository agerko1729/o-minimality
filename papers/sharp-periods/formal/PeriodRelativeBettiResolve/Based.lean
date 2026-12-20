module

public import PeriodRelativeBettiResolve.Theorem
public import PeriodHypercover.Base
public import PeriodSchemes.PullMap

@[expose] public section

/-!
# Resolution is preserved by arbitrary finite-type algebraic base change
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open Set Topology CategoryTheory AlgebraicGeometry Schemes Hypercover
open scoped Schemes

namespace Base

variable {N k : ℕ} {X Y S T : Space} {i : Y ⟶ X} (C : Hypercover.Pair i N N)
  (p : X ⟶ S) (u : T ⟶ S)

abbrev map := C.along p u
abbrev alpha := Change.base C.ambient.base p u
abbrev beta := Change.base C.marked.base (i ≫ p) u

theorem resolution [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
    (hk : k+2 ≤ N) : Resolves (full (map C p u)) (range (along (pullMap p u i)))
      (projections (map C p u) (alpha C p u).inv) k := by
  have : LocallyOfFiniteType Y.hom := by rw [← i.w];infer_instance
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace i.left
  exact Pair.resolution (map C p u) (pullMap p u i) (alpha C p u) (beta C p u)
    (C.based p u _ (pullMap_fst p u i) (pullMap_snd p u i)) (closed_embedding _).isEmbedding
    (Change.bounded _ _ _ C.ambient.bounded) (Change.bounded _ _ _ C.marked.bounded)
    (Change.covers _ _ _ C.ambient.covers) (Change.covers _ _ _ C.marked.covers) hk

abbrev left := C.ambient.base.inv ≫ p
abbrev right := C.marked.base.inv ≫ (i ≫ p)

def forget : ∀ c : Column, c.index < N → ((ladder (map C p u)).atCol c ⟶ (ladder C.map).atCol c)
  | .a j,h => Change.first _ (left C p) u (n := j+1) h
  | .b j,h => Change.first _ (right C p) u (n := j+1) h

theorem forget_edge (c d : Column) (hc : c.index < N) (hd : d.index < N) (e : Column.Edge c d) :
    (ladder (map C p u)).atEdge c d hd e ≫ forget C p u c hc =
      forget C p u d hd ≫ (ladder C.map).atEdge c d hd e := by
  have h := Column.order _ _ e
  cases c <;> cases d
  case a.a j l =>
    change l = j+1 at h
    subst l
    exact Change.arrow_first _ _ _ hc hd _
  case b.b j l =>
    have e : l = j+1 := Nat.succ.inj h
    subst l
    exact Change.arrow_first _ _ _ hc hd _
  case a.b j l =>
    have e : l = j := Nat.succ.inj h
    subst l
    exact Change.component_first C.map u (C.square p) hc
  case b.a => exact e.elim0

theorem project_zero : (alpha C p u).inv ≫ pr₁ p u =
    Change.first _ (left C p) u (Nat.zero_le N) ≫ C.ambient.base.inv := by
  apply (cancel_epi (alpha C p u).hom).mp
  rw [Iso.hom_inv_id_assoc,← Category.assoc,Change.base_first,Category.assoc,Iso.hom_inv_id,Category.comp_id]

theorem project (c : Column) (h : c.index < N) :
    dest (map C p u) (alpha C p u).inv c h ≫ pr₁ p u = forget C p u c h ≫ dest C.map C.ambient.base.inv c h := by
  let A := Change.projection C.ambient.D (left C p) u
  let M := Change.projection C.marked.D (right C p) u
  have he : (map C p u).app 0 (Nat.zero_le N) ≫ A.app 0 (Nat.zero_le N) =
      M.app 0 (Nat.zero_le N) ≫ C.map.app 0 (Nat.zero_le N) := Change.component_first _ _ (C.square p) _
  cases c with
  | a j =>
    have hj : j+1 ≤ N := h
    change (_ ≫ (alpha C p u).inv) ≫ pr₁ p u = A.app _ hj ≫ C.ambient.D.aug hj ≫ C.ambient.base.inv
    rw [Category.assoc,project_zero,← Category.assoc (A.app _ hj),← A.aug,Category.assoc]
    rfl
  | b j =>
    have hj : j+1 ≤ N := h
    change (_ ≫ (map C p u).app 0 _ ≫ (alpha C p u).inv) ≫ pr₁ p u =
      M.app _ hj ≫ C.marked.D.aug hj ≫ C.map.app 0 _ ≫ C.ambient.base.inv
    rw [Category.assoc,Category.assoc,project_zero,← Category.assoc (M.app _ hj),← M.aug,Category.assoc,
      ← Category.assoc (M.app 0 _),← he,Category.assoc]
    rfl

end Base

end SharpPeriods.Hyperdescent.Pair
