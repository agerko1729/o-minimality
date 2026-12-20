module

public import PeriodDiagramStack.Origin
public import PeriodRelativeBettiResolve.Fiber

@[expose] public section

/-!
# The augmented simplicial spaces over each character of the base
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.DiagramStack.Fiber

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Schemes Hypercover AlgebraicBundleDiagram DiagramCover Hyperdescent
open scoped Schemes AffineRings
variable {G : Diagram.Shape} {K : Type} [CommRing K] [Algebra ℂ K] (S : Rings K G)
  [∀ i, Algebra.FiniteType ℂ (S.R i)] {N : ℕ} (M : Resolution S N) (x : Character K)
  (i j : G.Node) (e : G.Edge i j) {n : ℕ}

abbrev D := (M.obj i).D
abbrev param₀ := (M.obj i).base.inv ≫ param S i
abbrev cut := Change.diagram (D S M i) (param₀ S M i) (specMap x)
abbrev part := Coskeleton.final (cut S M x i)
abbrev forget (hn : n ≤ N) := Change.first (D S M i) (param₀ S M i) (specMap x) hn

theorem param_eq (hn : n ≤ N) : (D S M i).toBase (param₀ S M i) hn = projection S M i hn :=
  (Category.assoc _ _ _).symm

theorem at_zero : aug S M i (Nat.zero_le _) = (M.obj i).base.inv := by
  change (D S M i).aug _ ≫ _ = _
  rw [Truncated.aug_zero,Category.id_comp]

theorem base_zero : (horizontal S M i j e).app 0 (Nat.zero_le _) ≫ param₀ S M i = param₀ S M j := by
  have h := square_base S M i j e (Nat.zero_le _)
  unfold DiagramCover.projection at h
  rw [at_zero,at_zero] at h
  exact h

abbrev transition : Hom (cut S M x j) (cut S M x i) :=
  Change.map (horizontal S M i j e) (specMap x) (base_zero S M i j e)

abbrev link := Coskeleton.map (transition S M x i j e)

abbrev lift (hn : n ≤ N) : Point ((cut S M x i).X n) ≃ₜ (part S M x i).X n :=
  Coskeleton.original _ le_rfl hn

def view (hn : n ≤ N) : (part S M x i).X n ≃ₜ Pair.Base.locus (projection S M i hn) (specMap x) :=
  (lift S M x i hn).symm.trans ((pointHomeo (Change.iso (D S M i) (param₀ S M i) (specMap x) hn)).trans
    ((Pair.Base.pulled _ _).trans (Homeomorph.setCongr (by rw [param_eq]))))

theorem view_apply (hn : n ≤ N) (a : Point ((cut S M x i).X n)) :
    (view S M x i hn (lift S M x i hn a)).val = a ≫ forget S M x i hn := by
  simp only [view,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  exact Category.assoc a (Change.iso (D S M i) (param₀ S M i) (specMap x) hn).hom
    (pr₁ ((D S M i).toBase (param₀ S M i) hn) (specMap x))

theorem horizontal_view (hn : n ≤ N) (a : (part S M x j).X n) :
    (view S M x i hn ((link S M x i j e).app n a)).val =
      (view S M x j hn a).val ≫ (horizontal S M i j e).app n hn := by
  obtain ⟨b,rfl⟩ := (lift S M x j hn).surjective a
  have h : (link S M x i j e).app n (lift S M x j hn b) =
      lift S M x i hn (b ≫ (transition S M x i j e).app n hn) := Coskeleton.read_map _ hn b
  rw [h,view_apply,view_apply,Category.assoc,Category.assoc]
  exact congrArg (b ≫ ·) (Change.component_first _ _ (base_zero S M i j e) hn)

theorem face_view (hn : n+1 ≤ N) (t : Fin (n+1)) (a : (part S M x i).X (n+1)) :
    (view S M x i (Nat.le_of_succ_le hn) ((part S M x i).face n t a)).val =
      (view S M x i hn a).val ≫ (D S M i).map (Nat.le_of_succ_le hn) hn (skip t) := by
  obtain ⟨b,rfl⟩ := (lift S M x i hn).surjective a
  have h : (part S M x i).face n t (lift S M x i hn b) =
      lift S M x i (Nat.le_of_succ_le hn) (b ≫ (cut S M x i).map (Nat.le_of_succ_le hn) hn (skip t)) :=
    Coskeleton.original_act _ _ _ _ _ b
  rw [h,view_apply,view_apply,Category.assoc,Category.assoc]
  exact congrArg (b ≫ ·) (Change.arrow_first _ _ _ (Nat.le_of_succ_le hn) hn _)

attribute [local instance] Hyperdescent.Pair.Layout.baseFinite

theorem exact' [Algebra.FiniteType ℂ K] : (part S M x i).Exact :=
  Coskeleton.acyclic _ (Change.bounded _ _ _ (M.obj i).bounded) (Change.covers _ _ _ (M.obj i).covers) le_rfl

end SharpPeriods.DiagramStack.Fiber
