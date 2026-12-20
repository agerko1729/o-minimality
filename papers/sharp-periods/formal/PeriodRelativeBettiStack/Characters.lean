module

public import PeriodRelativeBettiStack.Tower
public import PeriodRelativeBettiStack.Base

@[expose] public section

/-!
# The augmented tower on the actual character fibers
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

omit [∀ i, Algebra.FiniteType ℂ (S.R i)] in
theorem equation (y : Character (S.R i)) :
    y ∈ S.locus i x ↔ along (param S i) (specMap y) = specMap x := by
  change y.comp (IsScalarTower.toAlgHom ℂ K (S.R i)) = x ↔ _ ≫ _ = _
  rw [param,← spec_comp,spec_inj.eq_iff]

def character : (S.bundle.fiber x).X i ≃ₜ Pair.Base.locus (param S i) (specMap x) :=
  (affineHomeo _).subtype (equation S x i)

def target (hn : n ≤ N) : C((part S M x i).X n,(S.bundle.fiber x).X i) :=
  ⟨fun z => (character S x i).symm ⟨(view S M x i hn z).val ≫ aug S M i hn,
    (Category.assoc _ _ _).trans (view S M x i hn z).prop⟩,
    (character S x i).symm.continuous.comp ((((continuous_along _).comp continuous_subtype_val).comp
      (view S M x i hn).continuous).subtype_mk _)⟩

theorem target_apply (hn : n ≤ N) (z : (part S M x i).X n) :
    specMap (target S M x i hn z).val = (view S M x i hn z).val ≫ aug S M i hn :=
  congrArg Subtype.val ((character S x i).apply_symm_apply _)

theorem target_link (hn : n ≤ N) (z : (part S M x j).X n) :
    target S M x i hn ((link S M x i j e).app n z) = (S.bundle.fiber x).map i j e (target S M x j hn z) := by
  apply Subtype.ext
  apply spec_inj
  change _ = specMap ((target S M x j hn z).val.comp (S.abs.map i j e))
  rw [spec_comp,target_apply,target_apply,horizontal_view,Category.assoc,square_aug,Category.assoc]
  rfl

theorem target_face (hn : n+1 ≤ N) (t : Fin (n+1)) (z : (part S M x i).X (n+1)) :
    target S M x i (Nat.le_of_succ_le hn) ((part S M x i).face n t z) = target S M x i hn z := by
  apply Subtype.ext
  apply spec_inj
  rw [target_apply,target_apply,face_view,Category.assoc,face_aug]

def start : (part S M x i).X 0 ≃ₜ (S.bundle.fiber x).X i := by
  let p := (pointHomeo (M.obj i).base).symm
  have h (z : Point ((D S M i).X 0)) :
      z ∈ Pair.Base.locus (DiagramCover.projection S M i (Nat.zero_le _)) (specMap x) ↔
        p z ∈ Pair.Base.locus (param S i) (specMap x) := by
    change z ≫ aug S M i _ ≫ param S i = _ ↔ (z ≫ (M.obj i).base.inv) ≫ param S i = _
    rw [at_zero,Category.assoc]
  exact (view S M x i (Nat.zero_le _)).trans ((p.subtype h).trans (character S x i).symm)

theorem start_eq (z : (part S M x i).X 0) : start S M x i z = target S M x i (Nat.zero_le _) z := by
  apply congrArg (character S x i).symm
  exact Subtype.ext (congrArg ((view S M x i (Nat.zero_le _) z).val ≫ ·) (at_zero S M i).symm)

abbrev tower : Stack.Tower (S.bundle.fiber x) where
  obj := part S M x
  link := link S M x
  base := start S M x
  natural i j e z := by rw [start_eq,start_eq,target_link]

theorem first (hn : 0 < N) :
    target S M x i (n := 1) hn = (tower S M x).first i := by
  apply ContinuousMap.ext
  intro z
  change _ = start S M x i ((part S M x i).face 0 0 z)
  rw [start_eq,target_face]

end SharpPeriods.DiagramStack.Fiber
