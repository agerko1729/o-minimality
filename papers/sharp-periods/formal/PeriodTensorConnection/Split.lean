module

public import PeriodTensorConnection.Summand
public import PeriodTensorConnection.Projective
public import PeriodAlgebraicBundleFree.Spread

@[expose] public section

/-!
# Sheafification of finite projective modules by a split free module
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct

namespace SharpPeriods.TensorConnection

open CategoryTheory AlgebraicGeometry AlgebraicBundle FreeConnection
open scoped AlgebraicGeometry Schemes

variable {A : Type} [CommRing A] [Algebra ℂ A] {r : ℕ}

structure Split (A M : Type) [CommRing A] [Algebra ℂ A] [AddCommGroup M] [Module A M] where
  n : ℕ
  ins : M →ₗ[A] (Fin n → A)
  out : (Fin n → A) →ₗ[A] M
  left : ∀ x, out (ins x) = x
  sh : (space A).left.Modules
  i : sh ⟶ sheaf A n
  p : sheaf A n ⟶ sh
  cancel : i ≫ p = 𝟙 sh
  projector : p ≫ i = matrix (ins.comp out)

variable {M : Type} [AddCommGroup M] [Module A M]

theorem exists_split [Module.Finite A M] [Module.Projective A M] : Nonempty (Split A M) := by
  obtain ⟨k,c,hc⟩ := Module.Finite.exists_fin' A M
  obtain ⟨s,hs⟩ := Module.projective_lifting_property c LinearMap.id hc
  have hl (x : M) : c (s x) = x := DFunLike.congr_fun hs x
  have hm := idempotent (s.comp c) (fun x => congrArg s (hl (c x)))
  obtain ⟨K,i,p,h,h'⟩ := CategoryTheory.IsIdempotentComplete.idempotents_split (sheaf A k)
    (matrix (s.comp c)) hm
  exact ⟨⟨k,s,c,hl,K,i,p,h,h'⟩⟩

namespace Split

variable (S : Split A M) (U : Op (space A))

instance : SheafOfModules.IsFinitePresentation S.sh := presented S.i S.p S.cancel
instance : SheafOfModules.IsFiniteType S.sh := AlgebraicBundleFree.finite_type _

abbrev inject : Op.sections U S.sh →ₗ[Op.ring U] Op.sections U (sheaf A S.n) := action S.i U.val
abbrev project : Op.sections U (sheaf A S.n) →ₗ[Op.ring U] Op.sections U S.sh := action S.p U.val

theorem cancel_apply (x : Op.sections U S.sh) : S.project U (S.inject U x) = x :=
  congrArg (fun f : S.sh ⟶ S.sh => action f U.val x) S.cancel

theorem projected (w : Fin S.n → A) :
    S.inject U (S.project U (FreeConnection.lift U w)) = FreeConnection.lift U (S.ins (S.out w)) := by
  let x := FreeConnection.lift U w
  exact (congrArg (fun f : sheaf A S.n ⟶ sheaf A S.n => action f U.val x) S.projector).trans
    (matrix_on _ U w)

def assign : M →+ Op.sections U S.sh :=
  (S.project U).toAddMonoidHom.comp
    ((copy (fromRing U) (localFrame U S.n)).comp S.ins.toAddMonoidHom)

theorem assign_smul (a : A) (x : M) : S.assign U (a • x) = fromRing U a • S.assign U x := by
  change S.project U (copy _ _ (S.ins (a • x))) = _
  rw [map_smul,copy_smul,map_smul]
  rfl

theorem inject_assign (x : M) :
    S.inject U (S.assign U x) = FreeConnection.lift U (S.ins x) := by
  rw [show S.assign U x = S.project U (FreeConnection.lift U (S.ins x)) from rfl,projected,S.left]

theorem project_lift (w : Fin S.n → A) :
    S.project U (FreeConnection.lift U w) = S.assign U (S.out w) := by
  rw [← cancel_apply S U (S.project U _),projected]
  rfl

def vec (i : Fin S.n) := S.out (standard A S.n i)

theorem expand (x : Op.sections U S.sh) :
    ∑ i, (localFrame U S.n).repr (S.inject U x) i • S.assign U (S.vec i) = x := by
  simp only [vec,← project_lift,lift_standard,← map_smul,← map_sum,Module.Basis.sum_repr,cancel_apply]

theorem cut_assign (V : Op (space A)) (h : V ≤ U) (w : M) :
    Stalk.cut S.sh (show V.val ≤ U.val from h) (S.assign U w) = S.assign V w := by
  change Stalk.cut _ _ (action S.p _ (FreeConnection.lift U (S.ins w))) = _
  rw [← action_cut,lift_cut U V h]
  rfl

end Split

end SharpPeriods.TensorConnection
