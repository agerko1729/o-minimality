module

public import PeriodTensorConnection.Pull

@[expose] public section

/-!
# The flat sheaf on the affine scheme attached to a split module
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct

namespace SharpPeriods.TensorConnection

open CategoryTheory AlgebraicGeometry AlgebraicBundle FreeConnection
open scoped AlgebraicGeometry Schemes

variable {A : Type} [CommRing A] [Algebra ℂ A] {r : ℕ}
variable {M : Type} [AddCommGroup M] [Module A M] (S : Split A M)
  {n : ℕ} (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A M)

namespace Split

def localFlat (U : Op (space A)) := (S.system U).flat D F

theorem formula (U : Op (space A)) (δ : Derivation ℂ (Op.ring U) (Op.ring U)) (w : M) :
    (S.localFlat D F U).apply δ (S.assign U w) =
      ∑ i, δ (fromRing U (D.x i)) • S.assign U (F.apply (D.component i) w) :=
  (S.system U).eq D F δ w

def model : Connection S.sh where
  affine := S.localFlat D F
  res {U V} h {δ ε} he w := by
    let q := Stalk.cut S.sh (show V.val ≤ U.val from h)
    have hs (b : Op.ring U) (x : Op.sections U S.sh) : q (b • x) = Op.res U V h b • q x :=
      PresheafOfModules.map_smul S.sh.val (homOfLE (show V.val ≤ U.val from h)).op b x
    have hc (x : M) : q (S.assign U x) = S.assign V x := S.cut_assign U V h x
    have hd (x : M) : q ((S.localFlat D F U).apply δ (S.assign U x)) =
        (S.localFlat D F V).apply ε (S.assign V x) := by
      simp only [formula,map_sum,hs,hc]
      apply Finset.sum_congr rfl
      intro i _
      rw [← he,← AlgHom.comp_apply,res_on]
    change q ((S.localFlat D F U).apply δ w) = (S.localFlat D F V).apply ε (q w)
    rw [← S.expand U w]
    simp only [map_sum,FormalConnection.Flat.leibniz,map_add,hs,hc,hd]
    exact Finset.sum_congr rfl fun _ _ => by rw [he]

include D F in
theorem locallyFree [Smooth (space A).hom] : SheafOfModules.IsLocallyFree S.sh :=
  AlgebraicBundleFree.coherent (S.model D F)

end Split

end SharpPeriods.TensorConnection
