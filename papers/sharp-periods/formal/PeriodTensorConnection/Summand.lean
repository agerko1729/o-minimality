module

public import PeriodTensorConnection.Hom
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

@[expose] public section

/-!
# Finite presentations of images of idempotents on free sheaves
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct

namespace SharpPeriods.TensorConnection

open CategoryTheory AlgebraicGeometry AlgebraicBundle FreeConnection
open scoped AlgebraicGeometry Schemes

variable {A : Type} [CommRing A] [Algebra ℂ A] {r : ℕ}

open CategoryTheory.Limits
variable {X : Scheme.{0}} {M : SheafOfModules.{0} X.ringCatSheaf}

theorem presented (i : M ⟶ SheafOfModules.free (Fin r)) (p : SheafOfModules.free (Fin r) ⟶ M)
    (h : i ≫ p = 𝟙 M) : SheafOfModules.IsFinitePresentation M := by
  let f := 𝟙 _ - p ≫ i
  have hp : f ≫ p = 0 := by simp [f,Preadditive.sub_comp,h]
  let col : IsColimit (CokernelCofork.ofπ p hp) :=
    CokernelCofork.IsColimit.ofπ p hp (fun g _ => i ≫ g) (by
      intro N g hg
      symm
      simpa only [f,Preadditive.sub_comp,Category.id_comp,Category.assoc,sub_eq_zero] using hg) (by
      intro N g _ t he
      rw [← he,← Category.assoc,h,Category.id_comp])
  let P := SheafOfModules.presentationOfIsCokernelFree f p hp col
  refine ⟨⟨P.quasicoherentData,⟨fun _ => ⟨?_,?_⟩⟩⟩⟩ <;> exact ⟨inferInstanceAs (Finite (Fin r))⟩

variable (u : (Fin r → A) →ₗ[A] (Fin r → A))

def matrix : sheaf A r ⟶ sheaf A r :=
  morphism (frame A r) fun i => FreeConnection.section_ (u (standard A r i))

theorem matrix_on (U : Op (space A)) (w : Fin r → A) :
    action (matrix u) U.val (lift U w) = lift U (u w) := by
  have hi (i : Fin r) : action (matrix u) U.val (localFrame U r i) =
      lift U (u (standard A r i)) := by
    exact (at_basis (frame A r) (fun j => FreeConnection.section_ (u (standard A r j))) U.val i).trans
      (lift_cut (full A) U (show U.val ≤ ⊤ from le_top) _)
  rw [← (standard A r).sum_repr w]
  simp only [FreeConnection.lift,map_sum,map_smul,copy_smul,copy_standard,hi]

theorem lift_standard (U : Op (space A)) (i : Fin r) :
    FreeConnection.lift U (standard A r i) = localFrame U r i :=
  copy_standard (fromRing U) (localFrame U r) i

theorem idempotent (h : ∀ w, u (u w) = u w) : matrix u ≫ matrix u = matrix u := by
  apply determined (frame A r)
  intro i
  change action (matrix u) (full A).val (action (matrix u) (full A).val (localFrame (full A) r i)) =
    action (matrix u) (full A).val (localFrame (full A) r i)
  have eq : lift (full A) (standard A r i) = localFrame (full A) r i :=
    lift_standard (full A) i
  rw [← eq,matrix_on,matrix_on,h]

end SharpPeriods.TensorConnection
