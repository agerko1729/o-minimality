module

public import PeriodRelativeBettiImage.Union
public import PeriodRelativeBettiImage.Flasque

@[expose] public section

/-!
# From local flasqueness to flasqueness over a finite open cover
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory TopCat.Presheaf TopologicalSpace Opposite
open scoped Classical

variable {X : TopCat.{0}} (F : Sh X) (Z : Set X) {U V : Opens X}

def Extends (T : Opens X) := ∀ (W : Opens X), Function.Surjective
  (cut F.presheaf (le_sup_left : W ≤ W ⊔ T))

theorem extends_sup (hu : Extends F U) (hv : Extends F V) : Extends F (U ⊔ V) := by
  intro W a
  obtain ⟨b,hb⟩ := hu W a
  obtain ⟨c,hc⟩ := hv (W ⊔ U) b
  let f : W ⊔ (U ⊔ V) ≤ W ⊔ U ⊔ V := (sup_assoc W U V).ge
  refine ⟨cut F.presheaf f c,?_⟩
  exact (cut_cut _ _ f c).trans ((cut_cut _ (le_sup_left : W ≤ W ⊔ U) le_sup_left c).symm.trans
    ((congrArg _ hc).trans hb))

theorem extends_top (ht : Extends F ⊤) : F.IsFlasque where
  epi {U V} i := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro a
    obtain ⟨b,hb⟩ := ht V.unop a
    let f : U.unop ≤ V.unop ⊔ ⊤ := le_top.trans le_sup_right
    exact ⟨cut F.presheaf f b,(cut_cut _ (leOfHom i.unop) f b).trans hb⟩

def Liftable (U : Opens X) := ∀ V ≤ U, ∀ n, Function.Surjective (toLocal (raw Z n) V)

theorem liftable_bot : Liftable Z ⊥ := by
  intro V hV n a
  exact ⟨0,section_ext ((resolved Z).X n) _ _ _ (fun _ hx => False.elim (hV hx))⟩

theorem liftable_extends (h : Liftable Z U) (n : ℕ) : Extends ((resolved Z).X n) U := by
  intro W a
  let P := raw Z n
  obtain ⟨b,hb⟩ := h (W ⊓ U) inf_le_right n (cut (germs P) inf_le_left a)
  obtain ⟨c,hc⟩ := res_onto Z (inf_le_right : W ⊓ U ≤ U) n b
  have he : matchOn (germs P) a (toLocal P U c) :=
    hb.symm.trans ((congrArg (toLocal P (W ⊓ U)) hc.symm).trans (cut_local _ _ _))
  obtain ⟨v,hv,_⟩ := sheaf_glue ((resolved Z).X n) a (toLocal P U c) he
  exact ⟨v,hv⟩

/-- A finite affine open cover gives this condition without
any global Hausdorff or separation assumption. -/
def Covered := ∃ s : Finset (Opens X), s.sup id = ⊤ ∧ ∀ U ∈ s, Liftable Z U

theorem covered_flasque (h : Covered Z) (n : ℕ) : TopCat.Sheaf.IsFlasque ((resolved Z).X n) := by
  have he (s : Finset (Opens X)) (hs : ∀ U ∈ s, Liftable Z U) :
      Extends ((resolved Z).X n) (s.sup id) := by
    induction s using Finset.induction_on with
    | empty => exact liftable_extends Z (liftable_bot Z) n
    | @insert a t ha ih =>
      rw [Finset.sup_insert]
      exact extends_sup _ (liftable_extends Z (hs a (Finset.mem_insert_self _ _)) n)
        (ih (fun b hb => hs b (Finset.mem_insert_of_mem hb)))
  obtain ⟨s,hs,hh⟩ := h
  exact extends_top _ (hs ▸ he s hh)

end SharpPeriods.RelativeBetti.Image
