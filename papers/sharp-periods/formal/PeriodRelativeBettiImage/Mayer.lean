module

public import PeriodRelativeBettiImage.Descent
public import PeriodRelativeBettiImage.Comparison
public import PeriodRelativeBettiImage.Extend

@[expose] public section

/-!
# Mayer–Vietoris descent for the singular cochain unit
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical

namespace PairMap

variable {X : TopCat.{0}} (Z : Set X) {U V : Opens X}

abbrev compare := into (pre Z)

theorem trim_onto (h : Covered Z) (g : U ≤ V) (n : ℕ) : Function.Surjective (trim (compare Z) g n) := by
  cases n with
  | zero => exact res_onto Z g 0
  | succ n =>
    rintro ⟨a,b⟩
    obtain ⟨u,hu⟩ := res_onto Z g (n+1) a
    obtain ⟨v,hv⟩ := (ModuleCat.epi_iff_surjective _).mp
      ((covered_flasque Z h n).epi (homOfLE g).op) b
    exact ⟨(u,v),Prod.ext hu hv⟩

theorem trim_glue (n : ℕ) (a : el (compare Z) U n) (b : el (compare Z) V n) (h : Agrees (compare Z) n a b) :
    ∃ c : el (compare Z) (U ⊔ V) n,
      trim (compare Z) le_sup_left n c = a ∧ trim (compare Z) le_sup_right n c = b := by
  cases n with
  | zero => exact raw_glue Z 0 a b h
  | succ n =>
    obtain ⟨c,hc,hc'⟩ := raw_glue Z (n+1) a.1 b.1 (congrArg Prod.fst h)
    obtain ⟨w,hw,hw'⟩ := sheaf_glue ((resolved Z).X n) a.2 b.2 (congrArg Prod.snd h)
    exact ⟨(c,w),Prod.ext hc hw,Prod.ext hc' hw'⟩

/-- If the target component vanishes on both opens, it vanishes
globally. The remaining source component is a locally zero cocycle. -/
theorem trim_fill (n : ℕ) (v : el (compare Z) (U ⊔ V) (n+1))
    (hv : step (compare Z) (U ⊔ V) (n+1) v = 0)
    (h₁ : trim (compare Z) (le_sup_left : U ≤ U ⊔ V) (n+1) v = 0)
    (h₂ : trim (compare Z) (le_sup_right : V ≤ U ⊔ V) (n+1) v = 0) :
    ∃ u, step (compare Z) (U ⊔ V) n u = v := by
  rcases v with ⟨a,b⟩
  have hb : b = 0 := sheaf_eq ((resolved Z).X n) (U := U) (V := V) rfl b 0
    ((congrArg Prod.snd h₁).trans (map_zero _).symm)
    ((congrArg Prod.snd h₂).trans (map_zero _).symm)
  subst b
  let f := part (compare Z) (U ⊔ V)
  obtain ⟨hd,hf⟩ := (closes f n a 0).mp hv
  obtain ⟨c,hc,hc'⟩ := local_primitive Z (U := U ⊔ V) a (hf.trans (map_zero _)) hd
  exact ⟨insert f n c,(delta_insert f n c).trans (Prod.ext hc' hc)⟩

theorem descent (h : Covered Z) : Descent (compare Z) where
  zero _ a ha := local_injective Z a (congrArg Prod.snd ha)
  onto := trim_onto Z h
  glue := trim_glue Z
  fill := trim_fill Z

theorem local_of_liftable (h : Liftable Z U) : Local (compare Z) U := by
  intro V hv
  exact exact_of_onto _ (h V hv) (fun _ => local_primitive Z)

theorem top_exact (h : Covered Z) : Local (compare Z) ⊤ := by
  have he (s : Finset (Opens X)) (hs : ∀ U ∈ s, Liftable Z U) : Local (compare Z) (s.sup id) := by
    induction s using Finset.induction_on with
    | empty => exact local_of_liftable _ (liftable_bot Z)
    | @insert a t ha ih =>
      rw [Finset.sup_insert]
      exact (descent Z h).sup (local_of_liftable _ (hs a (Finset.mem_insert_self _ _)))
        (ih (fun b hb => hs b (Finset.mem_insert_of_mem hb)))
  obtain ⟨s,hs,ht⟩ := h
  exact hs ▸ he s ht

end PairMap

end SharpPeriods.RelativeBetti.Image
