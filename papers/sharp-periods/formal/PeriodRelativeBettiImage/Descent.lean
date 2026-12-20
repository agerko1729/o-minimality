module

public import PeriodRelativeBettiImage.PairOpen

@[expose] public section

/-!
# Mayer–Vietoris descent for the comparison cone
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite

namespace PairMap

variable {X : TopCat.{0}} {K L : CochainComplex (Psh X) ℕ} {U V : Opens X} (f : K ⟶ L)

structure Descent : Prop where
  zero : ∀ U (a : el f U 0), step f U 0 a = 0 → a = 0
  onto : ∀ {U V} (h : U ≤ V) n, Function.Surjective (trim f h n)
  glue : ∀ {U V} n (a : el f U n) (b : el f V n), Agrees f n a b →
    ∃ c : el f (U ⊔ V) n, trim f le_sup_left n c = a ∧ trim f le_sup_right n c = b
  fill : ∀ {U V} n (a : el f (U ⊔ V) (n+1)), step f (U ⊔ V) (n+1) a = 0 →
    trim f (le_sup_left : U ≤ U ⊔ V) (n+1) a = 0 → trim f (le_sup_right : V ≤ U ⊔ V) (n+1) a = 0 →
    ∃ b, step f (U ⊔ V) n b = a

variable {f} (D : Descent f)

include D in
theorem Descent.adjust (h : ExactOn f (U ⊓ V)) (n : ℕ) (a : el f U n) (b : el f V n)
    (he : Agrees f (n+1) (step f U n a) (step f V n b)) :
    ∃ c : el f U n, step f U n c = step f U n a ∧ Agrees f n c b := by
  have hh := difference f n a b he
  cases n with
  | zero => exact ⟨a,rfl,sub_eq_zero.mp (D.zero _ _ hh)⟩
  | succ n =>
    obtain ⟨z,hz⟩ := h n _ hh
    obtain ⟨v,hv⟩ := D.onto (inf_le_left : U ⊓ V ≤ U) n z
    refine ⟨a - step f U n v,?_,?_⟩
    · rw [map_sub,show step f U (n+1) (step f U n v) = 0 from square _ _ _,sub_zero]
    · change step f (U ⊓ V) n z = _ at hz
      unfold Agrees
      rw [map_sub,trim_step,hv,hz,sub_sub_cancel]

include D in
theorem Descent.union (hU : ExactOn f U) (hV : ExactOn f V) (h : ExactOn f (U ⊓ V)) :
    ExactOn f (U ⊔ V) := by
  intro n x hx
  change step f (U ⊔ V) (n+1) x = 0 at hx
  have hh {W} (g : W ≤ U ⊔ V) : step f W (n+1) (trim f g (n+1) x) = 0 := by
    rw [← trim_step,hx,map_zero]
  obtain ⟨a,ha⟩ := hU n _ (hh le_sup_left)
  obtain ⟨b,hb⟩ := hV n _ (hh le_sup_right)
  change step f U n a = _ at ha
  change step f V n b = _ at hb
  obtain ⟨c,hc,hcb⟩ := D.adjust h n a b (by rw [ha,hb]; exact trim_agrees _ _ _)
  obtain ⟨w,h₁,h₂⟩ := D.glue n c b hcb
  obtain ⟨v,hv⟩ := D.fill n (x - step f (U ⊔ V) n w)
    (by rw [map_sub,hx,show step f _ (n+1) (step f _ n w) = 0 from square _ _ _,sub_self])
    (by rw [map_sub,trim_step,h₁,hc,ha,sub_self]) (by rw [map_sub,trim_step,h₂,hb,sub_self])
  refine ⟨v + w,?_⟩
  change step f (U ⊔ V) n (v + w) = _
  rw [map_add,hv,sub_add_cancel]

def Local (f : K ⟶ L) (U : Opens X) := ∀ V ≤ U, ExactOn f V

include D in
theorem Descent.sup (hU : Local f U) (hV : Local f V) : Local f (U ⊔ V) := by
  intro W hw
  have he : W ⊓ U ⊔ W ⊓ V = W := (inf_sup_left W U V).symm.trans (inf_eq_left.mpr hw)
  rw [← he]
  exact D.union (hU _ inf_le_right) (hV _ inf_le_right) (hU _ (inf_le_left.trans inf_le_right))

end PairMap

end SharpPeriods.RelativeBetti.Image
