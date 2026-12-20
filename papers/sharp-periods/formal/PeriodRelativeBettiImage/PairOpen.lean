module

public import PeriodRelativeBettiImage.PairMap
public import PeriodRelativeBettiImage.Exact
public import PeriodRelativeBettiImage.Union

@[expose] public section

/-!
# Restrictions in the comparison cone
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite

namespace PairMap

variable {X : TopCat.{0}} {K L : CochainComplex (Psh X) ℕ} {U V W : Opens X} (f : K ⟶ L)

abbrev part (U : Opens X) := (on U).map f
abbrev el (U : Opens X) (n : ℕ) := terms (part f U) n
abbrev step (U : Opens X) (n : ℕ) := delta (part f U) n

def trim (h : U ≤ V) : (n : ℕ) → el f V n →ₗ[ℂ] el f U n
  | 0 => (cut (K.X 0) h).hom
  | n+1 => (cut (K.X (n+1)) h).hom.prodMap (cut (L.X n) h).hom

theorem trim_twice (h : U ≤ V) (g : V ≤ W) (n : ℕ) (a : el f W n) :
    trim f h n (trim f g n a) = trim f (h.trans g) n a := by
  cases n with
  | zero => exact cut_cut _ h g a
  | succ n => exact Prod.ext (cut_cut _ h g a.1) (cut_cut _ h g a.2)

theorem cut_natural {P Q : Psh X} (g : P ⟶ Q) (h : U ≤ V) (a : sectionAt P V) :
    cut Q h (g.app (op V) a) = g.app (op U) (cut P h a) :=
  (ConcreteCategory.congr_hom (g.naturality (homOfLE h).op) a).symm

theorem trim_step (h : U ≤ V) (n : ℕ) (a : el f V n) :
    trim f h (n+1) (step f V n a) = step f U n (trim f h n a) := by
  cases n with
  | zero => exact Prod.ext (cut_natural (K.d 0 1) h a) (cut_natural (f.f 0) h a)
  | succ n =>
    refine Prod.ext (cut_natural (K.d (n+1) (n+2)) h a.1) ?_
    exact (map_sub _ _ _).trans (congrArg₂ (· - ·)
      (cut_natural (f.f (n+1)) h a.1) (cut_natural (L.d n (n+1)) h a.2))

abbrev ExactOn (U : Opens X) := Acyclic (part f U)

def Agrees (n : ℕ) (a : el f U n) (b : el f V n) :=
  trim f (inf_le_left : U ⊓ V ≤ U) n a = trim f inf_le_right n b

theorem trim_agrees (n : ℕ) (z : el f (U ⊔ V) n) :
    Agrees f n (trim f (le_sup_left : U ≤ U ⊔ V) n z) (trim f le_sup_right n z) := by
  unfold Agrees
  rw [trim_twice,trim_twice]

theorem difference (n : ℕ) (a : el f U n) (b : el f V n)
    (h : Agrees f (n+1) (step f U n a) (step f V n b)) :
    step f (U ⊓ V) n (trim f inf_le_left n a - trim f inf_le_right n b) = 0 := by
  rw [map_sub,← trim_step,← trim_step,sub_eq_zero]
  exact h

end PairMap

end SharpPeriods.RelativeBetti.Image
