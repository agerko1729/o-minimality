module

public import PeriodHodgeIncidence.Avoid
public import PeriodSaitoSplit.Upper

@[expose] public section

/-!
# Outside a countable exceptional set all rational filtration morphisms continue
-/

noncomputable section

namespace SharpPeriods.HodgeIncidence

open Set Function Filter Matrix
open Hodge (Vec)
open scoped Classical Topology
set_option autoImplicit false
variable {a b n : ℕ} {D : Set ℂ}


theorem outside {Z : Set ℂ} (t : Z.Countable) : ∃z∈Hodge.upper,z∉Z := by
  by_contra! h
  have v : (univ:Set ℝ)⊆Complex.re '' Z := fun x _ =>
    ⟨⟨x,1⟩,h _ (show (0:ℝ)<1 by norm_num),rfl⟩
  exact not_countable_univ ((t.image Complex.re).mono v)

structure Claims : Prop where
  incidence : ∀ {a b : ℕ} {D : Set ℂ} {A : Families a} {B : Families b}, Bundle D A → IsPreconnected D →
    Bundle D B → ∀ f : Vec a →ₗ[ℂ] Vec b,
      (∀z∈D,MapsTo f (A z) (B z)) ∨ {z∈D | MapsTo f (A z) (B z)}.Countable
  rational : ∀ {a b : ℕ} {D : Set ℂ} {L : Set (Vec a)} {K : Set (Vec b)} {ι : Type}
    (U : ι → Families a) (V : ι → Families b), Hodge.Full L → Hodge.Full K →
    (∀i,Bundle D (U i)) → (∀i,Bundle D (V i)) → IsPreconnected D → ∃Z : Set ℂ,Z.Countable ∧
      ∀z∈D,z∉Z → ∀f,SaitoExact.RationalMap f L K → Steps U V f z → ∀w∈D,Steps U V f w

theorem verified : Claims := ⟨fun h d g f => dichotomy h d g f,@avoid⟩


end SharpPeriods.HodgeIncidence
