module

public import PeriodMarkedVariation.Fiber
public import PeriodTateVariation.Theorem

@[expose] public section

/-!
# The geometric steps give a rational system with parallel graded polarizations
-/

noncomputable section

namespace SharpPeriods.MarkedVariation

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open MarkedScheme
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)
variable [Smooth (affine B).hom]


abbrev G : ℤ → HodgeWeights.Flag (pair M) := fun p x => H M x p
abbrev a (j : ℕ) : ℤ := j

theorem bounded : TateVariation.Bounded (MarkedScheme.weights M) :=
  TateVariation.identity _ (fun _ γ => (log M γ) ▸ lowers M γ)

theorem cuts : TateVariation.Cuts (W M) (G M) a := by
  refine ⟨fun _ _ e => Int.ofNat_lt.mpr e,?_,?_,?_⟩
  · intro j k e x
    change H M x k≤H M x j
    rw [← hodge,← hodge]
    exact (mixed M x 0).down e
  · intro x i
    fin_cases i
    · change ⊥ ⊔ (bottom M x ⊓ ⊤)=bottom M x
      simp
    change bottom M x ⊔ (⊤ ⊓ upper M x)=⊤
    rw [top_inf_eq]
    exact (complementary M x).sup_eq_top
  intro x i
  fin_cases i
  · exact (complementary M x).disjoint.le_bot
  exact inf_le_right.trans bot_le

def system : MixedFlags.System (pair M) 2 (TateVariation.weight a) :=
  TateVariation.system (MarkedScheme.weights M) (bounded M) (G M) a (cuts M)

theorem centers : (TateVariation.centers (l:=2) a)=MarkedWeights.centers := by
  funext i
  fin_cases i <;> rfl

theorem polarized (i : Fin 2) (x : Pt B) :
    FiniteHodge.Positive (TateVariation.full (MarkedScheme.weights M) i x) (((system M).graded.H x i).B) :=
  TateVariation.good (MarkedScheme.weights M) i (bounded M) x


end SharpPeriods.MarkedVariation
