module

public import PeriodMarkedMotion.Interpolation

@[expose] public section

/-!
# Local topological triviality of the moving pair
-/

noncomputable section

namespace SharpPeriods.MarkedMotion

open Set Function CategoryTheory Filter MarkedLine RelativeBetti
open scoped Topology
set_option autoImplicit false

variable {S : Type} [TopologicalSpace S] {n m : ℕ}

namespace Family
variable (F : Family S n m)
variable {x y : S}

theorem permitted {g : ℂ ≃ ℂ} (h : F.Matches x y g) (z : ℂ) :
    g z ∈ domain (F.a y) ↔ z ∈ domain (F.a x) := by
  have q (i) : F.a y i=g (F.a x i) := (h (.inr i)).symm
  simp only [domain,mem_ofPred_eq,q,ne_eq,g.injective.eq_iff]

theorem relative {g : ℂ ≃ ℂ} (h : F.Matches x y g) (z : ℂ) :
    g z ∈ F.bundle.boundary y ↔ z ∈ F.bundle.boundary x := by
  have q (i) : F.b y i=g (F.b x i) := (h (.inl i)).symm
  change (∃ j,g z=F.b y j) ↔ (∃ j,z=F.b x j)
  simp only [q,g.injective.eq_iff]

def homeo (A : Motion.Action S ℂ) (h : F.Matches x y (A.e y)) : Line (F.a x) ≃ₜ Line (F.a y) :=
  (A.homeo y).subtype (fun z => (F.permitted h z).symm)

variable (x) (A : Motion.Action S ℂ)
abbrev region := {y | F.Matches x y (A.e y)}

def product : Cycles.Transport.Product F.bundle (F.region x A) where
  Model := Line (F.a x)
  relative := MarkedLine.marks (F.a x) (F.b x)
  iso _ h := F.homeo A h
  preserves _ h z := (F.relative h z.val).symm
  projection := ⟨fun z => (F.homeo A z.2.1).symm ⟨z.val.2,z.2.2⟩,
    (A.reverse.comp continuous_subtype_val).subtype_mk _⟩
  inverse _ _ _ := rfl

theorem joint : (F.product x A).Joint :=
  A.apply (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)

theorem trivializes : F.space.Trivializes := by
  intro x
  obtain ⟨A,h⟩ := F.action x
  exact ⟨_,F.product x A,h,F.joint x A⟩

theorem stable : Local.Stable F.space := Local.of_product F.trivializes

end Family


end SharpPeriods.MarkedMotion
