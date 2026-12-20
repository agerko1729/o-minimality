module

public import PeriodMarkedScheme.Loop

@[expose] public section

/-!
# The rational relative monodromy filtration on the actual derived stalk
-/

noncomputable section

namespace SharpPeriods.MarkedScheme

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)


variable [Smooth (affine B).hom]
open RelativeBetti.Monodromy (forms)
open MarkedWeights (centers)
open RelativeBetti.Monodromy (scalar)
open AdmissibleBetti (NC NQ rational C2)
open AdmissibleWeights (Chain)
open AdmissibleGraded (Trivial level)
variable {x : Pt B} (γ : Path x x)

theorem lowers : Trivial (NC (pair M) γ) (W M x) := by
  rw [log]
  intro i
  fin_cases i
  · rintro _ ⟨v,hv,rfl⟩
    change (AdmissibleBetti.TC (pair M) γ-1) (read M x v)=0
    rw [difference,show MarkedWeights.N (model M) γ v=0 from MarkedWeights.kills _ _ _ hv,map_zero]
  intro v _
  obtain ⟨w,rfl⟩ := (read M x).surjective v
  exact ⟨_,MarkedWeights.lowers _ _ _ w,(difference M γ w).symm⟩

theorem lowersQ : Trivial (NQ (pair M) γ) (rational (W M) x) := by
  intro i v hv
  change scalar (pair M) x (NQ (pair M) γ v) ∈ W M x i.castSucc
  rw [← AdmissibleBetti.compare]
  exact lowers M γ i hv

theorem formula {R E : Type} [CommRing R] [AddCommGroup E] [Module R E]
    {N T : Module.End R E} {U : Fin 3 → Submodule R E}
    (h : Chain T U centers) (p : Trivial N U) (L : ℤ → Submodule R E) :
    RelativeMonodromy.Relative N U centers L ↔ L=level U centers := by
  have s : Chain N U centers := by
    obtain ⟨a,b,c,d,_⟩ := h
    refine ⟨a,b,c,d,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => rw [a];rintro v rfl;exact map_zero _
    | succ j => exact fun _ hv => c (Fin.castSucc_le_succ j) (p j hv)
  rw [(AdmissibleGraded.result s p).formula]
  exact and_iff_right (AdmissibleGraded.spaced s MarkedWeights.spacing p)

theorem relative (L : ℤ → Submodule ℚ (AdmissibleBetti.Q (pair M) x)) :
    RelativeMonodromy.Relative (NQ (pair M) γ) (rational (W M) x) centers L ↔
      L=level (rational (W M) x) centers :=
  formula ((weights M).stalk γ) (lowersQ M γ) L

theorem admissible : C2 γ (W M) centers := ⟨_,(relative M γ _).mpr rfl⟩


end SharpPeriods.MarkedScheme
