module

public import PeriodSchmidScale.Asymptotic

@[expose] public section

/-!
# Inclusion of the exponentiated graded flags in any rescaled limit
-/

noncomputable section

namespace SharpPeriods.SchmidScale

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}
open SchmidSplit (Grade Pieces)
open NormedSpace (exp)
open Filter
open scoped Topology
variable (d : Fin r → ℤ) (t : ℝ) (N Q : Mat r)


abbrev lift (Z : Mat r) (X : Submodule ℂ (Vec r)) := (graded d X).map (exp Z).mulVecLin
def Approaches (N : Mat r) (b : ℂ) (A : ℝ → Submodule ℂ (Vec r)) (X : Submodule ℂ (Vec r)) :=
  ∀ v∈X,∃ x, Fast x v ∧ ∀ᶠ t in atTop,travel t N b *ᵥ x t∈A t

theorem lift_rank (Z : Mat r) (X : Submodule ℂ (Vec r)) : rank (lift d Z X)=rank X := by
  have h : Injective ((exp Z).mulVecLin.domRestrict (graded d X)) :=
    (mulVec_injective_of_isUnit (isUnit_exp Z)).comp Subtype.val_injective
  have u := LinearMap.finrank_range_of_inj h
  rw [LinearMap.range_domRestrict] at u
  exact u.trans (rank_eq d X)

variable {n : ℕ} {l : Filter ℝ} [l.NeBot] (P : ℝ → Pieces r n) (U : Pieces r n)
def Projects := ∀ i,Tendsto (fun t => zoom d t ((P t).E i)) l (𝓝 (U.E i))

theorem within (e : l ≤ atTop) (g : Projects (l := l) d P U) (a : drops d N) {b : ℂ}
    (s : Fin n → Prop) (X : Submodule ℂ (Vec r))
    (h : Approaches N b (fun t => (P t).supported s) X) :
    lift d (initial d N) X ≤ U.supported s := by
  apply Submodule.map_le_iff_le_comap.mpr
  refine iSup_le fun k => ?_
  rintro _ ⟨v,⟨w,m⟩,rfl⟩ i hi
  obtain ⟨x,f,z⟩ := h v w
  let y := fun t => travel t N b *ᵥ x t
  have p := (travel_limit d N a b f m).mono_left e
  have q := eval_limit (g i) p
  refine tendsto_nhds_unique_of_eventuallyEq q tendsto_const_nhds ?_
  filter_upwards [e z,e (eventually_gt_atTop (0:ℝ))] with t ht ht'
  change zoom d t ((P t).E i) *ᵥ (((t^(-k):ℝ):ℂ) • (dilation d t *ᵥ y t))=0
  have j : (P t).E i *ᵥ y t=0 := ht i hi
  rw [zoom,mulVec_smul,mulVec_mulVec,mul_assoc,inv_dilation _ _ ht'.ne',mul_one,
    ← mulVec_mulVec,j,mulVec_zero,smul_zero]

theorem equal_flags (Z : Mat r) (p : ℤ) (X Y : Submodule ℂ (Vec r))
    (x : lift d Z X ≤ U.top p) (y : lift d (-Z) Y ≤ U.bottom p)
    (dims : rank X+rank Y=r) : lift d Z X=U.top p ∧ lift d (-Z) Y=U.bottom p := by
  have u : Disjoint (U.top p) (U.bottom p) := by
    refine Submodule.disjoint_def.mpr fun v a b => ?_
    rw [← U.sum v]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases t : (i.val:ℤ)<p
    · exact a i t.not_ge
    exact b i t
  have h := Submodule.finrank_add_finrank_le_of_disjoint u
  have a := Submodule.finrank_mono x
  have b := Submodule.finrank_mono y
  rw [← lift_rank d Z X,← lift_rank d (-Z) Y] at dims
  change rank _ ≤ rank _ at a b
  simp only [Vec,Module.finrank_pi,Fintype.card_fin] at h
  have q (A B C D : ℕ) (x : A≤C) (y : B≤D) (z : C+D≤r) (t : A+B=r) : A=C ∧ B=D := by omega
  obtain ⟨u,v⟩ := q _ _ _ _ a b h dims
  exact ⟨Submodule.eq_of_le_of_finrank_eq x u,Submodule.eq_of_le_of_finrank_eq y v⟩


end SharpPeriods.SchmidScale
