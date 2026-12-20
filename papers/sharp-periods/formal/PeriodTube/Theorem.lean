module

public import Mathlib.Analysis.Complex.OperatorNorm
public import PeriodTube.Contraction

@[expose] public section

/-!
# A tube, its slit cover and the two overlap sectors
-/

namespace SharpPeriods.Tube

open Set Function Topology Filter

set_option autoImplicit false

noncomputable section

/-!
## Open sectors in the normal complex coordinate
-/

section bShape

variable (f g : ℂ →L[ℝ] ℝ)

def shape := {z : ℂ | f z ≠ 0 ∨ 0 < g z}

def zone (x : disc) (hf : f x = 0) (hg : 0 < g x) : Sector (shape f g) where
  open' := (isOpen_ne_fun f.continuous continuous_const).union (isOpen_lt continuous_const g.continuous)
  ray r hr z := by
    change f (r • z) ≠ 0 ∨ 0 < g (r • z) ↔ f z ≠ 0 ∨ 0 < g z
    rw [map_smul,map_smul]
    simp [smul_eq_mul,hr.ne',hr]
  center := x
  inside := ⟨x.prop,.inr hg⟩
  star := by
    intro y hy a b ha hb hab
    rcases eq_or_lt_of_le hb with rfl | hp
    · simp only [add_zero] at hab
      rw [zero_smul,add_zero,hab,one_smul]
      exact Or.inr hg
    rcases hy with h | h
    · left
      simp only [map_add,map_smul,hf,smul_eq_mul,mul_zero,zero_add]
      exact mul_ne_zero hp.ne' h
    · right
      simp only [map_add,map_smul,smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hg.le) (mul_pos hp h)

def slitPlus := {z : ℂ | z.im ≠ 0 ∨ z.re < 0}
def slitMinus := {z : ℂ | z.im ≠ 0 ∨ 0 < z.re}
def upper := {z : ℂ | 0 < z.im}
def lower := {z : ℂ | z.im < 0}

def plus : Sector slitPlus := by
  rw [show slitPlus = shape Complex.imCLM (-Complex.reCLM) by ext z; simp [slitPlus,shape]]
  exact zone _ _ ⟨-(1/2:ℂ),mem_ball_zero_iff.mpr (by norm_num)⟩ (by norm_num) (by norm_num)

def minus : Sector slitMinus :=
  zone Complex.imCLM Complex.reCLM ⟨(1/2:ℂ),mem_ball_zero_iff.mpr (by norm_num)⟩ (by norm_num) (by norm_num)

def above : Sector upper := by
  rw [show upper = shape 0 Complex.imCLM by ext z; simp [upper,shape]]
  exact zone _ _ ⟨Complex.I/2,mem_ball_zero_iff.mpr (by norm_num)⟩ (by simp) (by norm_num)

def below : Sector lower := by
  rw [show lower = shape 0 (-Complex.imCLM) by ext z; simp [lower,shape]]
  exact zone _ _ ⟨-(Complex.I/2),mem_ball_zero_iff.mpr (by norm_num)⟩ (by simp) (by norm_num)

end bShape

/-!
## The two slit neighborhoods cover the punctured tube
-/

section bGluing

theorem slits : slitPlus ∪ slitMinus = {z : ℂ | z ≠ 0} := by
  ext z
  change (z.im ≠ 0 ∨ z.re < 0) ∨ (z.im ≠ 0 ∨ 0 < z.re) ↔ z ≠ 0
  by_cases h : z.im = 0
  · simp [Complex.ext_iff,h]
  · simp [h,Complex.ext_iff]

theorem split : slitPlus ∩ slitMinus = upper ∪ lower := by
  ext z
  change (z.im ≠ 0 ∨ z.re < 0) ∧ (z.im ≠ 0 ∨ 0 < z.re) ↔ 0 < z.im ∨ z.im < 0
  rw [lt_or_lt_iff_ne,ne_comm (a := 0)]
  exact ⟨fun hx he => (hx.1.resolve_left (not_not.mpr he)).not_gt (hx.2.resolve_left (not_not.mpr he)),
    fun h => ⟨.inl h,.inl h⟩⟩

namespace Chart
variable {X Y : Type} [TopologicalSpace X] {q : X → ℂ × Y} (T : Chart q)

theorem union (s t : Set ℂ) : T.sector (s ∪ t) = T.sector s ∪ T.sector t := by
  ext x
  exact and_or_left

theorem inter (s t : Set ℂ) : T.sector (s ∩ t) = T.sector s ∩ T.sector t := by
  ext x
  simp only [sector,mem_inter_iff,mem_ofPred_eq]
  tauto

theorem cover : T.sector slitPlus ∪ T.sector slitMinus = T.U \ fiber q := by rw [← T.union,slits]; rfl

theorem overlap : T.sector slitPlus ∩ T.sector slitMinus = T.sector upper ∪ T.sector lower := by
  rw [← T.inter,← T.union,split]

theorem disjoint : Disjoint (T.sector upper) (T.sector lower) := Set.disjoint_left.mpr fun x h₁ h₂ =>
  (show 0 < (q x).1.im from h₁.2).not_gt h₂.2

end Chart

end bGluing

/-!
## A tube, its slit cover and the two overlap sectors
-/

section bClaim

structure Claims : Prop where
  exists_chart : ∀ (X Y : Type) [MetricSpace X] [TopologicalSpace Y] (q : X → ℂ × Y),
    IsLocalHomeomorph q → Nonempty (Chart q)
  whole : ∀ (X Y : Type) [TopologicalSpace X] (q : X → ℂ × Y) (T : Chart q),
    ∃ e : ContinuousMap.HomotopyEquiv T.U (fiber q),
      (∀ x, e.toFun x = T.retract x) ∧ ∀ y, e.invFun y = ⟨y,T.contains y.prop⟩
  sectors : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (q : X → ℂ × Y)
    (_ : Continuous q) (T : Chart q), T.sector slitPlus ∪ T.sector slitMinus = T.U \ fiber q ∧
      T.sector slitPlus ∩ T.sector slitMinus = T.sector upper ∪ T.sector lower ∧
      Disjoint (T.sector upper) (T.sector lower) ∧
      ∀ s ∈ ({slitPlus,slitMinus,upper,lower} : Set (Set ℂ)), IsOpen (T.sector s) ∧
        ∃ e : ContinuousMap.HomotopyEquiv (T.sector s) (fiber q),
          ∀ x, e.toFun x = T.retract (T.includeSector x)

theorem verified : Claims where
  exists_chart _ _ _ _ q h := construct q h
  whole _ _ _ _ T := ⟨T.equivalence,T.maps,T.inverse⟩
  sectors _ _ _ _ _ h T := by
    refine ⟨T.cover,T.overlap,T.disjoint,fun s hs => ?_⟩
    have he : Nonempty (Sector s) := by
      rcases hs with rfl|rfl|rfl|rfl
      · exact ⟨plus⟩
      · exact ⟨minus⟩
      · exact ⟨above⟩
      · exact ⟨below⟩
    obtain ⟨u⟩ := he
    exact ⟨T.sector_open h u.open',T.sectorEquiv u,T.sector_apply u⟩

end bClaim

end
end SharpPeriods.Tube
