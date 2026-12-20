module

public import PeriodPureForms.Filtration

@[expose] public section

/-! # Griffiths transversality for the ordinary relative form filtration -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureForms
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleRelative
attribute [local instance] AlgebraicBundleRelative.scalar
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
variable (S : Rings K G)
/-- Discard components of form degree below p. This projection
need not commute with the differential. -/
def cut (p : ℤ) : Module.End ℂ S.rel.E where
  toFun v i n := if (n : ℤ) < p then 0 else v i n
  map_add' v w := by funext i n; by_cases h : (n:ℤ) < p <;> simp [h]
  map_smul' c v := by funext i n; by_cases h : (n:ℤ) < p <;> simp [h]

theorem cut_mem (p v) : cut S p v ∈ forms S p := fun _ _ h => ite_eq_left h

theorem cut_fixed {p v} (h : v ∈ forms S p) : cut S p v = v := by
  funext i n
  change (if (n : ℤ) < p then 0 else v i n) = v i n
  split
  · exact (h i n (by assumption)).symm
  · rfl

variable {n : ℕ} (T : Coframe.Coordinates ℂ K (Fin n)) (h : S.Sub T)
abbrev sequence := (S.family T h).O

theorem cut_forget (p v) :
    (sequence S T h).π.f (cut S.abs p v) = cut S p ((sequence S T h).π.f v) := by
  funext i k
  change forget K (S.R i) k (if (k:ℤ) < p then 0 else v i k) =
    if (k:ℤ) < p then 0 else forget K (S.R i) k (v i k)
  split <;> simp only [map_zero]

theorem cut_wedge (p : ℤ) (j : Fin n) (v) :
    (sequence S T h).ω j (cut S.abs (p-1) v) = cut S.abs p ((sequence S T h).ω j v) := by
  funext i k
  cases k with
  | zero =>
    change G.sign i • (0 : DeRham.Omega ℂ (S.R i) 0) = if (0 : ℤ) < p then 0 else G.sign i • 0
    simp
  | succ k =>
    let a := AlgebraicBundleRelative.t (S.R i) T j
    change G.sign i • DeRham.wedge ℂ a k (if (k:ℤ) < p-1 then 0 else v i k) =
      if ((k+1:ℕ):ℤ) < p then 0 else G.sign i • DeRham.wedge ℂ a k (v i k)
    simp only [show ((k+1:ℕ):ℤ) < p ↔ (k:ℤ) < p-1 by omega]
    split <;> simp only [map_zero,smul_zero]

/-- A filtered cocycle lifts to an absolute cochain with the same
truncation. The coefficients after taking its differential begin
one form degree earlier. -/
theorem witness {p : ℤ} (z : S.rel.Z) (hz : z.val ∈ forms S p) :
    ∃ v u, (sequence S T h).Witness v u ∧ (sequence S T h).π.f v = z.val ∧ ∀ i, (sequence S T h).π.f (u i) ∈ forms S (p-1) := by
  obtain ⟨w,hw⟩ := (sequence S T h).onto z.val
  let v := cut S.abs p w
  have ev : (sequence S T h).π.f v = z.val := by rw [show v = cut S.abs p w from rfl,cut_forget,hw,cut_fixed S hz]
  obtain ⟨u,hu⟩ := (sequence S T h).exact (S.absolute.d v) (by rw [← Map.chain,ev]; exact z.prop)
  refine ⟨v,fun i => cut S.abs (p-1) (u i),?_,ev,?_⟩
  · have hv := differential S.abs p v (cut_mem S.abs p w)
    change S.absolute.d v = ∑ i, (sequence S T h).ω i (cut S.abs (p-1) (u i))
    refine ((cut_fixed S.abs hv).symm.trans (congrArg (cut S.abs p) hu.symm)).trans ?_
    change cut S.abs p (∑ i, (sequence S T h).ω i (u i)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (cut_wedge S T h p j (u j)).symm
  intro i
  rw [cut_forget]
  exact cut_mem S _ _

/-- Griffiths transversality for the geometric connecting
connection on the ordinary relative total cohomology. -/
theorem transverse (k : ℕ) (p : ℤ) (i : Fin n) (x : S.H k) (hx : x ∈ F S k p) :
    ((S.respects T h).operators k).d i x ∈ F S k (p-1) := by
  obtain ⟨z,_,hf,he⟩ := ((filtration S).mem k p x).mp hx
  obtain ⟨v,u,hu,hv,hw⟩ := witness S T h z hf
  let y := (sequence S T h).slot hu i
  have e : (sequence S T h).op i x.val = S.rel.cls y := by
    rw [←he]
    exact (sequence S T h).formula hu i z y hv rfl
  refine ⟨y,hw i,?_⟩
  exact (congrArg (S.grade.at' k) e.symm).trans (S.grade.fixes k (((S.respects T h).operators k).d i x))

end SharpPeriods.PureForms
