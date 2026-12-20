module

public import PeriodAdmissibleGraded.Drop
public import PeriodAdmissibleGraded.Spacing
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# An extension with different outcomes at adjacent and separated weights
-/

noncomputable section

namespace SharpPeriods.AdmissibleGraded

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

open AdmissibleWeights

namespace Plane

abbrev E := ℚ × ℚ

def N : Module.End ℚ E where
  toFun v := (v.2,0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def W : Fin 3 → Submodule ℚ E := ![⊥,N.ker,⊤]
def center (d : ℤ) : Fin 2 → ℤ := ![0,d]

theorem nil : N^2=0 := by
  apply LinearMap.ext
  intro v
  rfl

theorem grade : Trivial N W := by
  intro i
  fin_cases i
  · exact fun _ hv => hv
  exact fun _ _ => show (0,0)=(0,0) from rfl

theorem chain {d : ℤ} (hd : 0≤d) : Chain N W (center d) := by
  have hw : Monotone W := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [W] at *
  refine ⟨rfl,rfl,hw,?_,?_⟩
  · intro i j e
    fin_cases i <;> fin_cases j <;> simp [center,hd] at *
  intro i
  cases i using Fin.cases with
  | zero => rintro v rfl;exact map_zero _
  | succ j => exact fun _ hv => hw (Fin.castSucc_le_succ j) (grade j hv)

/-- The extension never splits equivariantly. -/
theorem nonsplit : ¬ RelativeMonodromy.Split N W := by
  rintro h
  obtain ⟨p,hp,e⟩ := h 1
  have hh : N (p (0,1))=0 := hp.into _
  rw [e, hp.fixes _ (grade 1 (show (0,1) ∈ W 2 from Submodule.mem_top))] at hh
  exact one_ne_zero (congrArg Prod.fst hh)

theorem exact_gap {d : ℤ} (hd : 0≤d) :
    (∃ H,RelativeMonodromy.Relative N W (center d) H) ↔ 2≤d := by
  constructor
  · rintro ⟨H,hH⟩
    by_contra! bad
    have h := drops (chain hd) hH grade 1 (show (0,1) ∈ W 2 from Submodule.mem_top)
    have h' := under (chain hd) 0 (d-2) (show d-2<0 by omega) h
    have hz : N (0,1)=0 := h'
    exact one_ne_zero (congrArg Prod.fst hz)
  intro h
  have s : Spaced (center d) := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [center,h] at *
  exact ⟨_,relative (chain hd) (spaced (chain hd) s grade)⟩

end Plane

end SharpPeriods.AdmissibleGraded
