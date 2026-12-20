module

public import PeriodPureDuo

@[expose] public section

/-! # Kernels, cokernels and duality of sums of Laurent twists -/

noncomputable section

open Function Set
open scoped Classical
namespace SharpPeriods.PureLaurent
open PureCurve PureTwoRows
variable {J:Type} (d:J→ℤ)

abbrev Diff := LinearMap.piMap (fun i=>delta (d i))
abbrev Gaps := LinearMap.piMap (fun i=>gap (d i))

def kernel : (Diff d).ker ≃ₗ[ℂ] (∀i,(delta (d i)).ker) where
  toFun a i:=⟨a.val i,congrFun a.prop i⟩
  invFun a:=⟨fun i=>(a i).val,funext fun i=>(a i).prop⟩
  left_inv _:=rfl
  right_inv _:=rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

theorem range_eq : (Diff d).range=(Gaps d).ker:=by
  apply Submodule.ext
  intro x
  have h (i) : (∃y,delta (d i) y=x i) ↔ gap (d i) (x i)=0 :=
    SetLike.ext_iff.mp (delta_range _) _
  constructor
  · rintro ⟨y,hy⟩
    exact funext (fun i=>(h i).mp ⟨y i,congrFun hy i⟩)
  intro t
  choose y hy using fun i=>(h i).mpr (congrFun t i)
  exact ⟨y,funext hy⟩

def cokernel : ((J→L) ⧸ (Diff d).range) ≃ₗ[ℂ] (∀i,Gap (d i)) :=
  (Submodule.quotEquivOfEq _ _ (range_eq d)).trans
    ((Gaps d).quotKerEquivOfSurjective (fun x =>
      ⟨fun i=>fill (d i) (x i),funext fun i=>filled (d i) (x i)⟩))

variable [Fintype J]

def left := ∑i,Length (d i)
def right := ∑i,Width (d i)

theorem size {M:J→Type} [∀i,AddCommGroup (M i)] [∀i,Module ℂ (M i)]
    {f:J→ℕ} (h:∀i,Size (M i) (f i)) : Size (∀i,M i) (∑i,f i):=by
  have:∀i,FiniteDimensional ℂ (M i):=fun i=>(h i).finite
  exact ⟨inferInstance,(Module.finrank_pi_fintype ℂ).trans (Finset.sum_congr rfl (fun i _=>(h i).rank))⟩

theorem dimensions : Dimensions (Diff d) (left d) (right d) :=
  ⟨(size (fun i=>(twist (d i)).sections)).transfer (kernel d),
   (size (fun i=>Size.coordinates (Width (d i)))).transfer (cokernel d)⟩

def dual (e:J≃J) (i:J) := -2 - d (e i)

theorem duality (e:J≃J) : Dimensions (Diff (dual d e)) (right d) (left d) := by
  have a:left (dual d e)=right d:=by
    change (∑i,Length _) = ∑i,Width _
    rw [←Equiv.sum_comp e (fun i=>Width (d i))]
    apply Finset.sum_congr rfl
    intro i _
    unfold Length Width dual
    omega
  have b:right (dual d e)=left d:=by
    change (∑i,Width _) = ∑i,Length _
    rw [←Equiv.sum_comp e (fun i=>Length (d i))]
    apply Finset.sum_congr rfl
    intro i _
    unfold Length Width dual
    omega
  rw [←a,←b];exact dimensions _

end SharpPeriods.PureLaurent
