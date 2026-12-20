module

public import PeriodPureCurve.Sections
public import PeriodPureCurve.Gap

@[expose] public section

/-! # Explicit kernels and cokernels of the twist differential -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureCurve
open DeRham

open Polynomial LaurentPolynomial

/-- The two-chart Čech differential for a Laurent transition. -/
def delta (s : ℤ) : P × P →ₗ[ℂ] L :=
  incl.toLinearMap.coprod (-((LinearMap.mulLeft ℂ (T s)).comp reverse.toLinearMap))

theorem delta_eq (s : ℤ) (x y) : delta s (x,y) = incl x - T s * reverse y := by
  rw [sub_eq_add_neg];rfl

theorem delta_range (s : ℤ) : (delta s).range = (gap s).ker := by
  ext x
  change (∃ y,delta s y = x) ↔ gap s x = 0
  rw [gap_zero]
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨a,-b,by rw [delta_eq,map_neg,mul_neg,sub_eq_add_neg]⟩
  rintro ⟨a,b,rfl⟩
  exact ⟨(a,-b),by rw [delta_eq,map_neg,mul_neg,sub_neg_eq_add]⟩

def kernel (s : ℤ) : Sections s ≃ₗ[ℂ] (delta s).ker := by
  let f := ((low s).prod (high s)).codRestrict (delta s).ker (fun z =>
    show delta s (low s z,high s z) = 0 by rw [delta_eq,match_sections,sub_self])
  refine LinearEquiv.ofBijective f ⟨fun x y h => ?_,?_⟩
  · have e : low s x = low s y := congrArg (fun t : (delta s).ker => t.val.1) h
    rw [←read_low s x,←read_low s y,e]
  rintro ⟨⟨u,v⟩,h⟩
  change delta s (u,v) = 0 at h
  rw [delta_eq,sub_eq_zero] at h
  obtain ⟨a,rfl,rfl⟩ := (global.mp h).exists
  exact ⟨a,Subtype.ext rfl⟩

def cokernel (s : ℤ) : (L ⧸ (delta s).range) ≃ₗ[ℂ] Gap s :=
  (Submodule.quotEquivOfEq _ _ (delta_range s)).trans
    ((gap s).quotKerEquivOfSurjective (fun v => ⟨fill s v,filled s v⟩))

theorem dimensions (s : ℤ) : Module.finrank ℂ (delta s).ker = Length s ∧
    Module.finrank ℂ (L ⧸ (delta s).range) = Width s :=
  ⟨(kernel s).finrank_eq.symm.trans (Module.finrank_fin_fun _),(cokernel s).finrank_eq.trans (Module.finrank_fin_fun _)⟩

theorem line_zero (w : Omega ℂ L 0) : ∃ x y,pull reverse 0 y - pull incl 0 x = w := by
  obtain ⟨a,b,h⟩ := splits 0 (by omega) (functions ℂ L w)
  refine ⟨(functions ℂ P).symm (-a),(functions ℂ P).symm b,(functions ℂ L).injective ?_⟩
  rw [map_sub,functor,functor,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
    h,T_zero,one_mul,map_neg,sub_neg_eq_add,add_comm]

theorem line_one (x y : Omega ℂ P 1) (h : pull incl 1 x = pull reverse 1 y) : x=0 ∧ y=0 := by
  have e := congrArg torus.coeff h
  rw [affine_transition,affine_transition,incl_X,reverse_X,dt_T,dt_inv,one_mul,neg_mul] at e
  have g : incl (affine.coeff x) = T (-2) * reverse (-affine.coeff y) := by
    rw [map_neg,mul_neg,e]
  obtain ⟨a,b⟩ := negative (by omega) g
  exact ⟨affine.coeff.injective (a.trans (map_zero _).symm),
    affine.coeff.injective ((neg_eq_zero.mp b).trans (map_zero _).symm)⟩

end SharpPeriods.PureCurve
