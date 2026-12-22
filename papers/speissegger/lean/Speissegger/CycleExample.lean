module

public import Speissegger.CycleAnswer
public import Speissegger.BoundaryQuestion
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-!
# The reference circle is a limit of cubic limit cycles

For every positive coefficient of the radial term the same
circle is isolated. The coefficient tends to zero at the
linear center used in the obstruction to arbitrary first hits.
-/

noncomputable section
open Set Filter Topology
namespace Speissegger.CycleExample
open Question CycleQuestion
open FamilyQuestion (Coeff)
open Hilbert16.Connector (basis)

set_option autoImplicit false

def radiusSq (z : Plane) := z.1^2+z.2^2
def circle : Set Plane := {z | radiusSq z = 1}
def velocity (ε : ℝ) (z : Plane) :=
  (ε * (1-radiusSq z) * z.1-z.2,z.1+ε * (1-radiusSq z) * z.2)
def coefficients (ε : ℝ) : Data 3 :=
  ((basis (0,1) (-1),basis (1,0) 1) : Data 3) + ε •
    ((basis (1,0) 1 + basis (3,0) (-1) + basis (1,2) (-1),
      basis (0,1) 1 + basis (2,1) (-1) + basis (0,3) (-1)) : Data 3)

theorem continuous_coefficients : Continuous coefficients :=
  continuous_const.add (continuous_id.smul continuous_const)

theorem hom_add (p q : Coeff 3) (z : Space) :
    homogeneous (p+q) z = homogeneous p z + homogeneous q z := by
  simp only [homogeneous,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem hom_scale (p : Coeff 3) (r : ℝ) (z : Space) :
    homogeneous (r • p) z = r * homogeneous p z := Sphere.Poincare.hom_scale p r z

theorem monomial (i j : Fin 4) (r : ℝ) (z : Plane) :
    homogeneous (k := 3) (basis (i,j) r) (z,1) =
      if i.val+j.val ≤ 3 then r * z.1^i.val * z.2^j.val else 0 := by
  simp [homogeneous,basis,ite_mul,terms]

theorem coefficient_eq (ε : ℝ) : (fun z => plane 3 (coefficients ε,z)) = velocity ε := by
  funext z
  apply Prod.ext
  · change homogeneous (k := 3) (basis (0,1) (-1) + ε •
      (basis (1,0) 1 + basis (3,0) (-1) + basis (1,2) (-1))) (z,1) = _
    norm_num [hom_add,hom_scale,monomial,velocity,radiusSq]
    ring
  change homogeneous (k := 3) (basis (1,0) 1 + ε •
    (basis (0,1) 1 + basis (2,1) (-1) + basis (0,3) (-1))) (z,1) = _
  norm_num [hom_add,hom_scale,monomial,velocity,radiusSq]
  ring

theorem coefficient_zero : (fun z => plane 3 (coefficients 0,z)) = Boundary.velocity 0 := by
  rw [coefficient_eq]
  funext z
  simp [velocity,Boundary.velocity]

theorem coefficients_ne {ε : ℝ} (h : 0 < ε) : coefficients ε ≠ coefficients 0 := by
  intro he
  have hh := congrArg (fun q => (plane 3 (q,(2,0))).1) he
  have hg (r : ℝ) := congrFun (coefficient_eq r) (2,0)
  rw [hg,hg] at hh
  norm_num [velocity,radiusSq] at hh
  exact h.ne' hh

def path (t : ℝ) : Plane := (Real.cos t,Real.sin t)

theorem path_mem (t : ℝ) : radiusSq (path t) = 1 := by
  dsimp [radiusSq,path]
  linarith [Real.sin_sq_add_cos_sq t]

theorem path_range : range path = circle := by
  refine Subset.antisymm (by rintro _ ⟨t,rfl⟩; exact path_mem t) ?_
  rintro ⟨x,y⟩ h
  change x^2+y^2 = 1 at h
  let z : ℂ := ⟨x,y⟩
  have hz : ‖z‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change x*x+y*y = 1
    simpa only [pow_two] using h
  have hn : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  refine ⟨z.arg,Prod.ext ?_ ?_⟩
  · change Real.cos z.arg = z.re
    simpa only [hn,one_mul] using Complex.norm_mul_cos_arg z
  change Real.sin z.arg = z.im
  simpa only [hn,one_mul] using Complex.norm_mul_sin_arg z

theorem circle_periodic (ε : ℝ) : Dulac.IsPeriodicOrbit (velocity ε) circle := by
  refine ⟨path,fun t => ?_,⟨_,Real.two_pi_pos,fun t => Prod.ext (Real.cos_periodic t) (Real.sin_periodic t)⟩,
    ⟨0,Real.pi,?_⟩,path_range⟩
  · apply ((Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)).congr_deriv
    simp only [velocity,path_mem,sub_self,mul_zero,zero_mul,zero_sub,add_zero]
    rfl
  intro he
  have hh := congrArg Prod.fst he
  norm_num [path] at hh

theorem radius_deriv {η : ℝ → Plane} {ε t : ℝ} (h : HasDerivAt η (velocity ε (η t)) t) :
    HasDerivAt (radiusSq ∘ η) (2*ε*radiusSq (η t)*(1-radiusSq (η t))) t := by
  have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  apply ((hx.pow 2).add (hy.pow 2)).congr_deriv
  dsimp [velocity,radiusSq]
  ring

theorem circle_isolated {ε : ℝ} (he : 0 < ε) : LimitCycle univ (velocity ε) circle := by
  have hreg : ContDiff ℝ 1 (velocity ε) := by
    rw [← coefficient_eq]
    exact polynomial_regular 3 _
  have hc := circle_periodic ε
  let U := {z | 0 < radiusSq z}
  have hr : Continuous radiusSq := (continuous_fst.pow 2).add (continuous_snd.pow 2)
  apply limit_iff.mpr
  refine ⟨hc,U,isOpen_lt continuous_const hr,fun _ hz => ?_,fun D hD hsub => ?_⟩
  · change 0 < radiusSq _
    rw [show radiusSq _ = 1 from hz]
    exact zero_lt_one
  obtain ⟨z,hz,hmax⟩ := hD.isCompact.exists_isMaxOn hD.isConnected.nonempty hr.continuousOn
  have hp : 0 < radiusSq z := hsub hz
  have hunit : radiusSq z = 1 := by
    obtain ⟨η,hη,_,_,hk⟩ := hD
    obtain ⟨t,ht⟩ := hk.symm ▸ hz
    have ht' : IsLocalMax (radiusSq ∘ η) t :=
      Eventually.of_forall fun s => by
        change radiusSq (η s) ≤ radiusSq (η t)
        rw [ht]
        exact hmax (hk ▸ mem_range_self s)
    have hh := ht'.hasDerivAt_eq_zero (radius_deriv (hη t))
    rw [ht] at hh
    have hn : 2*ε*radiusSq z ≠ 0 := by positivity
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hn)).symm
  exact hD.eq_of_meet hc hreg.locallyLipschitz ⟨z,hz,hunit⟩

theorem cubic_circle :
    ∃ (a : ℝ → Data 3), Continuous a ∧ (fun z => plane 3 (a 0,z)) = Boundary.velocity 0 ∧
      (∀ ε, (fun z => plane 3 (a ε,z)) = velocity ε) ∧
      (∀ ε > (0:ℝ), a ε ≠ a 0 ∧ LimitCycle univ (fun z => plane 3 (a ε,z)) circle) ∧
      ∃ (d : germs → ℝ) (P : Predicates) (m : ℕ) (W : Fin m → Set (Data 3 × Plane)),
        OMinimal (Question.language (functions d) P) ∧
        (∀ i, Detects (Question.language (functions d) P) (plane 3) univ univ id (fun a z => plane 3 (a,z)) (W i)) ∧
        ∀ ε > (0:ℝ), ∃ i, ∃ x ∈ circle, (a ε,x) ∈ W i ∧
          IsolatedFixed (transition (plane 3) univ univ id (W i)) (a ε) x.1 := by
  have hc {ε : ℝ} (he : 0 < ε) : LimitCycle univ (fun z => plane 3 (coefficients ε,z)) circle := by
    rw [coefficient_eq]
    exact circle_isolated he
  obtain ⟨d,P,_,_,hm,_,hd⟩ := cycle_answer
  obtain ⟨m,W,hw,hh⟩ := (hd 3).1
  refine ⟨coefficients,continuous_coefficients,coefficient_zero,coefficient_eq,
    fun _ he => ⟨coefficients_ne he,hc he⟩,d,P,m,W,hm,hw,fun ε he => ?_⟩
  obtain ⟨i,x,hx,hi⟩ := hh _ _ (hc he).1
  exact ⟨i,x,hx,hi,((hw i).2.2.2.2.2.2 _ _).mpr ⟨x,hi,rfl,circle,hc he,subset_univ _,hx⟩⟩

end Speissegger.CycleExample
