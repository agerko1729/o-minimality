module

public import PeriodRelativeBettiNerve.Subdivision

@[expose] public section

/-!
# Subdivision commutes with all horizontal maps
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set Cycles.Chains

namespace Object

variable (D : Object)

def subdivided : Map D.chains D.chains :=
  (D.faces.hom (fun i => subdivide (D.X i)) fun n i z => (subdivide_natural (D.face n i) z).symm).map

def prismMap (z : D.chains.V) : D.chains.V := fun i => sign i • prism (D.X i) (z i)

theorem prismMap_grade {z : D.chains.V} {k : ℤ} (h : z ∈ D.chains.grade k) :
    D.prismMap z ∈ D.chains.grade (k+1) := by
  intro i
  rw [show k+1-↑i = k-↑i+1 by omega]
  exact Submodule.smul_mem _ _ (prism_grade _ (h i))

theorem prism_steps (i : ℕ) (z : Chains (D.X (i+1))) :
    prism (D.X i) (D.rows.step i z) = D.rows.step i (prism (D.X (i+1)) z) := by
  change prism _ (alternating (fun j => send (D.face i j)) z) = alternating (fun j => send (D.face i j)) _
  rw [alternate (fun j => send (D.face i j)),alternate (fun j => send (D.face i j)),map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,prism_natural]

theorem prismMap_identity (z : D.chains.V) :
    D.chains.d (D.prismMap z) + D.prismMap (D.chains.d z) = z - D.subdivided z := by
  funext i
  change D.rows.step i (sign (i+1) • prism _ (z (i+1))) + sign i • differential _ (sign i • prism _ (z i)) +
    sign i • prism _ (D.rows.step i (z (i+1)) + sign i • differential _ (z i)) = z i - subdivide _ (z i)
  rw [Map.smul,map_smul,map_add,map_smul,smul_add,smul_smul,smul_smul,sign_sq,one_smul,one_smul,
    prism_steps,sign_next,neg_smul,← prism_identity]
  abel

end Object

namespace Over

variable {D : Object} {Y : TopCat.{0}} (p : Over D Y) {U : Set Y} {z : D.chains.V} {k : ℤ}

theorem refined (h : z ∈ p.window U) : D.subdivided z ∈ p.window U :=
  fun i j => action_within (mesh j) (h i j)

theorem moved (h : z ∈ p.window U) : D.prismMap z ∈ p.window U :=
  fun i => Submodule.smul_mem _ _ (prism_inside _ (h i))

theorem repeated (h : z ∈ D.chains.cycles k) (hu : z ∈ p.window U) (n : ℕ) :
    ∃ v ∈ D.chains.cycles k, v ∈ p.window U ∧ (∀ i j, v i j = Cycles.Chains.repeated (D.X i) j n (z i j)) ∧
      ∃ a ∈ D.chains.grade (k+1), a ∈ p.window U ∧ D.chains.d a = z-v := by
  induction n with
  | zero => exact ⟨z,h,hu,by simp,0,Submodule.zero_mem _,Submodule.zero_mem _,by simp⟩
  | succ n ih =>
    obtain ⟨v,hv,hw,hh,a,ha,he,hd⟩ := ih
    refine ⟨D.subdivided v,D.subdivided.cycle hv,p.refined hw,?_,a+D.prismMap v,
      Submodule.add_mem _ ha (D.prismMap_grade hv.1),Submodule.add_mem _ he (p.moved hw),?_⟩
    · intro i j
      rw [repeated_succ,← hh]
      rfl
    have e := D.prismMap_identity v
    have hz : D.prismMap 0 = 0 := by funext i;change sign i • prism _ 0 = 0;simp
    rw [show D.chains.d v = 0 from hv.2,hz,add_zero] at e
    rw [map_add,hd,e,sub_add_sub_cancel]

end Over

end SharpPeriods.Hyperdescent
