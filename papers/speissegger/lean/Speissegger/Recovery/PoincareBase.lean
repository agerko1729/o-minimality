module

public import Speissegger.Recovery.SphereFrame
public import Hilbert16.Connectors.Expansion

@[expose] public section

/-!
# The degree-d homogenizations

We use the coefficient array of the planar project and retain
exactly the terms of total degree at most d. The representation
argument adapts Hilbert16.Connectors.Expansion.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Connector

namespace Speissegger.Sphere.Poincare

set_option autoImplicit false

variable {d : ℕ}

def terms (d : ℕ) : Finset (Mon d) := Finset.univ.filter (fun i => i.1.val+i.2.val ≤ d)
def hom (p : Coeff d) (z : Space) :=
  ∑ i ∈ terms d, p i * z.1.1^i.1.val * z.1.2^i.2.val * z.2^(d-(i.1.val+i.2.val))
def lift (q : Data d) (z : Space) : Space := ((hom q.1 z,hom q.2 z),0)
def planar (q : Data d) (z : Plane) := (lift q (z,1)).1
def field (d : ℕ) (w : Data d × Space) :=
  lift w.1 w.2 - dot w.2 (lift w.1 w.2) • w.2

theorem terms_iff (i : Mon d) : i ∈ terms d ↔ i.1.val+i.2.val ≤ d := by simp [terms]

theorem hom_scale (p : Coeff d) (r : ℝ) (z : Space) : hom (r • p) z = r * hom p z := by
  simp [hom,Finset.mul_sum,mul_assoc]

theorem lift_scale (q : Data d) (r : ℝ) (z : Space) : lift (r • q) z = r • lift q z := by
  simp [lift,hom_scale]

theorem field_scale (q : Data d) (r : ℝ) (z : Space) : field d (r • q,z) = r • field d (q,z) := by
  unfold field
  rw [lift_scale,dot_smul,smul_sub,smul_smul]

theorem tangent (q : Data d) (z : Space) (hz : z ∈ globe) : dot z (field d (q,z)) = 0 := by
  unfold field
  rw [dot_sub,dot_smul,show dot z z = 1 from hz,mul_one,sub_self]

theorem hom_degree (p : Coeff d) (r : ℝ) (z : Space) : hom p (r • z) = r^d * hom p z := by
  unfold hom
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h := (terms_iff i).mp hi
  have he : r^i.1.val * r^i.2.val * r^(d-(i.1.val+i.2.val)) = r^d := by
    rw [← pow_add,← pow_add,Nat.add_sub_of_le h]
  rw [← he]
  dsimp
  rw [mul_pow,mul_pow,mul_pow]
  ring

theorem lift_degree (q : Data d) (r : ℝ) (z : Space) : lift q (r • z) = r^d • lift q z := by
  simp [lift,hom_degree]

theorem analytic_hom (w : Coeff d × Space) : AnalyticAt ℝ (fun w : Coeff d × Space => hom w.1 w.2) w := by
  apply Finset.analyticAt_fun_sum
  intro i _
  have h : AnalyticAt ℝ (fun w : Coeff d × Space => w.2.1) w := analyticAt_fst.comp analyticAt_snd
  exact (((((ContinuousLinearMap.proj i : Coeff d →L[ℝ] ℝ).analyticAt _).comp analyticAt_fst).mul
    ((analyticAt_fst.comp h).fun_pow _)).mul ((analyticAt_snd.comp h).fun_pow _)).mul
    ((analyticAt_snd.comp analyticAt_snd).fun_pow _)

theorem analytic_field (d : ℕ) (w : Data d × Space) : AnalyticAt ℝ (field d) w := by
  have h : AnalyticAt ℝ (fun w : Data d × Space => lift w.1 w.2) w :=
    (((analytic_hom _).comp ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd)).prod
      ((analytic_hom _).comp ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))).prod analyticAt_const
  exact h.sub ((analytic_dot analyticAt_snd h).smul analyticAt_snd)

theorem hom_basis {i : Mon d} (hi : i ∈ terms d) (a : ℝ) (z : Plane) :
    hom (basis i a) (z,1) = a*z.1^i.1.val*z.2^i.2.val := by
  simp [hom,basis,ite_mul,hi]

theorem hom_sum {ι : Type} (s : Finset ι) (f : ι → Coeff d) (z : Space) :
    hom (∑ i ∈ s, f i) z = ∑ i ∈ s, hom (f i) z := by
  simp only [hom,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem represent {P : Poly} (hd : P.totalDegree ≤ d) :
    ∃ p : Coeff d, ∀ z, hom p (z,1) = eval P z := by
  classical
  have hb (i : P.support) (j : Fin 2) : i.val j < d+1 :=
    Nat.lt_succ_of_le ((MvPolynomial.le_degreeOf_of_mem_support j i.property).trans
      ((MvPolynomial.degreeOf_le_totalDegree P j).trans hd))
  let idx := fun i : P.support => ((⟨i.val 0,hb i 0⟩,⟨i.val 1,hb i 1⟩) : Mon d)
  have ht (i : P.support) : idx i ∈ terms d := by
    have h := (MvPolynomial.le_totalDegree i.property).trans hd
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at h
    exact (terms_iff _).mpr h
  let f := fun i : P.support => basis (idx i) (P.coeff i.val)
  refine ⟨∑ i, f i,fun z => ?_⟩
  rw [hom_sum,eval_plane_sum,← Finset.sum_attach P.support]
  apply Finset.sum_congr rfl
  intro i _
  rw [show f i = basis (idx i) (P.coeff i.val) from rfl,hom_basis (ht i)]
  simp [idx,mul_assoc]

theorem represent_field {P Q : Poly} (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d) :
    ∃ p : Data d, planar p = Dulac.field P Q := by
  obtain ⟨u,hu⟩ := represent hp
  obtain ⟨v,hv⟩ := represent hq
  exact ⟨(u,v),funext fun z => Prod.ext (hu z) (hv z)⟩

end Speissegger.Sphere.Poincare
