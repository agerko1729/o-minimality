module
public import PatchCover

/-! Refinement of the cover and positive weights preserve the unoriented
    periodic images and their isolation. -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.AnalyticLines
open Question FamilyQuestion Cyclicity
set_option autoImplicit false

variable {k m : ℕ} {K : Set (Param k)} {ι : Type} (L : Family K ι)
  (P : Fin m → Patch k) (idx : Fin m → ι)
  (href : ∀ i, Refines L (P i) (idx i)) (a : Param k) (ha : a ∈ K)

include href ha

theorem patch_agreement (i j : Fin m) :
    ∃ f : {p : Space // p ∈ sphere} → ℝ,
      ContinuousOn f {x | (a,x.val) ∈ (P i).active ∩ (P j).active} ∧
      ∀ x, (a,x.val) ∈ (P i).active ∩ (P j).active →
        f x ≠ 0 ∧ (P j).V (a,x.val) = f x • (P i).V (a,x.val) := by
  obtain ⟨f,hf,hij⟩ := L.agree a ha (idx i) (idx j)
  refine ⟨f,hf.mono (fun _ h => ⟨(href i).1 h.1,(href j).1 h.2⟩),?_⟩
  intro x h
  rw [(href i).2 ⟨h.1,ha,x.property⟩,(href j).2 ⟨h.2,ha,x.property⟩]
  exact hij x ⟨(href i).1 h.1,(href j).1 h.2⟩

variable (hc : ∀ p ∈ sphere, ∃ i, (a,p) ∈ (P i).active)
include hc

private theorem parallel {p X : Space} (hp : p ∈ sphere) (hx : X ≠ 0) :
    (∃ i, (a,p) ∈ L.D i ∧ ∃ t : ℝ, X = t • L.V i (a,p)) ↔
      ∃ (j : Fin m) (t : ℝ), X = t • generators P j (a,p) := by
  constructor
  · rintro ⟨i,hi,t,he⟩
    obtain ⟨j,hj⟩ := hc p hp
    obtain ⟨f,_,h⟩ := L.agree a ha (idx j) i
    have eq := (h ⟨p,hp⟩ ⟨(href j).1 hj,hi⟩).2
    have hw : (P j).weight (a,p) ≠ 0 := by
      unfold Patch.weight
      rw [max_eq_right (show 0 ≤ gap _ _ _ from le_of_lt hj)]
      exact pow_ne_zero _ (ne_of_gt hj)
    refine ⟨j,t * f ⟨p,hp⟩ / (P j).weight (a,p),?_⟩
    rw [generators,(href j).2 ⟨hj,ha,hp⟩,smul_smul,div_mul_cancel₀ _ hw,he,eq,smul_smul]
  rintro ⟨j,t,he⟩
  have hj : (a,p) ∈ (P j).active := by
    by_contra hn
    have hle : gap (P j).center (P j).radius (a,p) ≤ 0 := le_of_not_gt hn
    apply hx
    simp [he,generators,Patch.weight,max_eq_left hle]
  exact ⟨idx j,(href j).1 hj,t * (P j).weight (a,p),
    by rw [he,generators,(href j).2 ⟨hj,ha,hp⟩,smul_smul]⟩

theorem refined_orbit (C : Set Space) : ClosedOrbit L a C ↔ LineOrbit (generators P) a C := by
  constructor
  · rintro ⟨X,ho,ht,hv⟩
    refine ⟨X,ho,ht,fun p hp => ?_⟩
    obtain ⟨hn,h⟩ := hv p hp
    exact ⟨hn, (parallel L P idx href a ha hc (ho.2 hp) hn).mp h⟩
  rintro ⟨X,ho,ht,hv⟩
  refine ⟨X,ho,ht,fun p hp => ?_⟩
  obtain ⟨hn,h⟩ := hv p hp
  exact ⟨hn, (parallel L P idx href a ha hc (ho.2 hp) hn).mpr h⟩

theorem refined_cycle (C : Set Space) : Isolated L a C ↔ LineCycle (generators P) a C := by
  simp only [Isolated, LineCycle, refined_orbit L P idx href a ha hc]

end Speissegger.AnalyticLines
