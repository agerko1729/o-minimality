module

public import PeriodTube.Sheet

@[expose] public section

/-!
# The open tubular neighborhood and its zero section
-/

namespace SharpPeriods.Tube

open Set Function Topology Filter

set_option autoImplicit false

noncomputable section

/-!
## Gluing normal discs over the entire zero fiber
-/

section bGlobal

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (q : X → ℂ × Y)

def domain := ⋃ A : Sheet q, A.domain

def branch (p : domain q) := (mem_iUnion.mp p.prop).choose

theorem belongs (p : domain q) : p.val ∈ (branch q p).domain := (mem_iUnion.mp p.prop).choose_spec

def lift (p : domain q) := (branch q p).map p.val

theorem lift_eq (p : domain q) : q (lift q p) = (p.val.1,horizontal q p.val.2) :=
  (branch q p).inverse (belongs q p)

theorem lift_zero (x : fiber q) (hx : (0,x) ∈ domain q) : lift q ⟨(0,x),hx⟩ = x :=
  (branch q _).zero (belongs q ⟨(0,x),hx⟩).2

variable (h : IsLocalHomeomorph q)
include h

theorem zero (x : fiber q) : (0,x) ∈ domain q := mem_iUnion.mpr (Sheet.exists_sheet h x)

theorem open_domain : IsOpen (domain q) := isOpen_iUnion fun A => A.open_domain h.continuous

variable [T2Space X]

theorem matching (p : domain q) (B : Sheet q) (hp : p.val ∈ B.domain) : lift q p = B.map p.val :=
  ((branch q p).agree B h (belongs q p) hp rfl).mpr rfl

theorem injective : Injective (lift q) := by
  intro a b he
  have ht := congrArg q he
  rw [lift_eq q a,lift_eq q b] at ht
  obtain ⟨⟨z,x⟩,hx⟩ := a
  obtain ⟨⟨w,y⟩,hy⟩ := b
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj ht
  change z = w at h₁
  subst w
  have hh := (Sheet.agree _ _ h (belongs q ⟨(z,x),hx⟩) (belongs q ⟨(z,y),hy⟩) h₂).mp he
  subst y
  rfl

theorem continuous : Continuous (lift q) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let A := branch q p
  have he : ContinuousAt (A.map ∘ Subtype.val) p :=
    (A.continuousAt h.continuous (belongs q p)).comp continuous_subtype_val.continuousAt
  apply he.congr_of_eventuallyEq
  filter_upwards [((A.open_domain h.continuous).preimage continuous_subtype_val).mem_nhds (belongs q p)] with x hx
  exact matching q h x A hx

theorem embedding : IsOpenEmbedding (lift q) := by
  refine .of_continuous_injective_isOpenMap (continuous q h) (injective q h) (cancel (continuous q h) h ?_)
  rw [show q ∘ lift q = Prod.map id (horizontal q) ∘ Subtype.val from funext (lift_eq q)]
  exact (IsOpenMap.id.prodMap (horizontal_open q h.isOpenMap)).comp (open_domain q h).isOpenMap_subtype_val

end bGlobal

/-!
## A continuous positive normal radius on an arbitrary metric fiber
-/

section bRadius

variable {F : Type} [PseudoMetricSpace F] (S : Set (ℂ × F))

theorem radius (ho : IsOpen S) (hz : ∀ x : F, (0,x) ∈ S) :
    ∃ ρ : F → ℝ, Continuous ρ ∧ (∀ x, 0 < ρ x) ∧ ∀ x z, ‖z‖ < ρ x → (z,x) ∈ S := by
  by_cases hc : Sᶜ.Nonempty
  · let ρ := fun x : F => Metric.infDist ((0:ℂ),x) Sᶜ
    refine ⟨ρ,(Metric.continuous_infDist_pt _).comp (continuous_const.prodMk continuous_id),
      fun x => (ho.isClosed_compl.notMem_iff_infDist_pos hc).mp (not_not.mpr (hz x)),?_⟩
    intro x z h
    by_contra! he
    have hh : ρ x ≤ dist ((0:ℂ),x) (z,x) := Metric.infDist_le_dist_of_mem he
    simp only [Prod.dist_eq,dist_self,dist_zero_left,max_eq_left (norm_nonneg _)] at hh
    exact h.not_ge hh
  · exact ⟨fun _ => 1,continuous_const,fun _ => zero_lt_one,fun x z _ => by by_contra he; exact hc ⟨(z,x),he⟩⟩

end bRadius

/-!
## Dilation of a unit disc by a variable positive factor
-/

section bScale

variable {F : Type} [TopologicalSpace F] (ρ : F → ℝ) (hc : Continuous ρ) (hp : ∀ x, 0 < ρ x)

def scale : ℂ × F ≃ₜ ℂ × F where
  toFun p := (ρ p.2 • p.1,p.2)
  invFun p := ((ρ p.2)⁻¹ • p.1,p.2)
  left_inv p := Prod.ext (inv_smul_smul₀ (hp p.2).ne' p.1) rfl
  right_inv p := Prod.ext (smul_inv_smul₀ (hp p.2).ne' p.1) rfl
  continuous_toFun := ((hc.comp continuous_snd).smul continuous_fst).prodMk continuous_snd
  continuous_invFun := (((hc.inv₀ fun x => (hp x).ne').comp continuous_snd).smul continuous_fst).prodMk continuous_snd

def dilate (p : disc × F) : ℂ × F := (ρ p.2 • (p.1:ℂ),p.2)

include hp in
omit [TopologicalSpace F] in
theorem size (p : disc × F) : ‖(dilate ρ p).1‖ < ρ p.2 := by
  rw [dilate,norm_smul,Real.norm_of_nonneg (hp _).le]
  exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp p.1.prop) (hp _)).trans_eq (mul_one _)

include hc hp in
theorem dilation : IsOpenEmbedding (dilate ρ) :=
  (scale ρ hc hp).isOpenEmbedding.comp (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.prodMap .id)

end bScale

/-!
## The open tubular neighborhood and its zero section
-/

section bConstruct

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] (q : X → ℂ × Y)
  (h : IsLocalHomeomorph q) (ρ : fiber q → ℝ) (hc : Continuous ρ) (hp : ∀ x, 0 < ρ x)
  (hu : ∀ x z, ‖z‖ < ρ x → (z,x) ∈ domain q)

include h hc hp hu in
theorem with_radius : ∃ T : Chart q, T.radius = ρ := by
  let f : disc × fiber q → domain q := fun p => ⟨dilate ρ p,hu _ _ (size ρ hp p)⟩
  have hf : IsOpenEmbedding f :=
    (IsOpenEmbedding.of_comp_iff f (open_domain q h).isOpenEmbedding_subtypeVal).mp (dilation ρ hc hp)
  let g := lift q ∘ f
  have hg : IsOpenEmbedding g := (embedding q h).comp hf
  let e := hg.isEmbedding.toHomeomorph
  have hz (x : fiber q) : g (origin,x) = x := by
    have he : f (origin,x) = ⟨(0,x),zero q h x⟩ := Subtype.ext (by simp [f,dilate,origin])
    rw [show g (origin,x) = lift q (f (origin,x)) from rfl,he,lift_zero]
  have ha : fiber q ⊆ range g := fun x hx => ⟨(origin,⟨x,hx⟩),hz _⟩
  refine ⟨⟨range g,hg.isOpen_range,ha,ρ,hp,hc,e.symm,?_,?_⟩,rfl⟩
  · intro x
    obtain ⟨p,rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]
    exact lift_eq q (f p)
  · intro x
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext (hz x).symm

theorem construct {X Y : Type} [MetricSpace X] [TopologicalSpace Y] (q : X → ℂ × Y)
    (h : IsLocalHomeomorph q) : Nonempty (Chart q) := by
  obtain ⟨r,hc,hp,hu⟩ := radius (domain q) (open_domain q h) (zero q h)
  obtain ⟨T,_⟩ := with_radius q h r hc hp hu
  exact ⟨T⟩

end bConstruct

end
end SharpPeriods.Tube
