module

public import PeriodApparentComplement.Avoid
public import PeriodApparentFrames.Theorem

@[expose] public section

/-!
# Complex points of a dense principal open have locally connected lifts
-/

namespace SharpPeriods.ApparentComplement

open Set Function Filter

set_option autoImplicit false

noncomputable section

/-!
## A local path criterion for continuation from a dense map
-/

section cxCondition

open scoped Classical Topology
variable {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']

structure ConnectedLift (i : X → Y) : Prop where
  continuous : Continuous i
  dense : DenseRange i
  join : ∀ y U, U ∈ 𝓝 y → ∃ V ∈ 𝓝 y, ∀ a b, i a ∈ V → i b ∈ V → JoinedIn (i ⁻¹' U) a b

theorem ConnectedLift.at {i : X → Y} (h : ConnectedLift i) {y U} (hu : U ∈ 𝓝 y) : ∃ x, i x ∈ U := by
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := h.dense.inter_nhds_nonempty hu
  exact ⟨x,hx⟩

theorem ConnectedLift.map {i : X → Y} (h : ConnectedLift i) (f : X ≃ₜ X') (g : Y ≃ₜ Y') (k : X' → Y')
    (he : ∀ x, k (f x) = g (i x)) : ConnectedLift k where
  continuous := by
    have hk : k = g ∘ i ∘ f.symm := funext fun z => by rw [← f.apply_symm_apply z,he]; simp
    rw [hk]; exact g.continuous.comp (h.continuous.comp f.symm.continuous)
  dense z := by
    obtain ⟨y,rfl⟩ := g.surjective z
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨x,hx⟩ := h.at (g.continuous.continuousAt hU)
    exact ⟨k (f x),by rwa [he],mem_range_self _⟩
  join z U hU := by
    obtain ⟨y,rfl⟩ := g.surjective z
    obtain ⟨V,hV,hv⟩ := h.join y _ (g.continuous.continuousAt hU)
    refine ⟨g.symm ⁻¹' V,g.symm.continuous.continuousAt (by rwa [g.symm_apply_apply]),?_⟩
    rintro a b ha hb
    obtain ⟨x,rfl⟩ := f.surjective a
    obtain ⟨w,rfl⟩ := f.surjective b
    simp only [mem_preimage,he,g.symm_apply_apply] at ha hb
    exact ((hv _ _ ha hb).map f.continuous.continuousOn).mono (by
      rintro _ ⟨u,hu,rfl⟩; rw [mem_preimage,he]; exact hu)

end cxCondition

/-!
## Continuous lifting of paths to a principal affine open
-/

section cxLift

open scoped Classical Topology AffineRings
open ApparentArcs RationalEtale
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] (q : A) [IsLocalization.Away q B]

theorem down_continuous : Continuous (down (A := A) (B := B)) := by
  rw [AffineRings.character_embedding.isInducing.continuous_iff]
  exact continuous_pi fun a => AffineRings.continuous_eval (algebraMap A B a)

theorem down_nonzero (y : Pt B) : down y q ≠ 0 :=
  ((IsLocalization.Away.algebraMap_isUnit q).map y).ne_zero

include q in
theorem up {X : Type} [TopologicalSpace X] {x : X → Pt A} (hx : Continuous x) (y : X → Pt B)
    (he : ∀ t, down (y t) = x t) : Continuous y := by
  have hm (a : A) (t : X) : y t (algebraMap A B a) = x t a := congrArg (fun u : Pt A => u a) (he t)
  have hn (t : X) : x t q ≠ 0 := by rw [← he]; exact down_nonzero q _
  have hp (a : A) : Continuous (fun t => x t a) := (AffineRings.continuous_eval a).comp hx
  rw [AffineRings.character_embedding.isInducing.continuous_iff]
  apply continuous_pi
  intro b
  obtain ⟨m,a,ha⟩ := IsLocalization.Away.surj q b
  have hh : (fun t => y t b) = (fun t => x t a / x t q^m) := by
    funext t
    rw [eq_div_iff (pow_ne_zero _ (hn t)),← hm,← hm,← map_pow,← map_mul,ha]
  change Continuous (fun t => y t b)
  rw [hh]
  exact (hp a).div ((hp q).pow m) fun t => pow_ne_zero _ (hn t)

theorem join_up {U : Set (Pt A)} {x y : Pt B}
    (h : JoinedIn {z | z ∈ U ∧ z q ≠ 0} (down x) (down y)) : JoinedIn (down ⁻¹' U) x y := by
  obtain ⟨γ,hγ⟩ := h
  let f := fun i => ApparentArcs.lift (B := B) q (γ i) (hγ i).2
  have he i : down (f i) = γ i := down_lift ..
  refine ⟨⟨⟨f,up q γ.continuous f he⟩,down_injective q ((he 0).trans γ.source),
    down_injective q ((he 1).trans γ.target)⟩,fun i => ?_⟩
  change down (f i) ∈ U
  rw [he]
  exact (hγ i).1

end cxLift

/-!
## Local joining and density on a smooth coframed affine base
-/

section cxDown

open scoped Classical Topology AffineRings
open ApparentArcs RationalEtale
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] (q : A) [IsLocalization.Away q B]

variable [Algebra.Smooth ℂ A] {n : ℕ} {t : Fin n → A} {d : Fin n → Derivation ℂ A A}
  (hc : Variation.Coordinates t d)

theorem local_cont {x : Pt A} (u : RationalSections.Local t x) :
    ∀ᶠ z in 𝓝 (coords t x), ContinuousAt u.g z := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := A)
  filter_upwards [eventually_all.mpr (fun a : s => (u.analytic a).eventually_analyticAt)] with y hy
  rw [ContinuousAt,AffineRings.character_embedding.isInducing.tendsto_nhds_iff]
  apply tendsto_pi_nhds.mpr
  intro a
  change ContinuousAt (fun z => u.g z a) y
  have ha : a ∈ Algebra.adjoin ℂ (s : Set A) := by rw [hs]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact (hy ⟨a,ha⟩).continuousAt
  | algebraMap r => simp only [AlgHom.commutes]; exact continuousAt_const
  | add a b _ _ ia ib => simp only [map_add]; exact ia.add ib
  | mul a b _ _ ia ib => simp only [map_mul]; exact ia.mul ib

include hc in
theorem nearby (x : Pt A) (U : Set (Pt A)) (hU : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, ∀ a b, a ∈ V → b ∈ V → a q ≠ 0 → b q ≠ 0 → JoinedIn {z | z ∈ U ∧ z q ≠ 0} a b := by
  let u := (local_inverse hc x).some
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_ball.eventually_iff.mp
    ((u.tendsto.eventually hU).and ((local_cont u).and (u.analytic q).eventually_analyticAt))
  let W := Metric.ball (coords t x) r
  have hv : ∀ᶠ a in 𝓝 x, coords t a ∈ W ∧ u.g (coords t a) = a := by
    have he : Continuous (coords t) := continuous_pi fun i => AffineRings.continuous_eval (t i)
    exact (he.continuousAt.eventually (Metric.ball_mem_nhds _ hr)).and u.left
  refine ⟨_,hv,fun a b ha hb ha' hb' => ?_⟩
  have hh := joined (convex_ball _ _) Metric.isOpen_ball (f := fun z => u.g z q)
    (fun _ hz => (h hz).2.2) ha.1 hb.1 (by rwa [ha.2]) (by rwa [hb.2])
  have hg : ContinuousOn u.g {z | z ∈ W ∧ u.g z q ≠ 0} :=
    fun _ hz => (h hz.1).2.1.continuousWithinAt
  rw [← ha.2,← hb.2]
  exact (hh.map hg).mono (by rintro _ ⟨z,⟨hz,hq⟩,rfl⟩; exact ⟨(h hz).1,hq⟩)

include hc in
theorem dense (hq : IsRegular q) : Dense {y : Pt A | y q ≠ 0} := by
  obtain ⟨p,hp,b,hb⟩ := ApparentDivisor.multiple hc hq
  intro x
  rw [mem_closure_iff_nhds]
  intro U hU
  let u := (local_inverse hc x).some
  obtain ⟨z,hz,he,hm⟩ := (RationalFunctions.dense hp).inter_nhds_nonempty
    (u.right.and (u.tendsto.eventually hU))
  refine ⟨u.g z,hm,fun h => hz ?_⟩
  rw [← he,← RationalEtale.value,hb,map_mul,h,zero_mul]

include hc in
theorem connected (hq : IsRegular q) : ConnectedLift (down (A := A) (B := B)) where
  continuous := down_continuous
  dense := (dense q hc hq).mono fun x hx => ⟨_,down_lift (B := B) q x hx⟩
  join x U hU := by
    obtain ⟨V,hV,h⟩ := nearby q hc x U hU
    exact ⟨V,hV,fun a b ha hb => join_up q (h _ _ ha hb (down_nonzero q a) (down_nonzero q b))⟩

end cxDown

/-!
## Complex points of a dense principal open have locally connected lifts
-/

section cxMain

open scoped Classical Topology AffineRings
open ApparentArcs RationalEtale
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] (q : A) [IsLocalization.Away q B]

open scoped Schemes
variable [Algebra.Smooth ℂ A] {n : ℕ} {t : Fin n → A} {d : Fin n → Derivation ℂ A A}

theorem principal (hc : Variation.Coordinates t d) (hq : IsRegular q) :
    ConnectedLift (Schemes.along (ApparentFrames.inclusion A B)) :=
  (connected (B := B) q hc hq).map (Schemes.affineHomeo B) (Schemes.affineHomeo A) _
    (ApparentFrames.along A B)

def Claims : Prop :=
  ∀ (A B : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A] [CommRing B] [Algebra ℂ B]
    [Algebra A B] [IsScalarTower ℂ A B] (q : A) [IsLocalization.Away q B] (n : ℕ)
    (t : Fin n → A) (d : Fin n → Derivation ℂ A A), Variation.Coordinates t d → IsRegular q →
    ConnectedLift (Schemes.along (ApparentFrames.inclusion A B))

theorem verified : Claims := by
  intro A B _ _ _ _ _ _ _ q _ n t d hc hq
  exact principal q hc hq

end cxMain

end
end SharpPeriods.ApparentComplement
