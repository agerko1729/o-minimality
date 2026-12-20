module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-!
# Unique continuation of inverse branches along the normal disc
-/

namespace SharpPeriods.Tube

open Set Function Topology Filter

set_option autoImplicit false

noncomputable section

/-!
## An open tube along the zero fiber of a local homeomorphism
-/

section bInput

variable {X Y : Type} [TopologicalSpace X] (q : X → ℂ × Y)

abbrev fiber := {x | (q x).1 = 0}

abbrev disc := Metric.ball (0:ℂ) 1

def origin : disc := ⟨0,Metric.mem_ball_self zero_lt_one⟩

/-- A tube whose normal coordinate is scaled by a continuous
positive function on its zero fiber. -/
structure Chart where
  U : Set X
  isOpen : IsOpen U
  contains : fiber q ⊆ U
  radius : ↥(fiber q) → ℝ
  positive : ∀ x, 0 < radius x
  continuous : Continuous radius
  parameter : ↥U ≃ₜ ↥disc × ↥(fiber q)
  eq : ∀ x : U, q x = (radius (parameter x).2 • ((parameter x).1 : ℂ), (q (parameter x).2).2)
  center : ∀ y : fiber q, parameter ⟨y,contains y.prop⟩ = (origin,y)

namespace Chart
variable {q} (T : Chart q)

def retract (x : T.U) : fiber q := (T.parameter x).2

theorem continuous_retract : Continuous T.retract := continuous_snd.comp T.parameter.continuous

theorem preserves (x : T.U) : (q (T.retract x)).2 = (q x).2 := by
  rw [T.eq x]; rfl

theorem fixed (y : fiber q) : T.retract ⟨y,T.contains y.prop⟩ = y := congrArg Prod.snd (T.center y)

def sector (s : Set ℂ) := {x | x ∈ T.U ∧ (q x).1 ∈ s}

theorem sector_open [TopologicalSpace Y] (hq : Continuous q) {s : Set ℂ} (hs : IsOpen s) : IsOpen (T.sector s) :=
  T.isOpen.inter (hs.preimage hq.fst)

end Chart

end bInput

/-!
## Opening the transverse and projected maps
-/

section bOpen

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem cancel {f : X → Y} {g : Y → Z} (hf : Continuous f) (hg : IsLocalHomeomorph g)
    (ho : IsOpenMap (g ∘ f)) : IsOpenMap f := by
  intro s hs
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x,hx,rfl⟩
  obtain ⟨U,hU,hu,he⟩ := hg.isLocallyInjective (f x)
  let A := s ∩ f ⁻¹' U
  have ha := ho A (hs.inter (hU.preimage hf))
  have h := (hU.inter (ha.preimage hg.continuous)).mem_nhds
    (show f x ∈ U ∩ g ⁻¹' ((g ∘ f) '' A) from ⟨hu,x,⟨hx,hu⟩,rfl⟩)
  refine mem_of_superset h ?_
  rintro z ⟨hz,w,⟨hw,hw'⟩,he'⟩
  exact ⟨w,hw,he hw' hz he'⟩

variable (q : X → ℂ × Y)

def horizontal (x : fiber q) := (q x).2

theorem horizontal_open (h : IsOpenMap q) : IsOpenMap (horizontal q) := by
  intro s hs
  obtain ⟨U,hU,rfl⟩ := isOpen_induced_iff.mp hs
  have he : horizontal q '' (Subtype.val ⁻¹' U) = (fun y => (0,y)) ⁻¹' (q '' U) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,hx,Prod.ext x.prop rfl⟩
    · rintro ⟨x,hx,he⟩
      exact ⟨⟨x,congrArg Prod.fst he⟩,hx,congrArg Prod.snd he⟩
  rw [he]
  exact (h _ hU).preimage (continuous_const.prodMk continuous_id)

theorem horizontal_continuous (h : Continuous q) : Continuous (horizontal q) := h.snd.comp continuous_subtype_val

end bOpen

/-!
## Local inverse branches above products of a disc and an open set
-/

section bSheet

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (q : X → ℂ × Y)

structure Sheet where
  chart : OpenPartialHomeomorph X (ℂ × Y)
  eq : q = chart
  r : ℝ
  pos : 0 < r
  W : Set Y
  hopen : IsOpen W
  target : Metric.ball 0 r ×ˢ W ⊆ chart.target

namespace Sheet
variable {q} (A : Sheet q)

def base := {x : fiber q | x.val ∈ A.chart.source ∧ horizontal q x ∈ A.W}

def domain := Metric.ball (0:ℂ) A.r ×ˢ A.base

def map (p : ℂ × fiber q) := A.chart.symm (p.1,horizontal q p.2)

theorem open_domain (h : Continuous q) : IsOpen A.domain :=
  Metric.isOpen_ball.prod ((A.chart.open_source.preimage continuous_subtype_val).inter
    (A.hopen.preimage (horizontal_continuous q h)))

theorem inverse {p : ℂ × fiber q} (h : p ∈ A.domain) : q (A.map p) = (p.1,horizontal q p.2) := by
  rw [congrFun A.eq (A.map p)]
  exact A.chart.right_inv (A.target ⟨h.1,h.2.2⟩)

theorem continuousAt (h : Continuous q) {p : ℂ × fiber q} (hp : p ∈ A.domain) : ContinuousAt A.map p :=
  (A.chart.continuousAt_symm (x := (p.1,horizontal q p.2)) (A.target ⟨hp.1,hp.2.2⟩)).comp_of_eq
    (continuous_fst.prodMk ((horizontal_continuous q h).comp continuous_snd)).continuousAt rfl

theorem zero {x : fiber q} (hx : x ∈ A.base) : A.map (0,x) = x := by
  change A.chart.symm (0,horizontal q x) = x
  rw [show (0,horizontal q x) = q x from Prod.ext x.prop.symm rfl,congrFun A.eq]
  exact A.chart.left_inv hx.1

theorem exists_sheet (h : IsLocalHomeomorph q) (x : fiber q) : ∃ B : Sheet q, (0,x) ∈ B.domain := by
  obtain ⟨e,he,hq⟩ := h x
  have ht : (0,horizontal q x) ∈ e.target := by
    rw [show (0,horizontal q x) = q x from Prod.ext x.prop.symm rfl,congrFun hq]
    exact e.map_source he
  obtain ⟨U,W,hu,hw,h₁,h₂,hs⟩ := isOpen_prod_iff.mp e.open_target _ _ ht
  obtain ⟨r,hr,hg⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds h₁)
  exact ⟨⟨e,hq,r,hr,W,hw,fun _ hp => hs ⟨hg hp.1,hp.2⟩⟩,Metric.mem_ball_self hr,he,h₂⟩

end Sheet

end bSheet

/-!
## Unique continuation of inverse branches along the normal disc
-/

section bUnique

namespace Sheet
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
  {q : X → ℂ × Y} (A B : Sheet q) (h : IsLocalHomeomorph q)
include h

theorem agree {x y : fiber q} {z : ℂ} (hx : (z,x) ∈ A.domain) (hy : (z,y) ∈ B.domain)
    (he : horizontal q x = horizontal q y) : A.map (z,x) = B.map (z,y) ↔ x=y := by
  let T := Metric.ball (0:ℂ) (min A.r B.r)
  have h₀ : (0:ℂ) ∈ T := Metric.mem_ball_self (lt_min A.pos B.pos)
  have hz : z ∈ T := Metric.mem_ball.mpr (lt_min hx.1 hy.1)
  have hA (w : ℂ) (hw : w ∈ T) : (w,x) ∈ A.domain := ⟨Metric.ball_subset_ball (min_le_left _ _) hw,hx.2⟩
  have hB (w : ℂ) (hw : w ∈ T) : (w,y) ∈ B.domain := ⟨Metric.ball_subset_ball (min_le_right _ _) hw,hy.2⟩
  let f := fun w => A.map (w,x)
  let g := fun w => B.map (w,y)
  have hf : ContinuousOn f T := fun w hw =>
    ((A.continuousAt h.continuous (hA _ hw)).comp_of_eq (continuous_id.prodMk continuous_const).continuousAt
      rfl).continuousWithinAt
  have hg : ContinuousOn g T := fun w hw =>
    ((B.continuousAt h.continuous (hB _ hw)).comp_of_eq (continuous_id.prodMk continuous_const).continuousAt
      rfl).continuousWithinAt
  have hq : T.EqOn (q ∘ f) (q ∘ g) := by
    intro w hw
    change q (A.map (w,x)) = q (B.map (w,y))
    rw [A.inverse (hA _ hw),B.inverse (hB _ hw),he]
  have hh {a b : ℂ} (ha : a ∈ T) (hb : b ∈ T) (h' : f a = g a) : f b = g b :=
    (T2Space.isSeparatedMap q).eqOn_of_comp_eqOn h.isLocallyInjective Metric.isPreconnected_ball hf hg hq ha h' hb
  have hc : f 0 = g 0 ↔ x = y := by
    change A.map (0,x) = B.map (0,y) ↔ _
    rw [A.zero hx.2,B.zero hy.2]
    exact Subtype.val_injective.eq_iff
  exact ⟨fun he => hc.mp (hh hz h₀ he),fun he => hh h₀ hz (hc.mpr he)⟩

end Sheet

end bUnique

end
end SharpPeriods.Tube
