module

public import Speissegger.Recovery.Vertical
public import DulacOmin.ReturnLevels

@[expose] public section

/-!
# Open transverse sections through vertical velocities

The projection argument adapts DulacOmin.Returns.transverse_level
(copyright 2026 Alex Gerko, 0BSD). The open set here tests the
directional derivative along the field. It permits whole open
analytic graphs even at a multiple root in the vertical fibre.
-/

noncomputable section
open Set Function Dulac Hilbert16 Hilbert16.GlobalGraph
namespace Speissegger.Cycles

set_option autoImplicit false

/-- The empty section is allowed, for parameter uniformity. -/
def Section (X : Plane → Plane) (S : Set Plane) :=
  ∃ (I : Set ℝ) (f : ℝ → Plane), IsOpen I ∧ I.OrdConnected ∧ AnalyticOnNhd ℝ f I ∧
    StrictMonoOn (fun t => (f t).1) I ∧ S = f '' I ∧
    ∀ t ∈ I, 0 < (deriv f t).1 ∧ det (X (f t)) (deriv f t) ≠ 0

variable {X : Plane → Plane} {S O C : Set Plane} {F : Plane → ℝ}

theorem Section.empty : Section X ∅ := by
  refine ⟨∅,fun _ => 0,isOpen_empty,ordConnected_empty,?_,?_,(image_empty _).symm,?_⟩
  · exact fun _ hx => hx.elim
  · exact fun _ hx => hx.elim
  exact fun _ hx => hx.elim

theorem Section.connected (h : Section X S) : IsPreconnected S := by
  obtain ⟨I,f,_,hI,hf,_,rfl,_⟩ := h
  exact hI.isPreconnected.image _ hf.continuousOn

theorem Section.project (h : Section X S) : InjOn Prod.fst S := by
  obtain ⟨I,f,_,_,_,hm,rfl,_⟩ := h
  rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ he
  exact congrArg f (hm.injOn hs ht he)

theorem Section.piece (h : Section X S) : Geometry.TransversePiece X S := by
  obtain ⟨I,f,_,hc,ha,_,he,hv⟩ := h
  exact ⟨I,f,deriv f,he,hc,fun t ht => (ha t ht).differentiableAt.hasDerivAt,
    fun t ht => (ha t ht).deriv.continuousAt.continuousWithinAt,fun t ht => (hv t ht).2⟩

theorem Section.single (h : Section X S) (hX : ContDiff ℝ 1 X) (hc : IsPeriodicOrbit X C) :
    (C ∩ S).Subsingleton := by
  obtain ⟨I,f,v,rfl,hi,hd,hv,ht⟩ := h.piece
  exact hc.one_crossing_image hX hi hd hv ht

def regular (X : Plane → Plane) (F : Plane → ℝ) (O : Set Plane) : Set Plane :=
  {z ∈ O | fderiv ℝ F z (0,1) ≠ 0 ∧ fderiv ℝ F z (X z) ≠ 0}

def surface (X : Plane → Plane) (F : Plane → ℝ) (O : Set Plane) := source (regular X F O) F

private theorem linear_value (L : Plane →L[ℝ] ℝ) (x y : ℝ) :
    L (x,y) = L (x,0) + y * L (0,1) := by
  have h : (x,y) = (x,0) + y • ((0,1) : Plane) := by simp
  rw [h,map_add,map_smul,smul_eq_mul]

theorem component_section (ho : IsOpen O) (hc : Continuous X) (ha : ∀ z, AnalyticAt ℝ F z)
    {x : Plane} (hx : x ∈ surface X F O) : Section X (connectedComponentIn (surface X F O) x) := by
  let U := regular X F O
  have hf' : Continuous (fderiv ℝ F) :=
    continuous_iff_continuousAt.mpr fun p => (ha p).fderiv.continuousAt
  have hopen : IsOpen U := ho.inter
    ((isOpen_ne_fun (hf'.clm_apply continuous_const) continuous_const).inter
      (isOpen_ne_fun (hf'.clm_apply hc) continuous_const))
  let l := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hr (p : Plane) (h : p ∈ source U F) : Surjective ((fderiv ℝ F p).prod l) := by
    rintro ⟨a,b⟩
    let L := fderiv ℝ F p
    refine ⟨(b,(a-L (b,0))/L (0,1)),Prod.ext ?_ rfl⟩
    change L (b,_) = a
    rw [linear_value,div_mul_cancel₀ _ h.1.2.1]
    ring
  have hf (p) (h : p ∈ source U F) : Surjective (fderiv ℝ F p) := by
    intro a
    obtain ⟨w,hw⟩ := hr p h (a,0)
    exact ⟨w,congrArg Prod.fst hw⟩
  let b : source U F := ⟨x,hx⟩
  have hbu : component b ⊆ source U F := by rintro _ ⟨z,_,rfl⟩; exact z.property
  have hp : Projects F (component b) l id := by
    refine ⟨component_locus hopen (fun z _ => ha z) hf b,fun _ _ => l.analyticAt _,
      fun _ _ => analyticAt_id,fun z hz => ?_,?_⟩
    · rw [l.fderiv]
      exact hr z (hbu hz)
    intro z hz w h₁ h₂
    rw [l.fderiv] at h₂
    have hj : w.1 = 0 := h₂
    have he : w = w.2 • ((0,1):Plane) := by ext <;> simp [hj]
    rw [he,map_smul,smul_eq_mul,mul_eq_zero] at h₁
    have h₃ : w.2 = 0 := h₁.resolve_right (hbu hz).1.2.1
    rw [he,h₃,zero_smul,map_zero]
  obtain ⟨G,hi,he⟩ := hp.graph
  have heq (t) (ht : t ∈ G.I) : (G.f t).1 = t := by
    obtain ⟨z,hz,rfl⟩ := hi ▸ ht
    rw [← he _ hz]
    rfl
  rw [connectedComponentIn_eq_image hx]
  change Section X (component b)
  refine ⟨G.I,G.f,G.op,G.intv,G.analytic,?_,?_,?_⟩
  · intro s hs t ht hst
    exact (heq _ hs).trans_lt (hst.trans_eq (heq _ ht).symm)
  · ext z
    rw [hi]
    constructor
    · exact fun hz => ⟨l z,mem_image_of_mem _ hz,(he _ hz).symm⟩
    rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    rwa [← he _ hp]
  intro t ht
  obtain ⟨z,hz,rfl⟩ := hi ▸ ht
  obtain ⟨v,hv,h₁,h₂⟩ := hp.tangent he hz
  rw [l.fderiv] at h₁
  rw [fderiv_id,ContinuousLinearMap.id_apply] at h₂
  rw [← he _ hz,id_eq,← h₂]
  have hf : v.1 = 1 := h₁
  refine ⟨hf.symm ▸ zero_lt_one,fun h => (hbu hz).1.2.2 ?_⟩
  have hdep : X z = (X z).1 • v := by
    apply Prod.ext
    · simp [hf]
    change (X z).2 = (X z).1 * v.2
    unfold det at h
    rw [hf] at h
    linarith
  rw [hdep,map_smul,hv,smul_zero]

end Speissegger.Cycles
