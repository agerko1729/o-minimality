module

public import Speissegger.Cycles.Net

@[expose] public section

/-! # Circuits under a coordinate change preserving physical time -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns
namespace Speissegger.Cycles
open Recovery Frechet

set_option autoImplicit false

local notation "O" => Metric.ball (0:Plane) 1

variable {X Y : Plane → Plane} {C D : Set Plane} {R : ℝ}

theorem inverse_in {x : Plane} (hR : 1 < R) (hx : x ∈ O) : inverse R x ∈ O :=
  (direct_unit hR _).mp (by rwa [direct_inverse hR hx])

theorem image_inverse (hR : 1 < R) (hC : C ⊆ O) : direct R '' (inverse R '' C) = C := by
  ext z
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    rwa [direct_inverse hR (hC hu)]
  exact fun h => ⟨inverse R z,mem_image_of_mem _ h,direct_inverse hR (hC h)⟩

theorem pull_orbit (hR : 1 < R) (he : ∀ z, Y z = divided R z (X (direct R z)))
    (hC : IsPeriodicOrbit X C) (hs : C ⊆ O) : IsPeriodicOrbit Y (inverse R '' C) := by
  obtain ⟨γ,hγ,⟨T,hT,hper⟩,⟨s,t,hn⟩,rfl⟩ := hC
  have hi (t) := hs (mem_range_self t)
  have hh (t) := direct_inverse hR (hi t)
  refine ⟨inverse R ∘ γ,?_,⟨T,hT,fun t => congrArg (inverse R) (hper t)⟩,⟨s,t,?_⟩,range_comp _ _⟩
  · intro u
    rw [he,Function.comp_apply,hh]
    exact inverse_deriv hR (hγ u) (hi u)
  intro h
  exact hn ((hh s).symm.trans ((congrArg (direct R) h).trans (hh t)))

theorem Circuit.push {T : ℝ} {η : ℝ → Plane} {x : Plane} (h : Circuit Y O x η T)
    (hR : 1 < R) (he : ∀ z, Y z = divided R z (X (direct R z))) :
    Circuit X O (direct R x) (direct R ∘ η) T := by
  refine ⟨⟨h.seg.lt,?_,?_,?_⟩,(direct_unit hR _).mpr h.mem,congrArg _ h.start,congrArg _ h.stop⟩
  · intro t ht
    have hh := h.seg.deriv _ ht
    rw [he] at hh
    exact direct_deriv hR hh
  · intro t ht
    have hh := h.seg.regular _ ht
    rwa [he,ne_eq,divided_zero hR] at hh
  intro t ht
  obtain ⟨hm,hn⟩ := h.seg.inside t ht
  exact ⟨(direct_unit hR _).mpr hm,fun h => hn (direct_injective hR h)⟩

theorem represents_model (hR : 1 < R) (he : ∀ z, Y z = divided R z (X (direct R z)))
    (hy : ContDiff ℝ 1 Y) : Represents X O := by
  intro C hC hs x hx
  have hp := pull_orbit hR he hC hs
  have hsub : inverse R '' C ⊆ O := by rintro _ ⟨u,hu,rfl⟩; exact inverse_in hR (hs hu)
  obtain ⟨T,η,h,hη⟩ := represents_global hy _ hp hsub _ (mem_image_of_mem (inverse R) hx)
  refine ⟨T,direct R ∘ η,?_,?_⟩
  · have hk := h.push hR he
    rwa [direct_inverse hR (hs hx)] at hk
  rw [image_comp,hη,image_inverse hR hs]

theorem Section.push (h : Section Y D) (hR : 1 < R)
    (he : ∀ z, Y z = divided R z (X (direct R z))) : Section X (direct R '' D) := by
  obtain ⟨I,f,hi,hI,hf,hm,rfl,hv⟩ := h
  refine ⟨I,direct R ∘ f,hi,hI,fun t ht => (direct_analytic hR _).comp (hf t ht),
    fun _ hs _ ht hst => squash_mono hR (hm hs ht hst),(image_comp _ _ _).symm,?_⟩
  intro t ht
  let z := f t
  let u := deriv f t
  let v := (u.1*speed R z.1,u.2*speed R z.2)
  have heq : divided R z v = u := by
    simp only [divided,v,mul_div_cancel_right₀ _ (speed_pos hR _).ne']
  have hd : HasDerivAt f (divided R z v) t := by rw [heq]; exact (hf t ht).differentiableAt.hasDerivAt
  have hd' : deriv (direct R ∘ f) t = v := (direct_deriv hR hd).deriv
  rw [hd']
  have hpose := (hv t ht).1
  have hdet := (hv t ht).2
  have he' : det (X (direct R z)) v = det (Y z) u * speed R z.1 * speed R z.2 := by
    rw [he]
    dsimp only [det,divided,v]
    field_simp [(speed_pos hR z.1).ne',(speed_pos hR z.2).ne']
  refine ⟨mul_pos hpose (speed_pos hR _),?_⟩
  change det (X (direct R z)) v ≠ 0
  rw [he']
  exact mul_ne_zero (mul_ne_zero hdet (speed_pos hR _).ne') (speed_pos hR _).ne'

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Set A} {V : A × Plane → Plane}

theorem model_sections (M : Model B V) (hb : Definable sourceAtoms B) :
    Nonempty (Sections V B O) := by
  obtain ⟨K⟩ := global_sections hb (Itinerary.plane_ball (0:Plane) 1) Metric.isOpen_ball M.analytic M.known
  let f := fun w : A × Plane => (w.1,direct M.R w.2)
  let W := fun i => f '' K.W i
  have hf : DefMap sourceAtoms univ f := DefMap.var.fst.pair (DefMap.var.snd.map (direct_definable M.gt))
  have he (i) (a) : sliceAt (W i) a = direct M.R '' sliceAt (K.W i) a := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨⟨u,z⟩,hu,he⟩
      have h₀ : u = a := congrArg Prod.fst he
      subst u
      exact ⟨z,hu,congrArg Prod.snd he⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨(a,z),hz,rfl⟩
  have hsub {C : Set Plane} (h : C ⊆ O) : inverse M.R '' C ⊆ O := by
    rintro _ ⟨z,hz,rfl⟩
    exact inverse_in M.gt (h hz)
  refine ⟨⟨K.count,W,fun i => (hf.restrict (K.named i) (subset_univ _)).image,?_,?_,?_,?_⟩⟩
  · rintro i _ ⟨w,hw,rfl⟩
    exact ⟨(K.inside i hw).1,(direct_unit M.gt _).mpr (K.inside i hw).2⟩
  · intro i a ha
    rw [he]
    exact (K.transverse i a ha).push M.gt (M.eqn a ha)
  · intro a ha C hC hs
    obtain ⟨i,z,hz,hi⟩ := K.hits a ha _
      (pull_orbit (X := Frechet.field V a) M.gt (M.eqn a ha) hC hs) (hsub hs)
    refine ⟨i,direct M.R z,?_,?_⟩
    · rw [← image_inverse M.gt hs]
      exact mem_image_of_mem _ hz
    rw [he]
    exact mem_image_of_mem _ hi
  intro a ha C hC hs i
  have h := K.once a ha _
    (pull_orbit (X := Frechet.field V a) M.gt (M.eqn a ha) hC hs) (hsub hs) i
  rw [he,← image_inverse M.gt hs,← image_inter (direct_injective M.gt)]
  exact h.image _

theorem analytic_sections (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1)) :
    Nonempty (Sections V B O) ∧ ∀ a ∈ B, Represents (Frechet.field V a) O := by
  obtain ⟨M⟩ := model_exists hB hb ha
  exact ⟨model_sections M hb,fun a ha => represents_model M.gt (M.eqn a ha)
    (contDiff_iff_contDiffAt.mpr fun z => (M.analytic a z (mem_univ _)).contDiffAt)⟩

end Speissegger.Cycles
