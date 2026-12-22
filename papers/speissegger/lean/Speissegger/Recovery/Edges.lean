module

public import Speissegger.Recovery.Partition

@[expose] public section

/-! # Edges of a partition with compactly presented velocity directions -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior Hilbert16.Interior.Bridge
open Hilbert16.Projection DulacOmin

namespace Speissegger.Recovery

set_option autoImplicit false

/-- The auxiliary velocities can differ by nonzero scalar factors. -/
def PresentedDirections (S : Scalar.System) : Prop :=
  ∃ G : S.Index → Set (Plane × Plane), Presented G ∧
    (∀ a, Scene.square a ⊆ Prod.fst '' G a) ∧
    ∀ a z, z ∈ G a → Geometry.agrees z.2 (S.V a z.1)

theorem of_velocity_graph (S : Scalar.System)
    (h : Presented (fun a => {z : Plane × Plane | z.1 ∈ Scene.square a ∧ z.2 = S.V a z.1})) :
    PresentedDirections S :=
  ⟨_,h,fun a z hz => ⟨(z,S.V a z),⟨hz,rfl⟩,rfl⟩,
    fun _ _ hz => ⟨1,one_ne_zero,(one_smul _ _).trans hz.2.symm |>.symm⟩⟩

variable {A P : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {S : Scalar.System} {L : Set Atom} {V : A × Plane → Plane}

theorem edge_family (H : Partition S P) (hdir : PresentedDirections S)
    (pid : S.Index → A) (heq : ∀ a, (fun y => V (pid a,y)) = S.V a)
    (hv : DefMap L univ V) (ha : ∀ a, AnalyticOnNhd ℝ (fun z => V (a,z)) univ) :
    ∃ (m : ℕ) (D : Monotone.Tests L V), ∀ a i,
      ∃ (b : D.label.X) (e : Fin m → Set Plane),
        (∀ j, Cuts.Edge (fun y => V (pid a,y)) (D.points (pid a) b) (e j)) ∧
        ∀ y ∈ Geometry.rim (H.set (i,a)), ∃ j, y ∈ e j := by
  obtain ⟨G,hG,hcov,hagree⟩ := hdir
  let J := Fin H.count × S.Index
  let K (j : J) := {z : Plane × Plane × Plane | z ∈ H.set j ×ˢ G j.2 ∧ z.1-z.2.1 = 0}
  have hK : Presented K :=
    (H.presented.prod (hG.reparam Prod.snd)).equation _
      (fun _ => analyticAt_fst.sub (analyticAt_fst.comp analyticAt_snd))
  let R := fun j => Prod.snd '' K j
  have hR : Presented R := hK.map _ (fun _ => analyticAt_snd)
  have hp (j : J) : Prod.fst '' R j = H.set j := by
    ext z
    constructor
    · rintro ⟨_,⟨w,⟨⟨hw,_⟩,he⟩,rfl⟩,rfl⟩
      exact (sub_eq_zero.mp he) ▸ hw
    intro hz
    obtain ⟨w,hw,he⟩ := hcov j.2 (H.within j.1 j.2 hz)
    exact ⟨w,⟨(z,w),⟨⟨hz,hw⟩,sub_eq_zero.mpr he.symm⟩,rfl⟩,he⟩
  have hv' (j : J) : ∀ z ∈ R j, Geometry.agrees z.2 (V (pid j.2,z.1)) := by
    rintro _ ⟨w,⟨⟨_,hw⟩,_⟩,rfl⟩
    rw [show V (pid j.2,w.2.1) = S.V j.2 w.2.1 from congrFun (heq j.2) _]
    exact hagree _ _ hw
  obtain ⟨n,Q,hQ⟩ := Cuts.projected (pid := fun j : J => pid j.2) hv (fun _ => ha _) hR hv'
  refine ⟨n,Q,fun a i => ?_⟩
  obtain ⟨b,hb⟩ := hQ (i,a)
  obtain ⟨e,he,hcover⟩ := hb.enumerate
  refine ⟨b,e,he,fun y hy => hcover y ?_⟩
  change y ∈ Geometry.rim (Prod.fst '' R (i,a))
  rwa [hp]

end Speissegger.Recovery
