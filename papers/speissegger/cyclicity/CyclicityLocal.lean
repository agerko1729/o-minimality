module
public import CyclicityQuestion
public import CompactGraph
public import Speissegger.Intrinsic.Chart
public import AppendixProof

/-!
# Choosing common neighborhoods

Apply the compact graph lemma just on K × H. The tube lemma supplies
open neighborhoods U and W with U × W inside both the original domain
and the domain of the restricted analytic graph. Intersect an isolating
neighborhood with W to transfer isolation.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Cyclicity
open Question FamilyQuestion CycleQuestion
set_option autoImplicit false

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ A] in
private theorem localize {K : Set A} {H M : Set E} {D B : Set (A × E)} {V Y : A × E → E}
    (hk : IsCompact K) (hh : IsCompact H) (hd : IsOpen D) (hb : IsOpen B)
    (hkd : K ×ˢ H ⊆ D) (hkb : K ×ˢ H ⊆ B)
    (he : ∀ a p, p ∈ M → (a,p) ∈ D → V (a,p) = Y (a,p))
    (hcount : Bounds.Bounded Y B M) : LocalBound K H D M V := by
  obtain ⟨U,W,hu,hw,hku,hhw,huw⟩ :=
    generalized_tube_lemma hk hh (hd.inter hb) (subset_inter hkd hkb)
  obtain ⟨N,hN⟩ := hcount
  refine ⟨U,W,N,hu,hw,hku,hhw,huw.trans inter_subset_left,fun a ha => le_trans ?_ (hN a)⟩
  have horbit (C : Set E) (hC : C ⊆ W) :
      Orbit (M ∩ fibre D a) (fun p => V (a,p)) C ↔
        Orbit (M ∩ fibre B a) (fun p => Y (a,p)) C := by
    have h (p) (hp : p ∈ C) : (a,p) ∈ D ∩ B := huw ⟨ha,hC hp⟩
    constructor
    · rintro ⟨hc,hm⟩
      exact ⟨GlobalSections.periodic_transfer hc (fun p hp => he a p (hm hp).1 (h p hp).1),
        fun p hp => ⟨(hm hp).1,(h p hp).2⟩⟩
    rintro ⟨hc,hm⟩
    exact ⟨GlobalSections.periodic_transfer hc (fun p hp => (he a p (hm hp).1 (h p hp).1).symm),
      fun p hp => ⟨(hm hp).1,(h p hp).1⟩⟩
  apply encard_mono
  rintro C ⟨⟨hc,L,hl,hcl,hi⟩,hcw⟩
  refine ⟨(horbit C hcw).mp hc, L ∩ W, hl.inter hw, subset_inter hcl hcw, ?_⟩
  intro C' hc' hs
  exact hi C' ((horbit C' (hs.trans inter_subset_right)).mpr hc') (hs.trans inter_subset_left)

theorem plane_cyclicity : PlaneCyclicity := by
  intro A _ _ _ K H D V hk hh hd hsub hv
  obtain ⟨B,hb,hs,ha,hg⟩ := CompactFamily.given_near_compact (hk.prod hh) hv
  have hp : Planar B V := by
    intro a
    refine ⟨hb.preimage (continuous_const.prodMk continuous_id), ?_⟩
    intro z hz
    exact ((ha _ hz).comp (analyticAt_const.prod analyticAt_id)).contDiffAt.contDiffWithinAt
  exact localize hk hh hd hb hsub hs (fun _ _ _ _ => rfl) ((Appendix.bounded A).1 V B hg hp)

/-- Pointwise version of Sphere.Intrinsic.extended for a field defined
only near the compact locus. -/
private theorem radial_extension {V : A × Space → Space} {a : A} {p n : Space}
    (hn : n ∈ sphere) (hp : p ∈ sphere) (hv : p ≠ pole n)
    (ha : AnalyticAt ℝ (fun w : A × Plane => V (w.1, fromChart n w.2)) (a, intoChart n p)) :
    AnalyticAt ℝ (Sphere.extend V) (a,p) := by
  have hpn : p ∈ Sphere.visible n := ⟨hp,hv⟩
  have hr : AnalyticAt ℝ (fun q : Space => Sphere.read n (Sphere.radial q)) p :=
    (Sphere.analytic_read hn hpn).comp_of_eq (Sphere.analytic_radial hp) (Sphere.radial_eq hp)
  have hc : AnalyticAt ℝ (fun t : A × Space => (t.1,Sphere.read n (Sphere.radial t.2))) (a,p) :=
    analyticAt_fst.prod (hr.comp_of_eq analyticAt_snd rfl)
  change AnalyticAt ℝ (fun w : A × Plane => V (w.1,Sphere.paint n w.2)) (a,Sphere.read n p) at ha
  refine (ha.comp_of_eq hc (by simp [Sphere.radial_eq hp])).congr ?_
  filter_upwards [(continuous_snd.tendsto (a,p)).eventually (Sphere.radial_visible hpn)] with t ht
  exact congrArg (fun v => V (t.1,v)) (Sphere.paint_read hn ht)

theorem sphere_cyclicity : SphereCyclicity := by
  intro A _ _ _ K H D V hk hh hsph hd hsub hv ht
  let T := Sphere.extend V
  let Y := fun w : A × Space => T w - dot w.2 (T w) • w.2
  have hy : AnalyticOnNhd ℝ Y (K ×ˢ H) := by
    rintro ⟨a,p⟩ ⟨ha,hp⟩
    obtain ⟨n,hn,hvis,hv'⟩ := hv a ha p hp
    have h := radial_extension hn (hsph hp) hvis hv'
    exact h.sub ((Sphere.analytic_dot analyticAt_snd h).smul analyticAt_snd)
  obtain ⟨B,hb,hs,ha,hg⟩ := CompactFamily.given_near_compact (hk.prod hh) hy
  have hr : Spherical B Y := by
    have hc (a : A) (n : Space) (z : Plane) : AnalyticAt ℝ (fun x => (a,fromChart n x)) z :=
      analyticAt_const.prod (Sphere.analytic_paint n z)
    refine ⟨?_, ?_, ?_⟩
    · intro a n _
      exact hb.preimage (continuous_iff_continuousAt.mpr fun z => (hc a n z).continuousAt)
    · intro a n _ z hz
      exact ((ha _ hz).comp_of_eq (hc a n z) rfl).contDiffAt.contDiffWithinAt
    intro a p hp _
    change Sphere.dot p (T (a,p) - Sphere.dot p (T (a,p)) • p) = 0
    rw [Sphere.dot_sub, Sphere.dot_smul, show Sphere.dot p p = 1 from hp, mul_one, sub_self]
  apply localize hk hh hd hb hsub hs _ ((Appendix.bounded A).2 Y B hg hr)
  intro a p hp hD
  dsimp only [Y,T]
  rw [Sphere.extend_eq V a hp, ht a p hp hD, zero_smul, sub_zero]

end Speissegger.Cyclicity
