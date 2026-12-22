module

public import Speissegger.Recovery.SphereCompactify
public import Speissegger.Recovery.SphereTriangular
public import Speissegger.Recovery.Universal

@[expose] public section

/-!
# Projected analytic fields have definable monotone arcs

The projected family is taken to vanish outside the compact
parameter set. The original field is required to be analytic
only near that set times the sphere.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly DulacOmin
open Speissegger.Recovery

namespace Speissegger.Sphere

set_option autoImplicit false

variable {A : Type} {B : Set A} {F : A × Space → Space} {V : A × Plane → Plane}

def raw (F : A × Space → Space) (w : A × Plane) := velocity w.2 (F (w.1,embed w.2))
def slow (F : A × Space → Space) (w : A × Plane) := pull w.2 (scaledVel w.2 (F (w.1,cap w.2)))
def Describes (B : Set A) (F : A × Space → Space) (V : A × Plane → Plane) :=
  (∀ m ∈ B, ∀ z, V (m,z) = raw F (m,z)) ∧ (∀ m ∉ B, ∀ z, V (m,z) = 0)

theorem slow_eq (hf : Describes B F V) {m : A} (hm : m ∈ B) {z : Plane} (hz : z ∈ box) :
    slow F (m,z) = rate z • squeezed V (m,z) := by
  change pull z (scaledVel z (F (m,cap z))) = rate z • pull z (V (m,view z))
  rw [hf.1 m hm,raw,embed_view hz,scaled_velocity hz,pull_smul]

def turn (z : Space) : Space := (z.1.swap,z.2)
def turned (F : A × Space → Space) (w : A × Space) := turn (F (w.1,turn w.2))

theorem turn_mem {p : Space} (h : p ∈ globe) : turn p ∈ globe := by
  change p.1.2*p.1.2+p.1.1*p.1.1+p.2*p.2 = 1
  rw [add_comm (p.1.2*p.1.2)]
  exact h

theorem size_swap (z : Plane) : size z.swap = size z := by dsimp [size]; ring
theorem embed_swap (z : Plane) : embed z.swap = turn (embed z) := by rw [embed,size_swap]; rfl
theorem velocity_swap (z : Plane) (w : Space) :
    (velocity z.swap w).swap = velocity z (turn w) := by rw [velocity,size_swap]; rfl

theorem Describes.swap (hf : Describes B F V) : Describes B (turned F) (swapField V) := by
  constructor
  · intro m hm z
    change (V (m,z.swap)).swap = velocity z (turn (F (m,turn (embed z))))
    rw [hf.1 m hm,raw,embed_swap,velocity_swap]
  intro m hm z
  change (V (m,z.swap)).swap = 0
  rw [hf.2 m hm]
  rfl

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem analytic_slow (ha : AnalyticOnNhd ℝ F (B ×ˢ globe)) :
    AnalyticOnNhd ℝ (slow F) (B ×ˢ Metric.closedBall (0 : Plane) 1) := by
  intro w hw
  let f := fun x : A × Plane => (x.1,cap x.2)
  have hf : AnalyticAt ℝ f w := analyticAt_fst.prod (analytic_cap analyticAt_snd)
  exact analytic_pull analyticAt_snd (analytic_scaledVel analyticAt_snd
    ((ha (f w) ⟨hw.1,cap_mem _⟩).comp hf))

theorem analytic_turn (z : Space) : AnalyticAt ℝ turn z :=
  ((analyticAt_snd.comp analyticAt_fst).prod (analyticAt_fst.comp analyticAt_fst)).prod analyticAt_snd

theorem analytic_turned (ha : AnalyticOnNhd ℝ F (B ×ˢ globe)) :
    AnalyticOnNhd ℝ (turned F) (B ×ˢ globe) := by
  intro w hw
  let f := fun x : A × Space => (x.1,turn x.2)
  have hf : AnalyticAt ℝ f w := analyticAt_fst.prod ((analytic_turn _).comp analyticAt_snd)
  exact (analytic_turn _).comp ((ha (f w) ⟨hw.1,turn_mem hw.2⟩).comp hf)

theorem analytic_phase (ha : AnalyticOnNhd ℝ F (B ×ˢ globe)) (hf : Describes B F V) :
    ∀ m, AnalyticOnNhd ℝ (fun z => V (m,z)) univ := by
  intro m
  by_cases hm : m ∈ B
  · rw [show (fun z => V (m,z)) = (fun z => raw F (m,z)) from funext (hf.1 m hm)]
    intro z _
    let f := fun z : Plane => (m,embed z)
    have hg : AnalyticAt ℝ f z := analyticAt_const.prod (analytic_embed analyticAt_id)
    exact analytic_velocity analyticAt_id ((ha (f z) ⟨hm,embed_mem _⟩).comp hg)
  rw [show (fun z => V (m,z)) = (fun _ => 0) from funext (hf.2 m hm)]
  exact fun _ _ => analyticAt_const

variable [FiniteDimensional ℝ A] {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q] {p : Q → A} {D : Set (Q × Plane)}

local notation "Lx" => ContinuousLinearMap.fst ℝ ℝ ℝ
local notation "Ly" => ContinuousLinearMap.snd ℝ ℝ ℝ

theorem projected_mono_x (hc : CompactCoverage B) (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ F (B ×ˢ globe)) (hf : Describes B F V)
    (hp : DefMap sourceAtoms univ p) (hd : Definable sourceAtoms D) :
    Definable sourceAtoms (Cone.mono (liftField p V) D Lx) := by
  let D' := {w : Q × Plane | p w.1 ∈ B ∧ w ∈ D}
  have hd' : Definable sourceAtoms D' := ((DefMap.var.fst.map hp).test hb).inter hd
  have he : Cone.mono (liftField p V) D Lx = Cone.mono (liftField p V) D' Lx := by
    ext ⟨m,x,y⟩
    constructor
    · rintro ⟨T,γ,hT,h₀,h₁,hγ⟩
      have hpm : p m ∈ B := by
        by_contra hn
        have h := (hγ 0 (left_mem_Icc.mpr hT.le)).2.2
        change (V (p m,γ 0)).1 ≠ 0 at h
        exact h (by rw [hf.2 _ hn]; rfl)
      refine ⟨T,γ,hT,h₀,h₁,fun t ht => ?_⟩
      obtain ⟨h,hD,hN⟩ := hγ t ht
      exact ⟨h,⟨hpm,hD⟩,hN⟩
    rintro ⟨T,γ,hT,h₀,h₁,hγ⟩
    refine ⟨T,γ,hT,h₀,h₁,fun t ht => ?_⟩
    obtain ⟨h,⟨_,hD⟩,hN⟩ := hγ t ht
    exact ⟨h,hD,hN⟩
  rw [he]
  exact squeezed_passage hc hB hb (analytic_slow ha) rate_continuous.continuousOn rate_pos
    (fun _ hm _ hz => slow_eq hf hm hz) hp hd' (fun _ hw => hw.1)

theorem projected_mono (hc : CompactCoverage B) (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ F (B ×ˢ globe)) (hf : Describes B F V) : MonotoneFamily sourceAtoms V := by
  intro Q _ _ _ p D hp hd i
  cases i
  · let L := (Ly).prod Lx
    let r := DefMap.var (T := sourceAtoms) (X := Q × Plane)
    have hk : Definable sourceAtoms (swapDomain D) := (r.fst.pair (r.snd.apply L)).test hd
    have h := projected_mono_x hc hB hb (analytic_turned ha) hf.swap hp hk
    let q := DefMap.var (T := sourceAtoms) (X := Q × Ends)
    have he : Cone.mono (liftField p V) D (Geometry.axis false) = {w : Q × Ends |
        (w.1,w.2.1.swap,w.2.2.swap) ∈ Cone.mono (swapField (liftField p V)) (swapDomain D) Lx} :=
      Set.ext fun w => mono_swap_iff w.1 w.2.1 w.2.2
    rw [he]
    exact (q.fst.pair ((q.snd.fst.apply L).pair (q.snd.snd.apply L))).test h
  exact projected_mono_x hc hB hb ha hf hp hd

end Speissegger.Sphere
