module

public import Speissegger.Recovery.SphereRational
public import Speissegger.Recovery.Time
public import Speissegger.Recovery.Directional
public import Speissegger.Recovery
public import Speissegger.ItineraryBalls

@[expose] public section

/-!
# Monotone arcs in an unbounded chart

A positive change of speed is allowed after the triangular
substitution. Physical time on the two arcs can differ. Each
actual finite trajectory stays in the open coordinate sets.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin
open Speissegger.Recovery

namespace Speissegger.Sphere

set_option autoImplicit false

local notation "Lx" => ContinuousLinearMap.fst ℝ ℝ ℝ

variable {A : Type} {V U : A × Plane → Plane} {K : Set (A × Plane)}

def squeezed (V : A × Plane → Plane) (w : A × Plane) := pull w.2 (V (w.1,view w.2))
def screened (K : Set (A × Plane)) : Set (A × Plane) := {w | w.2 ∈ box ∧ (w.1,view w.2) ∈ K}
def viewEnds (w : A × Ends) := (w.1,view w.2.1,view w.2.2)

theorem mono_squeezed : Cone.mono V K Lx = viewEnds '' Cone.mono (squeezed V) (screened K) Lx := by
  ext ⟨m,x,y⟩
  constructor
  · rintro ⟨T,γ,hT,h₀,h₁,hu⟩
    refine ⟨(m,coord x,coord y),⟨T,fun t => coord (γ t),hT,congrArg coord h₀,congrArg coord h₁,?_⟩,
      by simp [viewEnds,view_coord]⟩
    intro s hs
    obtain ⟨hd,hm,hn⟩ := hu s hs
    change HasDerivAt _ (pull (coord (γ s)) (V (m,view (coord (γ s))))) s ∧
      (coord (γ s) ∈ box ∧ (m,view (coord (γ s))) ∈ K) ∧
      (pull (coord (γ s)) (V (m,view (coord (γ s))))).1 ≠ 0
    rw [view_coord]
    exact ⟨coord_deriv hd,⟨coord_mem _,hm⟩,(pull_fst (coord_mem _) _).mpr hn⟩
  rintro ⟨⟨m',u,v⟩,⟨T,γ,hT,h₀,h₁,hu⟩,he⟩
  rw [← he]
  refine ⟨T,fun s => view (γ s),hT,congrArg view h₀,congrArg view h₁,?_⟩
  intro s hs
  obtain ⟨hd,⟨hb,hm⟩,hn⟩ := hu s hs
  refine ⟨?_,hm,(pull_fst hb _).mp hn⟩
  exact (view_deriv hd hb).congr_deriv (push_pull hb _)

theorem mono_speed {c : Plane → ℝ} (hc : ContinuousOn c box) (hp : ∀ z ∈ box, 0 < c z)
    (hK : K ⊆ {w | w.2 ∈ box}) (he : ∀ w ∈ K, U w = c w.2 • V w) :
    Cone.mono V K Lx = Cone.mono U K Lx := by
  ext ⟨m,x,y⟩
  let D := {z | (m,z) ∈ K ∧ (V (m,z)).1 ≠ 0}
  have hd : D ⊆ box := fun _ hz => hK hz.1
  have hD : {z | (m,z) ∈ K ∧ (U (m,z)).1 ≠ 0} = D := by
    refine Set.ext fun z => and_congr_right fun hz => ?_
    rw [he (m,z) hz]
    change c z * (V (m,z)).1 ≠ 0 ↔ _
    simp [(hp z (hK hz)).ne']
  change Surface.Runs (fun z => V (m,z)) D x y ↔
    Surface.Runs (fun z => U (m,z)) {z | (m,z) ∈ K ∧ (U (m,z)).1 ≠ 0} x y
  rw [hD]
  exact runs_speed_iff (hc.mono hd) (fun z hz => hp _ (hd hz)) (fun z hz => he (m,z) hz.1)

variable {L : Set Atom}

theorem view_definable : DefMap L univ view := by
  let p := DefMap.var (T := L) (X := ℝ)
  have ha : DefMap L univ a :=
    ((DefMap.const (1:ℝ)).sub (p.smul p)).congr (fun _ _ => by simp [a,pow_two])
  have hb : DefMap L univ b :=
    ((DefMap.const (1:ℝ)).add (p.smul p)).congr (fun _ _ => by simp [b,pow_two])
  have hw : DefMap L univ wide := totalQuotient_definable ((DefMap.const (2:ℝ)).smul p) ha
  have hs : DefMap L univ scale := totalQuotient_definable hb ha
  let q := DefMap.var (T := L) (X := Plane)
  exact (q.fst.map hw).pair ((q.fst.map hs).smul (q.snd.map hw))

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem screened_definable (hk : Definable L K) : Definable L (screened K) := by
  let p := DefMap.var (T := L) (X := A × Plane)
  exact (p.snd.test (Itinerary.plane_ball 0 1)).inter ((p.fst.pair (p.snd.map view_definable)).test hk)

theorem viewEnds_definable : DefMap L univ (viewEnds (A := A)) := by
  let p := DefMap.var (T := L) (X := A × Ends)
  exact p.fst.pair ((p.snd.fst.map view_definable).pair (p.snd.snd.map view_definable))

variable {B : Set A} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q] {p : Q → A} {D : Set (Q × Plane)}

theorem squeezed_passage (hcov : CompactCoverage B) (hB : IsCompact B) (hdef : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ U (B ×ˢ Metric.closedBall (0 : Plane) 1))
    {c : Plane → ℝ} (hc : ContinuousOn c box) (hpos : ∀ z ∈ box, 0 < c z)
    (he : ∀ m ∈ B, ∀ z ∈ box, U (m,z) = c z • squeezed V (m,z))
    (hparam : DefMap sourceAtoms univ p) (hk : Definable sourceAtoms D)
    (hsub : ∀ w ∈ D, p w.1 ∈ B) :
    Definable sourceAtoms (Cone.mono (liftField p V) D Lx) := by
  have hD : screened D ⊆ (p ⁻¹' B) ×ˢ Metric.ball 0 1 :=
    fun w hz => ⟨hsub (w.1,view w.2) hz.2,hz.1⟩
  have hu := analytic_square_pull_x hcov hB hdef ha hparam (screened_definable hk) hD
  have heq : Cone.mono (squeezed (liftField p V)) (screened D) Lx =
      Cone.mono (liftField p U) (screened D) Lx :=
    mono_speed hc hpos (fun _ hz => hz.1)
      (fun w hz => he _ (hsub (w.1,view w.2) hz.2) _ hz.1)
  rw [mono_squeezed,heq]
  exact (viewEnds_definable.restrict hu (subset_univ _)).image

end Speissegger.Sphere
