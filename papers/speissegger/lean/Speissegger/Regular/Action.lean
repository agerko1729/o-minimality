module

public import Speissegger.Regular.Family
public import Hilbert16.Interior.LinkUniformView
public import Hilbert16.Interior.LinkComparableClock

/-!
# Independent displacements on every enlarged layout

Only the clock changes. The total holomorphic representative and its
asymptotic data stay fixed throughout. The layout operations follow
Hilbert16.Interior.LinkUniformComparable.
-/

@[expose] public section
noncomputable section

open Function Set Filter Topology
open Hilbert16 Hilbert16.Flags Hilbert16.Flags.Layout
open Transfer Generated
open scoped Classical
namespace Speissegger.Regular

variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {i r : Fin (n+1)} {M A B U p e : ℝ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
  {T : L.Moving m A B U p} {ord : β × ℂ → Y} {V : L.View bg J r}

namespace Reading
variable (P : Reading V)

def shift : Reading V.shift := ⟨P.D.shift P.ρ, P.ρ, P.rate, P.s, P.R, P.k, P.G, P.rep⟩

lemma shift_value : P.shift.value = P.value ∘ shiftPoint := by
  funext x
  change P.G ((P.D.shift P.ρ).high r P.ρ x) = _
  rw [P.D.shift_high]
  rfl

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {y : Y}

lemma jets [l.NeBot] (hj : J ∈ 𝓝 y) : L.JetDisplaced bg y P.value 0 := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp P.shift.safe
  obtain ⟨D,hd,hc,hg,hs,hf⟩ := P.shift.family hM
  exact ⟨D,⟨_,shiftDomain_mem hj,hg.development hs,hg.clean,0,M,hf.since 0⟩,
    EventuallyEq.of_eq (hd.trans P.shift_value),EventuallyEq.of_eq hc⟩

theorem uniform (hj : J ∈ 𝓝 y) : L.UniformAction y P.value 0 := by
  intro β m _ a q H R _ X _ _ _ _ _ c x hc
  let d := liftBG c Y
  have h₀ (i) (hi : H.dep i) : AnalyticAt ℂ (d i) (x,y) := (hc i hi).comp_of_eq analyticAt_fst rfl
  obtain ⟨K,hK,_,hk,W⟩ := window_view R V.dep h₀ ((continuous_snd.tendsto (x,y)).eventually hj)
  have hp : AnalyticOnNhd ℂ (Prod.snd : X × Y → Y) K := fun _ _ => analyticAt_snd
  let Q : Reading W := ⟨P.D.embed R hp hk le_rfl, P.ρ, P.rate, P.s, P.R, P.k, P.G, P.rep⟩
  have hv : Q.value = P.value ∘ R.project Prod.snd := by
    funext w
    change P.G ((P.D.embed (W := W) R hp hk le_rfl).high (R.index r) P.ρ w) = _
    rw [P.D.embed_high (W := W) R hp hk le_rfl]
    rfl
  have h := Q.jets hK
  rw [hv] at h
  exact h.change (.of_forall fun y i hi => congrFun (cleanBG_dep i hi) y)

end Reading

open Interior Elimination in
theorem action {z : ℕ → Fin n → ℝ} {C : Flagged z}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {a : C.box.Scalar} (H : Bridge.Clock C a) (v : X →L[ℝ] ℝ)
    {s : Series} {R : ℝ} {k : ℕ} {G : ℂ → ℂ} (h : s.Represents R k G) :
    C.layout.UniformAction (Links.center C X) (G ∘ Links.action H v) 0 := by
  let P : Reading (Links.view (X := X) H univ) :=
    ⟨Links.principal H v univ, H.a H.r, H.pos, s, R, k, G, h⟩
  change C.layout.UniformAction (Links.center C X) P.value 0
  exact P.uniform (y := Links.center C X) univ_mem

end Speissegger.Regular
