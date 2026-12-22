/- Copyright (c) 2026 Alex Gerko. Adapted in part from
   Hilbert16.Interior.SceneJointPacket at
   b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2 under 0BSD. -/
module

public import Speissegger.Terminal.Weight

@[expose] public section

/-!
# Preparing a leading gain and joint time and state profiles

The state exponents need not be integral. Purely base-dependent
inputs can have nonzero limits. They use a complete clock scheme.
-/

noncomputable section
open Set Filter Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Terminal
open Diagonal Prepare

variable {α E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {U : Generic α} (D : State U) (old : α → ℝ)

structure Packet (g : RealAt α) (y : Point α → E) (p : E) (pure : Prop) where
  C : Clock U
  nearer : C.nearer old
  J : Type
  [finite : Fintype J]
  A : Array2 α J
  univariate : pure → A.β = 0
  point : J → ℂ
  limit : Tendsto (A.current C.log D.v) U.tested (𝓝 (point,0))
  amplitude : α → ℝ
  weight : ℚ
  shape : Space (J → ℂ) (Scene.Profiles.count J) → E
  unit : Space (J → ℂ) (Scene.Profiles.count J) → ℝ
  analytic_shape : AnalyticAt ℝ shape (point,0)
  analytic_unit : AnalyticAt ℝ unit (point,0)
  anchor : shape (point,0) = p
  active : unit (point,0) ≠ 0
  positive : ∀ᶠ x in U.tested, 0 < amplitude x.1
  read : ∀ᶠ x in U.tested, y x = shape (A.current C.log D.v x)
  gain : ∀ᶠ x in U.tested, C.offset (project x)*g (project x) =
    (amplitude x.1*Real.exp ((weight:ℝ)*C.log x)) * unit (A.current C.log D.v x)

attribute [instance] Packet.finite

def sample (f : ι → RealAt α) (w : ι → ℚ) (x : Point α) (i : ι) :=
  f i (project x)*|D.z x|^(w i:ℝ)

theorem packet_expr {g : RealAt α} {f : ι → RealAt α} {w : ι → ℚ} {l : ι → ℝ}
    (hg : RealExpr U g) (hn : ∀ᶠ z in U.base, g z ≠ 0) (hf : ∀ i, RealExpr U (f i))
    (hl : ∀ i, Tendsto (fun x => sample D f w x i) U.tested (𝓝 (l i)))
    (hz : ∀ i, w i ≠ 0 → l i = 0) :
    Nonempty (Packet D old g (sample D f w) l (w = 0)) := by
  let F := fun j : Option ι => j.elim g f
  have hF : ∀ j, Controlled U (fun z => (F j z : ℂ)) := by
    rintro (_|j)
    · exact hg.expr.control
    exact (hf _).expr.control
  obtain ⟨C,hC,S,hS⟩ := Scheme.complete hF old
  obtain ⟨e,he⟩ := (Factor.expr hg).sign hn
  let J := S.J ⊕ ι
  let t : J → Base.Term α := Sum.elim S.input (fun i => S.output (some i))
  let b : J → ℚ := Sum.elim (fun _ => 0) w
  let c : J → ℂ := Sum.elim S.point (fun i => (l i:ℂ)/S.shape S.point (some i))
  let A := array C t b
  have ha := eval_array C D t b
  have hd : ∀ j : J, Tendsto (fun x => A.eval x.1 (C.log x) (D.v x) j) U.tested (𝓝 (c j)) := by
    intro j
    have h₁ : Tendsto (fun x => C.value (t j) (project x)*↑(|D.z x|^(b j:ℝ))) U.tested (𝓝 (c j)) := by
      cases j with
      | inl i => simpa [c,t,b,Function.comp_def] using (C.expr _).lim (S.converges i)
      | inr i => exact power_limit D S (some i) (w i) (hl i)
    exact h₁.congr' (ha.mono fun _ h => (h j).symm)
  have hv : ∀ j, ¬ (A.a j = 0 ∧ A.b j = 0) → c j = 0 := by
    rintro (i|i) h
    · exact hS.1 i (fun he => h ⟨he,rfl⟩)
    exact power_vanish D S hS (some i) (w i) (hl i) (hz i) h
  have hw (h : w = 0) : A.β = 0 := by
    have ht : b = 0 := by funext j; cases j <;> simp [b,h]
    funext i
    simp [Array2.β,A,array,ht]
  let E := Space (J → ℂ) (Scene.Profiles.count J)
  let pick := fun (x : E) (i : S.J) => Scene.Profiles.join x (.inl i)
  have hp : pick (c,0) = S.point := by funext i; simp [pick,Scene.Profiles.join_zero,c]
  let sh := fun (x : E) i => (Scene.Profiles.join x (.inr i)*S.shape (pick x) (some i)).re
  let u := fun (x : E) => sign C.direction * sign e / relative S none (pick x)
  have hj := analyticAt_pi_iff.mp (Scene.Profiles.analytic_join (c,0))
  have hk : AnalyticAt ℝ pick (c,0) := AnalyticAt.pi fun i => hj _
  have hL := analyticAt_pi_iff.mp (S.analytic.comp_of_eq hk hp)
  have hu : AnalyticAt ℝ u (c,0) :=
    analyticAt_const.div ((relative_analytic S none).comp_of_eq hk hp) (by simp [hp,relative_one])
  have hs : ∀ᶠ x in U.tested, ∀ i, Scene.Profiles.join (A.current C.log D.v x) i =
      C.value (t i) (project x)*↑(|D.z x|^(b i:ℝ)) := by
    filter_upwards [ha] with x h i
    rw [Array2.recover]; exact h i
  have hb : ∀ᶠ x in U.tested, pick (A.current C.log D.v x) = S.args (project x) := by
    filter_upwards [hs] with x h
    funext i
    simpa [pick,Scheme.args,t,b] using h (.inl i)
  have hm := real_gain S none e he
  refine ⟨⟨C,hC,J,A,hw,c,A.limit hd hv,fun a => sign e*coeff S none a,(S.output none).weight+1,sh,u,
    AnalyticAt.pi (fun i => (Complex.reCLM.analyticAt _).comp ((hj _).mul (hL _))),hu,
    ?_,?_,hm.mono (fun _ h => h.1),?_,?_⟩⟩
  · funext i
    simp only [sh,Scene.Profiles.join_zero,hp,c,Sum.elim_inr]
    rw [div_mul_cancel₀ _ (S.margin (some i)),Complex.ofReal_re]
  · simp only [u,hp,relative_one,div_one]
    exact mul_ne_zero (sign_ne _) (sign_ne _)
  · filter_upwards [hs,hb,U.from_base.eventually S.formula] with x h₁ h₂ he
    funext i
    have hh : (f i (project x):ℂ) =
        C.value (S.output (some i)) (project x)*S.shape (S.args (project x)) (some i) := he (some i)
    have h : (sample D f w x i:ℂ) = Scene.Profiles.join (A.current C.log D.v x) (.inr i) *
        S.shape (pick (A.current C.log D.v x)) (some i) := by
      rw [sample,Complex.ofReal_mul,hh,h₁,h₂]
      exact mul_right_comm _ _ _
    exact congrArg Complex.re h
  filter_upwards [hb,hm] with x h he
  simp only [u,h,Rat.cast_add,Rat.cast_one]
  exact he.2

end Speissegger.Terminal
