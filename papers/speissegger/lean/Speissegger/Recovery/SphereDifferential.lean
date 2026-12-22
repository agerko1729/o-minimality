module

public import Speissegger.Recovery.SphereStereo

@[expose] public section

/-! # Preserving physical time in a stereographic chart -/

noncomputable section
open Set Dulac Hilbert16

namespace Speissegger.Sphere

set_option autoImplicit false

variable {s : ℝ} {γ : ℝ → Plane} {p : ℝ → Space} {w n : Space}

theorem reflect_deriv (n : Space) (h : HasDerivAt p w s) :
    HasDerivAt (fun t => reflect n (p t)) (reflect n w) s := by
  have hx : HasDerivAt (fun t => (p t).1.1) w.1.1 s := by simpa using h.hasFDerivAt.fst.fst.hasDerivAt
  have hy : HasDerivAt (fun t => (p t).1.2) w.1.2 s := by simpa using h.hasFDerivAt.fst.snd.hasDerivAt
  have hz : HasDerivAt (fun t => (p t).2) w.2 s := by simpa using h.hasFDerivAt.snd.hasDerivAt
  have hd : HasDerivAt (fun t => dot n (p t)) (dot n w) s :=
    ((hx.const_mul n.1.1).add (hy.const_mul n.1.2)).add (hz.const_mul n.2)
  exact h.sub ((hd.const_mul 2).smul_const n)

theorem embed_deriv (h : HasDerivAt γ (velocity (γ s) w) s) (ht : dot (embed (γ s)) w = 0) :
    HasDerivAt (fun t => embed (γ t)) w s := by
  let z := γ s
  let v := velocity z w
  have hx : HasDerivAt (fun t => (γ t).1) v.1 s := by simpa [v,z] using h.hasFDerivAt.fst.hasDerivAt
  have hy : HasDerivAt (fun t => (γ t).2) v.2 s := by simpa [v,z] using h.hasFDerivAt.snd.hasDerivAt
  have hd : HasDerivAt (fun t => size (γ t)) ((size z)^2*w.2/2) s := by
    apply (((hx.mul hx).const_add 1).add (hy.mul hy)).congr_deriv
    have hv := velocity_id ht
    dsimp only [v,z]
    linarith
  have hn : size (γ s) ≠ 0 := (size_pos _).ne'
  have h₁ := (hx.const_mul 2).div hd hn
  have h₂ := (hy.const_mul 2).div hd hn
  have h₃ := ((hasDerivAt_const s (2:ℝ)).div hd hn).const_sub 1
  apply ((h₁.prodMk h₂).prodMk h₃).congr_deriv
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> dsimp [v,velocity,z] <;> field_simp [hn] <;> ring

theorem project_deriv (h : HasDerivAt p w s) (hp : p s ∈ globe) (hn : p s ≠ north) :
    HasDerivAt (fun t => project (p t)) (velocity (project (p s)) w) s := by
  have hx : HasDerivAt (fun t => (p t).1.1) w.1.1 s := by simpa using h.hasFDerivAt.fst.fst.hasDerivAt
  have hy : HasDerivAt (fun t => (p t).1.2) w.1.2 s := by simpa using h.hasFDerivAt.fst.snd.hasDerivAt
  have hz : HasDerivAt (fun t => (p t).2) w.2 s := by simpa using h.hasFDerivAt.snd.hasDerivAt
  have he := nonpole hp hn
  have h₁ := hx.div (hz.const_sub 1) he
  have h₂ := hy.div (hz.const_sub 1) he
  apply (h₁.prodMk h₂).congr_deriv
  unfold velocity
  rw [project_size hp hn]
  apply Prod.ext <;> dsimp [project] <;> field_simp [he] <;> ring

variable {X : Space → Space}

def Tangent (X : Space → Space) := ∀ p ∈ globe, dot p (X p) = 0

theorem tangent_local (h : Tangent X) (hn : n ∈ globe) (z : Plane) :
    dot (embed z) (reflect n (X (paint n z))) = 0 := by
  have he := reflect_dot hn (paint n z) (X (paint n z))
  have hr : reflect n (paint n z) = embed z := reflect_twice hn _
  rw [hr,h _ (paint_visible hn z).1] at he
  exact he

theorem chart_regular (h : Tangent X) (hn : n ∈ globe) (z : Plane) :
    chartField n X z ≠ 0 ↔ X (paint n z) ≠ 0 :=
  (not_congr (velocity_zero (tangent_local h hn z))).trans (reflect_ne_zero hn _)

theorem paint_deriv (hn : n ∈ globe) (ht : Tangent X) (h : HasDerivAt γ (chartField n X (γ s)) s) :
    HasDerivAt (fun t => paint n (γ t)) (X (paint n (γ s))) s := by
  have he := embed_deriv h (tangent_local ht hn (γ s))
  exact (reflect_deriv n he).congr_deriv (reflect_twice hn _)

theorem read_deriv (hn : n ∈ globe) (h : HasDerivAt p (X (p s)) s) (hp : p s ∈ visible n) :
    HasDerivAt (fun t => read n (p t)) (chartField n X (read n (p s))) s := by
  have he := project_deriv (reflect_deriv n h) (reflect_mem hn hp.1) (reflect_visible hn hp)
  rw [chartField,paint_read hn hp]
  exact he

end Speissegger.Sphere
