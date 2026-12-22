module

public import Speissegger.Recovery.SphereFrame

@[expose] public section

/-! # Position and velocity in a stereographic chart -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Sphere

set_option autoImplicit false

def size (z : Plane) := 1+z.1*z.1+z.2*z.2
def embed (z : Plane) : Space := ((2*z.1/size z,2*z.2/size z),1-2/size z)
def project (p : Space) : Plane := (p.1.1/(1-p.2),p.1.2/(1-p.2))
def velocity (z : Plane) (w : Space) : Plane :=
  (size z/2*(w.1.1+z.1*w.2),size z/2*(w.1.2+z.2*w.2))
def paint (n : Space) (z : Plane) := reflect n (embed z)
def read (n p : Space) := project (reflect n p)
def visible (n : Space) := globe \ {pole n}
def chartField (n : Space) (X : Space → Space) (z : Plane) :=
  velocity z (reflect n (X (paint n z)))

variable {n p : Space}

theorem size_pos (z : Plane) : 0 < size z := by
  unfold size
  nlinarith [sq_nonneg z.1,sq_nonneg z.2]

theorem embed_mem (z : Plane) : embed z ∈ globe := by
  change dot (embed z) (embed z) = 1
  unfold dot embed
  field_simp [(size_pos z).ne']
  unfold size
  ring

theorem embed_ne (z : Plane) : embed z ≠ north := by
  have h : 0 < 2/size z := div_pos (by norm_num) (size_pos z)
  intro he
  have h' : 1-2/size z = 1 := congrArg Prod.snd he
  linarith

theorem nonpole (hz : p ∈ globe) (hn : p ≠ north) : 1-p.2 ≠ 0 :=
  sub_ne_zero.mpr (fun he => hn (north_of_top hz he.symm))

theorem project_embed (z : Plane) : project (embed z) = z := by
  apply Prod.ext <;> dsimp [project,embed] <;> field_simp [(size_pos z).ne'] <;> ring

theorem project_size (hp : p ∈ globe) (hn : p ≠ north) :
    size (project p) = 2/(1-p.2) := by
  unfold size project
  field_simp [nonpole hp hn]
  change p.1.1*p.1.1+p.1.2*p.1.2+p.2*p.2 = 1 at hp
  nlinarith

theorem embed_project (hp : p ∈ globe) (hn : p ≠ north) : embed (project p) = p := by
  unfold embed
  rw [project_size hp hn]
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> dsimp [project] <;> field_simp [nonpole hp hn]
  ring

theorem reflect_visible (hn : n ∈ globe) (hp : p ∈ visible n) : reflect n p ≠ north := by
  intro h
  have he : p = pole n := by rw [pole,← h,reflect_twice hn]
  exact hp.2 he

theorem paint_visible (hn : n ∈ globe) (z : Plane) : paint n z ∈ visible n := by
  refine ⟨reflect_mem hn (embed_mem z),?_⟩
  intro h
  change reflect n (embed z) = reflect n north at h
  exact embed_ne z (by rw [← reflect_twice hn (embed z),h,reflect_twice hn])

theorem read_paint (hn : n ∈ globe) (z : Plane) : read n (paint n z) = z := by
  rw [read,paint,reflect_twice hn,project_embed]

theorem paint_read (hn : n ∈ globe) (hp : p ∈ visible n) : paint n (read n p) = p := by
  rw [paint,read,embed_project (reflect_mem hn hp.1) (reflect_visible hn hp),reflect_twice hn]

theorem tangent_relation {z : Plane} {w : Space} (h : dot (embed z) w = 0) :
    2*z.1*w.1.1+2*z.2*w.1.2+(size z-2)*w.2=0 := by
  unfold dot embed at h
  field_simp [(size_pos z).ne'] at h
  linear_combination h

theorem velocity_id {z : Plane} {w : Space} (h : dot (embed z) w = 0) :
    2*z.1*(velocity z w).1 + 2*z.2*(velocity z w).2 = (size z)^2*w.2/2 := by
  have ht := tangent_relation h
  dsimp [velocity,size] at *
  linear_combination (1+z.1*z.1+z.2*z.2)/2*ht

theorem velocity_zero {z : Plane} {w : Space} (h : dot (embed z) w = 0) :
    velocity z w = 0 ↔ w = 0 := by
  constructor
  · intro he
    have ht := velocity_id h
    rw [he] at ht
    have hz : w.2 = 0 := by
      simpa [(size_pos z).ne'] using ht.symm
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    simp [velocity,hz,(size_pos z).ne'] at hx hy
    exact Prod.ext (Prod.ext hx hy) hz
  rintro rfl
  simp [velocity]

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {m : A}
  {f : A → Plane} {g : A → Space}

theorem analytic_size (hf : AnalyticAt ℝ f m) : AnalyticAt ℝ (fun x => size (f x)) m := by
  have h := analyticAt_fst.comp hf
  have k := analyticAt_snd.comp hf
  exact (analyticAt_const.add (h.mul h)).add (k.mul k)

theorem analytic_embed (hf : AnalyticAt ℝ f m) : AnalyticAt ℝ (fun x => embed (f x)) m := by
  have hs := analytic_size hf
  have hn := (size_pos (f m)).ne'
  exact (((analyticAt_const.mul (analyticAt_fst.comp hf)).div hs hn).prod
    ((analyticAt_const.mul (analyticAt_snd.comp hf)).div hs hn)).prod
      (analyticAt_const.sub (analyticAt_const.div hs hn))

theorem analytic_velocity (hf : AnalyticAt ℝ f m) (hg : AnalyticAt ℝ g m) :
    AnalyticAt ℝ (fun x => velocity (f x) (g x)) m := by
  have hs := (analytic_size hf).div_const (c := (2:ℝ))
  have h := analyticAt_fst.comp hg
  have k := analyticAt_snd.comp hg
  exact (hs.mul ((analyticAt_fst.comp h).add ((analyticAt_fst.comp hf).mul k))).prod
    (hs.mul ((analyticAt_snd.comp h).add ((analyticAt_snd.comp hf).mul k)))

theorem read_continuousAt (hn : n ∈ globe) (hp : p ∈ visible n) : ContinuousAt (read n) p := by
  have h : ContinuousAt (reflect n) p := (analytic_reflect analyticAt_const analyticAt_id).continuousAt
  have hz := nonpole (reflect_mem hn hp.1) (reflect_visible hn hp)
  exact (h.fst.fst.div (continuousAt_const.sub h.snd) hz).prodMk
    (h.fst.snd.div (continuousAt_const.sub h.snd) hz)

variable [FiniteDimensional ℝ A] {L : Set Atom}

theorem size_definable (hf : DefMap L univ f) : DefMap L univ (fun w => size (f w)) :=
  ((DefMap.const (1:ℝ)).add (hf.fst.smul hf.fst)).add (hf.snd.smul hf.snd)

theorem embed_definable (hf : DefMap L univ f) : DefMap L univ (fun w => embed (f w)) := by
  have hs := size_definable hf
  let c := DefMap.const (T := L) (X := A) (2:ℝ)
  exact ((Recovery.totalQuotient_definable (c.smul hf.fst) hs).pair
    (Recovery.totalQuotient_definable (c.smul hf.snd) hs)).pair
      ((DefMap.const (1:ℝ)).sub (Recovery.totalQuotient_definable c hs))

theorem velocity_definable (hf : DefMap L univ f) (hg : DefMap L univ g) :
    DefMap L univ (fun w => velocity (f w) (g w)) := by
  have hs := Recovery.totalQuotient_definable (size_definable hf) (DefMap.const (2:ℝ))
  exact (hs.smul (hg.fst.fst.add (hf.fst.smul hg.snd))).pair
    (hs.smul (hg.fst.snd.add (hf.snd.smul hg.snd)))

theorem paint_definable (hn : DefMap L univ g) (hz : DefMap L univ f) :
    DefMap L univ (fun w => paint (g w) (f w)) :=
  reflect_definable hn (embed_definable hz)

end Speissegger.Sphere
