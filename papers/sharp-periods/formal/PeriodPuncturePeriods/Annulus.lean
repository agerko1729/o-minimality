module

public import PeriodPuncturePeriods.Circle

@[expose] public section

/-!
# Radial deformation makes the periods independent of the radii
-/

noncomputable section

namespace SharpPeriods.PuncturePeriods

open Set Function unitInterval PathCocycles MarkedLine
open scoped Topology
set_option autoImplicit false

variable {n : ℕ} {a : Fin n → ℂ} {G : Type} [AddCommGroup G]


namespace Radius

variable {i : Fin n} (s r : Radius a i)

def mix (t : I) : Radius a i := by
  have t' := sub_nonneg.mpr t.property.2
  refine ⟨(1-t.val)*s.r+t.val*r.r,?_,?_⟩
  · exact (convex_Ioi (0:ℝ)) s.positive r.positive t' t.property.1 (sub_add_cancel _ _)
  intro j h
  exact (convex_Iio (dist (a j) (a i))) (s.bound j h) (r.bound j h) t' t.property.1 (sub_add_cancel _ _)

theorem eq {s r : Radius a i} (h : s.r=r.r) : s=r := by cases s;cases r;cases h;rfl

def annulus : C(I×I,Line a) where
  toFun p := (mix s r p.2).loop p.1
  continuous_toFun := by
    have u : Continuous (fun p : I×I => (mix s r p.2).r) := by
      change Continuous (fun p : I×I => (1-p.2.val)*s.r+p.2.val*r.r)
      fun_prop
    exact (continuous_const.add ((Complex.continuous_ofReal.comp u).mul
      (phase_cont.comp continuous_fst))).subtype_mk _

theorem independent {u : Arc (Line a) → G} (h : Closed u) : u s.loop = u r.loop := by
  have l : mix s r 0=s := eq (by simp [mix])
  have t : mix s r 1=r := eq (by simp [mix])
  let b := annulus s r
  have x : row b 0=s.loop := congrArg loop l
  have y : row b 1=r.loop := congrArg loop t
  have z : col b 1=col b 0 := ContinuousMap.ext fun p => (mix s r p).returns
  have v := h.square b
  rw [x,y,z,add_comm (u (col b 0))] at v
  exact add_right_cancel v

theorem small (a : Fin n → ℂ) (p : Injective a) (i : Fin n) {U : Set ℂ} (h : U∈𝓝 (a i)) :
    ∃ r : Radius a i, In (cut a U) r.loop := by
  obtain ⟨d,hd,b⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨r,u⟩ := radius a p i hd
  refine ⟨r,fun t => b ?_⟩
  change dist (r.point t) (a i)<d
  rw [r.distance]
  exact u

end Radius


end SharpPeriods.PuncturePeriods
