module

public import PeriodPuncturePeriods.Halves

@[expose] public section

/-!
# Primitives on slit charts around an isolated pole
-/

noncomputable section

namespace SharpPeriods.PuncturePeriods

open Set Function unitInterval PathCocycles MarkedLine
open scoped Topology
set_option autoImplicit false

variable {n : ℕ} {a : Fin n → ℂ} {G : Type} [AddCommGroup G]

variable {i : Fin n} {D : Set ℂ} (hd : IsOpen D) (hc : Convex ℝ D)
  (he : ∀ j,a j∈D → j=i) {u : Arc (Line a) → G} (h : Closed u)
include he

theorem no_pole {Y : Set ℂ} (e : a i∉Y) : D∩Y ⊆ domain a := by
  rintro x ⟨hx,hx'⟩ j rfl
  exact e ((he j hx) ▸ hx')

include h hc

theorem slit_chart (f : Coord) {x : ℂ} (hx : x∈D) (e : x.re=(a i).re) (q : f (a i)<f x) :
    Exact (cut a (D∩slit (a i) f)) u := by
  apply star h ((hc hx).inter (slit_star f e q))
  exact no_pole he (by simp [slit])

include hd

theorem charts (hi : a i∈D) :
    Exact (cut a (D∩up (a i))) u ∧ Exact (cut a (D∩down (a i))) u := by
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp (hd.mem_nhds hi)
  let v := ((r/2:ℝ):ℂ)*Complex.I
  have hv : ‖v‖<r := by simp [v,abs_of_pos hr,hr]
  have p : a i+v∈D := b (by simpa [dist_eq_norm] using hv)
  have t : a i-v∈D := b (by simpa [dist_eq_norm] using hv)
  constructor
  · exact slit_chart hc he h Complex.imCLM p (by simp [v,Complex.mul_re]) (by simp [v,Complex.mul_im,hr])
  exact slit_chart hc he h (-Complex.imCLM) t (by simp [v,Complex.mul_re]) (by simp [v,Complex.mul_im,hr])


end SharpPeriods.PuncturePeriods
