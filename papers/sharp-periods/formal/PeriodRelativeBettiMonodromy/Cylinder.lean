module

public import PeriodRelativeBettiMonodromy.Loops

@[expose] public section

/-!
# Comparison of base points on a simply connected cyclic covering
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Monodromy

open scoped BigOperators

open CategoryTheory AlgebraicGeometry GeometricPeriods Function
open scoped Schemes Topology

variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
  (f : C(U,V)) {u v t : U} {x y z : V}

def Lifted (u v : U) (p : Path x y) : Prop := ∃ a : Path u v, ∀ i, p i = f (a i)

variable {f}

theorem Lifted.source {p : Path x y} (h : Lifted f u v p) : x = f u := by
  obtain ⟨a,ha⟩ := h
  simpa only [p.source,a.source] using ha 0

theorem Lifted.target {p : Path x y} (h : Lifted f u v p) : y = f v := by
  obtain ⟨a,ha⟩ := h
  simpa only [p.target,a.target] using ha 1

theorem Lifted.trans {p : Path x y} {q : Path y z} (h : Lifted f u v p) (k : Lifted f v t q) :
    Lifted f u t (p.trans q) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨a.trans b,fun i => ?_⟩
  rw [Path.trans_apply,Path.trans_apply]
  split
  · exact ha _
  exact hb _

theorem Lifted.symm {p : Path x y} (h : Lifted f u v p) : Lifted f v u p.symm := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a.symm,fun i => ha (unitInterval.symm i)⟩

theorem Lifted.homotopic [SimplyConnectedSpace U] {p q : Path x y}
    (h : Lifted f u v p) (k : Lifted f u v q) : p.Homotopic q := by
  have hx := h.source
  have hy := h.target
  subst x
  subst y
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  have e : p = a.map f.continuous := Path.ext (funext ha)
  have e' : q = b.map f.continuous := Path.ext (funext hb)
  rw [e,e']
  exact (SimplyConnectedSpace.paths_homotopic a b).map f

variable (d : C(U,U)) (period : ∀ t, f (d t) = f t)

include period in
theorem Lifted.shift {p : Path x y} (h : Lifted f u v p) : Lifted f (d u) (d v) p := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a.map d.continuous,fun i => (ha i).trans (period _).symm⟩

include period in
theorem Lifted.shifts {p : Path x y} (h : Lifted f u v p) (n : ℕ) :
    Lifted f (d^[n] u) (d^[n] v) p := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact ih.shift d period

variable (f) [SimplyConnectedSpace U]

theorem connector (hx : x = f u) (hy : y = f v) : ∃ p : Path x y, Lifted f u v p := by
  subst x
  subst y
  let a := PathConnectedSpace.somePath u v
  exact ⟨a.map f.continuous,a,fun _ => rfl⟩

include period in
theorem square {p : Path x x} {q : Path y y} {n : ℕ}
    (h : Lifted f u (d^[n] u) p) (k : Lifted f v (d^[n] v) q) :
    ∃ a : Path x y, (p.trans a).Homotopic (a.trans q) := by
  obtain ⟨a,ha⟩ := connector f h.source k.source
  exact ⟨a,(h.trans (ha.shifts d period n)).homotopic (ha.trans k)⟩

end SharpPeriods.RelativeBetti.Monodromy
