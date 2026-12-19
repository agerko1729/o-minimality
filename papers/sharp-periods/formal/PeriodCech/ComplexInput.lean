module

public import PeriodCech.Algebraic
public import PeriodCech.ComplexGluing
public import PeriodCech.Constructible

@[expose] public section

/-!
# Period geometry of complex affine atlases
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Boxes Size Triangulating

namespace ComplexGluing

variable {a m : ℕ} (A : ComplexGluing a m)

/-- Bounds on the original complex equations, coordinate
fractions, relative loci and the real parameter guard. -/
structure Bounded (U : Set (Sphere.Space a)) (k N j : ℕ) : Prop where
  slots : Fits N j a
  count : Fits N j m
  degree : Fits N j k
  size : ∀ c, Fits N j (a+A.dim c)
  guard : Low N j (· ∈ U)
  domain : ∀ c, Constructible (A.domain c) (height N j)
  part : ∀ c, Constructible (A.part c) (height N j)
  param : ∀ c, (A.param c).Bounded (height N j)
  change : ∀ c d, (A.change c d).Bounded (height N j)

namespace Bounded

variable {A} {U : Set (Sphere.Space a)} {k N j : ℕ} (h : A.Bounded U k N j)

include h in
theorem real : A.real.Bounded U k N (j+1) := by
  have hd := fits_add (fits_height N j) (fits_height N j)
  have he : j ≤ j+1 := by omega
  refine ⟨fits_add h.slots h.slots,h.count.widen he,h.degree.widen he,?_,h.guard.widen he,
    fun c => Low.of_signs (h.domain c).real hd,?_,fun c => (h.param c).real hd,fun c d => (h.change c d).real hd⟩
  · intro c
    change Fits _ _ ((a+a)+(A.dim c+A.dim c))
    rw [add_add_add_comm]
    exact fits_add (h.size c) (h.size c)
  intro c
  rw [A.relative_image]
  exact Low.of_signs (h.part c).real hd

def geometry : Diagram.Geometry (A.real.data.family U).diagram k (height N (j+14)) := h.real.geometry

def presentation (Ω : Diagram.Charted.Forms (A.real.data.charts U).coords) (hb : Ω.Bounded k N j)
    (hr : ∀ t ∈ U, Ω.Regular t k) (hc : ∀ t ∈ U, Closed Ω t k) : Presentation (a+a) A.real.data.Space N (j+14) :=
  h.real.presentation Ω (hb.widen (by omega)) hr hc

end Bounded

end ComplexGluing
end SharpPeriods.Cech
