module

public import PeriodAffineSphere.Variables
public import PeriodAffineSphere.Root
public import PeriodAffineSphere.Quadric

@[expose] public section

/-!
# Algebraic closedness of the weighted sphere form
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

open Set DeRham
open scoped Classical

open Sphere
variable {a n q : ℕ} (P : System a n q)

/-- The scalar multiple of the wedge of the differentials of
the squared coordinates, in the relative algebraic complex. -/
def omega : Omega (K a) P.CoverRing n := weight P • symbol (K a) (squares (y P))

theorem closed (hn : 0 < n) : d (K a) P.CoverRing n (omega P) = 0 := by
  rw [omega,d_term,← mem_kernel]
  let A := kernel (K a) (y P)
  have hs : ∀ i, Sum.elim (parameter P) (y P) i ∈ A := by
    rintro (i|i)
    · exact A.algebraMap_mem _
    · exact Fin.cases (initial _ _ (sphere P) hn) (successor (K a) (y P)) i
  have hd (j) : denominator P j ∈ A := by
    rw [denom_eq]
    exact polynomial (K a) A _ hs _
  apply polynomial (K a) A
  rintro (i|j)
  · exact hs i
  · exact root _ _ _ _ _ (hd j) (cover P j) _ Sphere.half
end SharpPeriods.AlgSphere
