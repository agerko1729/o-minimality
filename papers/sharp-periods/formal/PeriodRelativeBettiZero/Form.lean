module

public import PeriodRelativeBettiZero.Path
public import PeriodRelativeBettiZero.Dot

@[expose] public section

/-!
# A canonical parallel positive integral form on geometric cohomology in degree zero
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Zero

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Module Hodge RationalHodge FiniteHodge
open scoped Schemes Classical ComplexOrder

variable (T : TopPair.{0})

theorem integral_value (a : Cohomology T 0) (h : a ∈ RelativeBetti.lattice T 0) (j : indices T) :
    a (generators T j) ∈ ZC := by
  rw [← inc_basis]
  exact h (integers T j)

variable {S : Schemes.Space} [Smooth S.hom] (P : GeometricPeriods.Pair S)

local instance enumeration (x : Schemes.Point S) : Fintype (indices (P.space.pair x)) :=
  let _ := finite_components P x
  Fintype.ofFinite _

def inner (x : Schemes.Point S) : Bil (P.space.V 0 x) := dot (generators (P.space.pair x))

theorem inner_flat {s t : Schemes.Point S} (γ : Path s t) (u : unitInterval) {x : Schemes.Point S}
    (hx : γ u = x) (v w : P.space.V 0 s) :
    inner P x (along P.space 0 P.stable γ u hx v) (along P.space 0 P.stable γ u hx w) = inner P s v w := by
  obtain ⟨g,hg⟩ := permutes_values P.space P.stable γ u hx
  exact invariant _ _ g _ hg v w

def form (h : P.degree = 0) : Form P := by
  obtain ⟨X,Y,p,i,k,hp⟩ := P
  change k = 0 at h
  subst k
  let P : GeometricPeriods.Pair S := ⟨X,Y,p,i,0,hp⟩
  refine ⟨inner P,fun x => ?_,fun γ a b => inner_flat P γ 1 γ.target a b⟩
  let _ := enumeration P x
  exact good (generators (P.space.pair x)) (P.lattice.full x) (integral_value _)

end SharpPeriods.RelativeBetti.Zero
