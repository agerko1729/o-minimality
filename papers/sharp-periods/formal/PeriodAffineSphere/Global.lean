module

public import PeriodAffineSphere.Principal
public import PeriodHartshorne.ClassPairing

@[expose] public section

/-!
# A closed regular form determines an absolute cocycle
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

open Set DeRham
open scoped Classical

open Schemes

namespace Single

variable {K R : Type} [CommRing K] [Algebra ℂ K] [CommRing R] [Algebra K R] {n : ℕ}

abbrev absolute (K R : Type) [CommRing K] [CommRing R] [Algebra K R] := diagram (⊤ : Ideal R) K

theorem elsewhere {i : Cech.Index 1} (hi : i ≠ main) (u : (absolute K R).cochains.Space n i) : u = 0 := by
  change Completed K (ideal (⊤ : Ideal R) i) n at u
  have hr : relative i := by by_contra h; exact hi (principal i h)
  have hz := top_zero (ideal (⊤ : Ideal R) i) (ite_eq_left hr) u
  exact hz

def concrete (ω : Omega K R n) : (absolute K R).cochains.Cochain := fun k i =>
  if h : n = k then AdicCompletion.of (ideal (⊤ : Ideal R) i) (Omega K R k) (h ▸ ω) else 0

theorem concrete_eq (ω : Omega K R n) (i : Cech.Index 1) :
    concrete ω n i = AdicCompletion.of (ideal (⊤ : Ideal R) i) (Omega K R n) ω := by
  simp [concrete]
  rfl

theorem graded (ω : Omega K R n) : concrete ω ∈ (absolute K R).cochains.grade n := by
  intro j i hi
  by_cases he : i = main
  · rw [he,level] at hi
    simp [concrete,show n ≠ j by omega]
  exact elsewhere he _

theorem concrete_closed (ω : Omega K R n) (hω : d K R n ω = 0) : concrete ω ∈ (absolute K R).cochains.cycles n := by
  let D := (absolute K R).cochains
  refine ⟨graded ω,funext (fun j => funext (fun i => ?_))⟩
  change D.D (concrete ω) j i = 0
  by_cases hi : i = main
  swap
  · exact elsewhere hi _
  subst i
  by_cases hj : j = n+1
  swap
  · exact D.raises (graded ω) j main (by rw [level]; omega)
  subst j
  change D.V (concrete ω) _ _ + D.H (concrete ω) _ _ = 0
  have he : differentiate K (ideal (⊤ : Ideal R) main) n (concrete ω n main) = 0 := by
    rw [concrete_eq]
    refine Adic.ext (fun r => ⟨_,d_lift (Adic.of _ (r+1) ω),?_⟩)
    rw [hω]
    exact Adic.zero _ _
  rw [D.V_succ,D.H_apply]
  change D.next n main (concrete ω n main) = 0 at he
  rw [he,smul_zero,zero_add]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [D.edge_zero _ _ _ (by rw [level]; omega),LinearMap.zero_apply]

def ofForm (ω : Omega K R n) (hω : d K R n ω = 0) : (absolute K R).cochains.Cohomology n :=
  (absolute K R).cochains.classOf n ⟨concrete ω,concrete_closed ω hω⟩

end Single
end SharpPeriods.AlgSphere
