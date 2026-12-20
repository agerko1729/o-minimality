module

public import PeriodMarkedScheme.Polynomial

@[expose] public section

/-!
# The scheme-theoretic boundary is exactly the union of the marked sections
-/

noncomputable section

namespace SharpPeriods.MarkedScheme

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)


def polynomial : P.Ring := ∏ j, (P.t-P.c (M.b j))

omit [Algebra ℂ B] in
theorem marked (j : Fin (m+1)) : M.eval P.t j=M.b j := by
  change P.at' (M.b j) (fun i => M.avoids i j) (P.lift Polynomial.X)=_
  rw [P.at_poly,Polynomial.eval_X]

omit [Algebra ℂ B] in
theorem vanishes : M.eval (polynomial M)=0 := by
  funext j
  change M.at' j (∏ k, (P.t-P.c (M.b k)))=0
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [map_sub,show M.at' j P.t=M.b j from marked M j,AlgHom.commutes]
  simp

def sectionPoint (x : Pt B) (j : Fin (m+1)) : Pt (Marks.Ring B m) :=
  specMap ((atPt x).comp (Pi.evalAlgHom ℂ _ j))

theorem mark_at (x : Pt B) (j : Fin (m+1)) (a : P.Ring) :
    atPt (Schemes.along (inclusion M) (sectionPoint x j)) a=atPt x (M.eval a j) := by
  rw [along,sectionPoint,spec];rfl

theorem boundary (u : Pt P.Ring) :
    u∈range (Schemes.along (inclusion M)) ↔ ∃ j,coord P u=atPt (base P u) (M.b j) := by
  constructor
  · intro h
    have e : atPt u (polynomial M)=0 := by
      obtain ⟨v,rfl⟩ := h
      rw [along]
      change atPt v (M.eval (polynomial M))=0
      rw [vanishes,map_zero]
    rw [polynomial,map_prod,Finset.prod_eq_zero_iff] at e
    obtain ⟨j,_,hj⟩ := e
    rw [map_sub,sub_eq_zero,← project] at hj
    exact ⟨j,hj⟩
  rintro ⟨j,hj⟩
  refine ⟨sectionPoint (base P u) j,unique P ?_ ?_⟩
  · apply (affineHomeo B).symm.injective
    apply AlgHom.ext
    intro a
    change atPt (base P _) a=atPt (base P u) a
    rw [project,mark_at,AlgHom.commutes]
    rfl
  rw [hj,coord,mark_at,marked]


end SharpPeriods.MarkedScheme
