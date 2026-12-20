module

public import PeriodPathHomology.Functional

@[expose] public section

/-!
# Detecting generators of integral homology by a universal period
-/

noncomputable section

namespace SharpPeriods.PathHomology

open Set Function CategoryTheory Opposite Convexity unitInterval
open Cycles.Transport (singularPair singularPairs)
open Cycles.Chains (Delta Simp)
open PathCocycles (Arc side param time)
open RelativeBetti
open scoped Simplicial
set_option autoImplicit false

variable (T : TopPair.{0}) (R : Type) [CommRing R]


theorem arc_zero (p : Arc T.left) : arc T R (T.hom.hom.comp p)=0 := by
  have a : (edges T).symm (T.hom.hom.comp p)∈range ((singularPair T).hom.app (op ⦋1⦌)) :=
    ⟨(TopCat.toSSetObjEquiv _ _).symm (p.comp time),rfl⟩
  rw [arc,Zero.spot,Relative.killed _ _ _ a]
  rfl

def preimage (Y : Submodule R (H T R)) : Submodule R (Chain T R 1) :=
  (Y.comap (cls T R)).map (Cycles T R).subtype

theorem preimage_iff (Y : Submodule R (H T R)) (v : Cycles T R) :
    v.val ∈ preimage T R Y ↔ cls T R v ∈ Y :=
  ⟨fun ⟨w,hw,e⟩ => (Subtype.ext e : w=v) ▸ hw,fun h => ⟨v,h,rfl⟩⟩

theorem contained (Y : Submodule R (H T R)) : (D T R 1).range ≤ preimage T R Y := by
  rw [← boundaries]
  rintro _ ⟨x,rfl⟩
  let z : Cycles T R := (Short T R).moduleCatToCycles x
  apply (preimage_iff T R Y z).mpr
  rw [(zero T R z).mpr ((boundaries T R).le ⟨x,rfl⟩)]
  exact Y.zero_mem

variable {J : Type} (a : J → Arc T.right) (h : ∀ i,Returns T (a i))

/-- The test uses arbitrary coefficients in an abelian group. It can
therefore detect integral torsion and nonsaturated subgroups. -/
def Detects : Prop :=
  ∀ (M : Type) [AddCommGroup M] (u : Arc T.right → M),Cocycle T u →
    (∀ i,u (a i)=0) → ∃ v,PathCocycles.Primitive u v ∧ ∀ x∈marked T,v x=0

theorem generate (d : Detects T a) : Submodule.span R (range fun i => path T R (a i) (h i))=⊤ := by
  let Y := Submodule.span R (range fun i => path T R (a i) (h i))
  let S := preimage T R Y
  let q := S.mkQ
  let u := fun p => q (arc T R p)
  have t : Cocycle T u := by
    refine ⟨(closed_iff _ _ _).mpr ?_,?_⟩
    · rw [show q.ker=S from S.ker_mkQ]
      exact contained T R Y
    exact fun p => (congrArg q (arc_zero T R p)).trans (map_zero q)
  have m (i : J) : u (a i)=0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ((preimage_iff T R Y (cycle T R _ (h i))).mpr
      (Submodule.subset_span (mem_range_self i)))
  obtain ⟨v,hv,z⟩ := d _ u t m
  have e := exact_zero T R t v hv z
  have k : integrate T R u=q := ext T R fun p => arc_eq T R u t.relative p
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := onto T R x
  apply (preimage_iff T R Y y).mp
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change q y.val=0
  rw [← k,← evaluate T R t,e,LinearMap.zero_apply]


end SharpPeriods.PathHomology
