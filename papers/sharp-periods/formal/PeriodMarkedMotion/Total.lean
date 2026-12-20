module

public import PeriodMarkedMotion.Configuration
public import PeriodMarkedLine.Forms

@[expose] public section

/-!
# Coordinates on pullbacks of a moving marked line
-/

noncomputable section

namespace SharpPeriods.MarkedMotion

open Set Function CategoryTheory Filter MarkedLine RelativeBetti
open scoped Topology
set_option autoImplicit false

variable {S : Type} [TopologicalSpace S] {n m : ℕ}

open PathCocycles (Arc dlog Logs)
variable {F : Family S n m} {T : TopPair.{0}}
structure Total (F : Family S n m) (T : TopPair.{0}) where
  base : C(T.right,S)
  coord : C(T.right,ℂ)
  inside : ∀ z,coord z∈domain (F.a (base z))
  boundary : ∀ p : T.left,∃ j,coord (T.hom p)=F.b (base (T.hom p)) j

namespace Total
variable (A : Total F T)

def hits (j : Fin (m+1)) := {p : T.left | A.coord (T.hom p)=F.b (A.base (T.hom p)) j}

theorem closed (j : Fin (m+1)) : IsClosed (A.hits j) :=
  isClosed_eq (A.coord.continuous.comp T.hom.hom.continuous)
    ((F.marks j).comp (A.base.continuous.comp T.hom.hom.continuous))

theorem clopen (j : Fin (m+1)) : IsClopen (A.hits j) := by
  have t : (A.hits j)ᶜ=⋃ k : {k : Fin (m+1) // k≠j}, A.hits k := by
    ext z
    rw [mem_compl_iff,mem_iUnion]
    constructor
    · intro e
      obtain ⟨k,hk⟩ := A.boundary z
      exact ⟨⟨k,fun h => e (h ▸ hk)⟩,hk⟩
    rintro ⟨k,hk⟩ h
    exact k.property ((F.distinct _).marks (hk.symm.trans h))
  exact ⟨A.closed j,isClosed_compl_iff.mp (by rw [t];exact isClosed_iUnion_of_finite fun k => A.closed k)⟩

theorem route (p : Arc T.left) : ∃ j,∀ t,p t∈A.hits j := by
  obtain ⟨j,hj⟩ := A.boundary (p 0)
  have e := ((A.clopen j).preimage p.continuous).eq_univ ⟨0,hj⟩
  exact ⟨j,fun t => Set.eq_univ_iff_forall.mp e t⟩

def indicator (j : Fin (m+1)) (x : T.right) : ℂ :=
  if A.coord x=F.b (A.base x) j then 1 else 0

theorem indicator_eq {x : T.right} {k : Fin (m+1)} (ha : A.coord x=F.b (A.base x) k)
    (j : Fin (m+1)) : A.indicator j x = if k=j then 1 else 0 := by
  simp only [indicator,ha,(F.distinct _).marks.eq_iff]

end Total


end SharpPeriods.MarkedMotion
