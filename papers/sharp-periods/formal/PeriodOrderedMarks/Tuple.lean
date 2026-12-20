module

public import PeriodOrderedMarks.Locus

@[expose] public section

/-!
# The finite étale scheme of ordered tuples of a fiber
-/

noncomputable section

namespace SharpPeriods.OrderedMarks

open Set Function CategoryTheory AlgebraicGeometry
open Schemes (Space Point along origin pull pr₁ pr₂ join)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {X S T Z : Space} {n : ℕ}

open IntrinsicFibers (condition)
variable (q : Z ⟶ S) [IsFinite q.left] [Etale q.left]
structure Tuple (n : ℕ) where
  T : Space
  g : T ⟶ S
  [finite : IsFinite g.left]
  [etale : Etale g.left]
  m : Fin n → (T ⟶ Z)
  first : ∀ j,m j ≫ q=g
  lifts : ∀ (x : Point S) (z : Fin n → Point Z), (∀ j,along q (z j)=x) →
    ∃ y,along g y=x ∧ ∀ j,along (m j) y=z j
attribute [instance] Tuple.etale Tuple.finite

def nil : Tuple q 0 where
  T := S
  g := 𝟙 S
  m j := j.elim0
  first j := j.elim0
  lifts x _ _ := ⟨x,Category.comp_id x,fun j => j.elim0⟩

variable {q}
namespace Tuple
variable (A : Tuple q n)
abbrev B := pull q A.g
abbrev r := pr₂ q A.g
instance fin : IsFinite A.r.left := inferInstanceAs (IsFinite (Limits.pullback.snd q.left A.g.left))
instance et : Etale A.r.left := inferInstanceAs (Etale (Limits.pullback.snd q.left A.g.left))

def succ : Tuple q (n+1) where
  T := A.B
  g := A.r ≫ A.g
  finite := inferInstanceAs (IsFinite (A.r.left ≫ A.g.left))
  etale := inferInstanceAs (Etale (A.r.left ≫ A.g.left))
  m := Fin.cons (pr₁ q A.g) (fun j => A.r ≫ A.m j)
  first := Fin.cases (condition q A.g) (fun j => (Category.assoc _ _ _).trans (congrArg _ (A.first j)))
  lifts x z h := by
    obtain ⟨y,s,v⟩ := A.lifts x (fun j => z j.succ) (fun j => h j.succ)
    let t := join q A.g (z 0) y ((h 0).trans s.symm)
    have a : t ≫ A.r=y := Schemes.join_snd _ _ _ _ _
    have b : t ≫ pr₁ q A.g=z 0 := Schemes.join_fst _ _ _ _ _
    refine ⟨t,(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A.g) a).trans s),Fin.cases b ?_⟩
    intro j
    change t ≫ A.r ≫ A.m j=z j.succ
    rw [←Category.assoc,a];exact v j
end Tuple

variable (q)
def all : (m : ℕ) → Tuple q m
  | 0 => nil q
  | k+1 => (all k).succ


end SharpPeriods.OrderedMarks
