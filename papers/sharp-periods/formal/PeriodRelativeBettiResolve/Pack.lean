module

public import PeriodRelativeBettiCone.Span
public import PeriodRelativeBettiLadder.Diagram

@[expose] public section

/-!
# Truncating the singular cone to a finite diagram
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open CategoryTheory Cycles.Chains

variable (N : ℕ) {D E : Object} (f : E.Hom D)

abbrev capped (D : Object) : Level N TopCat.{0} where
  X i := D.X (i+1)
  face i _ j := TopCat.ofHom (D.face (i+1) j)
  law i _ a b h := TopCat.ext (D.law (i+1) a b h)

abbrev fragment : Ladder N TopCat.{0} where
  ambient := capped N D
  marked := capped N E
  link i _ := TopCat.ofHom (f.app (i+1))
  square i _ j := TopCat.ext (fun x => (f.natural (i+1) j x).symm)

abbrev system := (fragment N f).system

def sectionAt : ∀ i : Column, f.cone.V →ₗ[ℂ] Chains ((fragment N f).atCol i)
  | .a i => (LinearMap.proj i).comp (LinearMap.fst ℂ _ _)
  | .b i => (LinearMap.proj i).comp (LinearMap.snd ℂ _ _)

def pack : f.cone.V →ₗ[ℂ] (system N f).Total :=
  LinearMap.pi fun n => LinearMap.pi fun i => (LinearMap.proj n).comp (sectionAt N f (slot N i))

theorem section_degree {k : ℤ} {x : f.cone.V} (hx : x ∈ f.cone.grade k) (i : Column) :
    sectionAt N f i x ∈ degree ((fragment N f).atCol i) (k-i.level) := by
  cases i with
  | a i => exact hx.1 i
  | b i =>
    rw [show k - ↑(Column.b i).level = k-1-i by simp only [Column.level];omega]
    exact hx.2 i

theorem pack_grade {k : ℕ} {x : f.cone.V} (hx : x ∈ f.cone.grade k) :
    pack N f x ∈ (system N f).grade k := by
  intro n i hi
  change n+(slot N i).level ≠ k at hi
  exact section_degree N f hx _ n (by omega)

theorem pack_zero {k : ℤ} (hk : k < N) {x : f.cone.V} (hx : x ∈ f.cone.grade k) (h : pack N f x = 0) :
    x = 0 := by
  have hu (i : Column) : sectionAt N f i x = 0 := by
    by_cases hi : i.index < N
    · have hh : sectionAt N f (slot N (node N i hi)) x = 0 :=
        funext fun j => congrFun (congrFun h j) (node N i hi)
      rwa [slot_node] at hh
    have hl : i.index ≤ i.level := by cases i <;> simp [Column.index,Column.level]
    exact (singular _).neg_zero (section_degree N f hx i) (by omega)
  exact Prod.ext (funext fun i => hu (.a i)) (funext fun i => hu (.b i))

end SharpPeriods.Hyperdescent.Pair
