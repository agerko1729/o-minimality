module

public import PeriodHypercover.Matching

@[expose] public section

/-!
# Naturality of matching spaces and lifting
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes

open Schemes FiniteSpace

namespace Hom

open Truncated

variable {N : ℕ} {D E : Truncated N} (a : Hom D E) {k n : ℕ} {hk : k ≤ N}


def toMatch (x : D.Match hk n) : E.Match hk n :=
  ⟨fun j u => x.val j u ≫ a.app _ ((Nat.le_of_lt_succ j.isLt).trans hk),
    fun hi hj u v => ((Boundary.point x).map a).agree hi hj u v⟩

theorem continuous_toMatch : Continuous (a.toMatch (hk := hk) (n := n)) :=
  Continuous.subtype_mk (continuous_pi fun j => continuous_pi fun u =>
    (continuous_along _).comp (continuous_entry (Nat.le_of_lt_succ j.isLt) u)) _

def Unchanged (k : ℕ) : Prop := ∀ i (hi : i ≤ N), i ≤ k → IsIso (a.app i hi)

def iso (h : a.Unchanged k) {i} (hi : i ≤ k) (hiN : i ≤ N) : D.X i ≅ E.X i :=
  @asIso _ _ _ _ _ (h i hiN hi)

def matching (h : a.Unchanged k) (hk : k ≤ N) (n : ℕ) : D.Match hk n ≃ₜ E.Match hk n := by
  let e {j} (hj : j ≤ k) := a.iso h hj (hj.trans hk)
  have w {i j} (hi : i ≤ k) (hj : j ≤ k) (u : Arrow i j) :
      E.map (hi.trans hk) (hj.trans hk) u ≫ (e hi).inv =
        (e hj).inv ≫ D.map (hi.trans hk) (hj.trans hk) u := by
    apply (cancel_epi (e hj).hom).mp
    rw [Iso.hom_inv_id_assoc,← Category.assoc]
    change (a.app _ _ ≫ _) ≫ _ = _
    rw [← a.natural,Category.assoc]
    exact congrArg (_ ≫ ·) (e hi).hom_inv_id |>.trans (Category.comp_id _)
  let t (x : E.Match hk n) : D.Match hk n := ⟨
    fun j u => x.val j u ≫ (e (Nat.le_of_lt_succ j.isLt)).inv,by
      intro i j hi hj u v
      change E.entry x.val hi (v.comp u) ≫ (e hi).inv = (E.entry x.val hj v ≫ (e hj).inv) ≫ _
      rw [x.property hi hj,along,Category.assoc,w hi hj,Category.assoc]⟩
  refine { toFun := a.toMatch
           invFun := t
           left_inv := ?_
           right_inv := ?_
           continuous_toFun := a.continuous_toMatch
           continuous_invFun := Continuous.subtype_mk (continuous_pi fun j =>
             continuous_pi fun u => (continuous_along _).comp
               (continuous_entry (Nat.le_of_lt_succ j.isLt) u)) _ }
  · intro x
    apply Subtype.ext
    funext j u
    let i := e (Nat.le_of_lt_succ j.isLt)
    change (x.val j u ≫ i.hom) ≫ i.inv = _
    simp
  · intro x
    apply Subtype.ext
    funext j u
    let i := e (Nat.le_of_lt_succ j.isLt)
    change (x.val j u ≫ i.inv) ≫ i.hom = _
    simp

theorem liftMatch (h : a.Unchanged k) : Lifts (a.toMatch (hk := hk) (n := n)) :=
  Lifts.section_ (a.matching h hk n).symm (a.matching h hk n).symm.continuous
    (a.matching h hk n).apply_symm_apply

theorem inherit (h : a.Unchanged k) (hk : k ≤ N) (hn : n ≤ N) (g : Lifts (D.faces hk hn)) :
    Lifts (E.faces hk hn) := by
  have e : a.toMatch ∘ D.faces hk hn = E.faces hk hn ∘ along (a.app n hn) := by
    funext p
    apply Subtype.ext
    funext j u
    change (p ≫ _) ≫ a.app _ _ = (p ≫ a.app _ _) ≫ _
    rw [Category.assoc,Category.assoc,a.natural]
  exact Lifts.of_comp (e ▸ (a.liftMatch h).comp g) (continuous_along _)

end Hom

end SharpPeriods.Hypercover
