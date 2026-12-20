module

public import PeriodRelativeBettiStrata.Equations
public import PeriodRelativeBettiMotion.Polynomial

@[expose] public section

/-!
# Finite algebraic tests for the distinct root count of a polynomial
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Strata

open scoped BigOperators

open Set CategoryTheory MvPolynomial
open scoped Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]

private theorem many (p : Polynomial ℂ) (h : p ≠ 0) (n : ℕ) :
    n ≤ (Motion.roots p).card ↔ ∃ t : Fin n → ℂ, (∀ i, p.eval (t i) = 0) ∧ Function.Injective t := by
  constructor
  · intro hn
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := ↥(Motion.roots p)) (by simpa using hn)
    exact ⟨fun i => (f i).val,fun i => (Motion.mem_roots h _).mp (f i).2,Subtype.val_injective.comp f.injective⟩
  · rintro ⟨t,he,hi⟩
    have hb : Finset.univ.image t ⊆ Motion.roots p := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact (Motion.mem_roots h _).mpr (he i)
    simpa only [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin] using Finset.card_le_card hb

theorem chart_eval (p : Polynomial R) (x : Pt R) (n : ℕ) (t : Fin n → ℂ) (i : Fin n) :
    chart x t (p.eval₂ MvPolynomial.C (X i)) = (p.map x.toRingHom).eval (t i) := by
  have he := Polynomial.hom_eval₂ p MvPolynomial.C (chart x t).toRingHom (X i)
  have h : (chart x t).toRingHom.comp MvPolynomial.C = x.toRingHom := congrArg AlgHom.toRingHom (chart_base x t)
  rw [h,show (chart x t).toRingHom (X i) = t i from chart_X _ _ _] at he
  exact he.trans (Polynomial.eval_map _ _).symm

def distinctRoots (p : Polynomial R) (n : ℕ) (x : Pt R) :=
  ∃ t : Fin n → ℂ, (∀ i, (p.map x.toRingHom).eval (t i) = 0) ∧ Function.Injective t

variable [Algebra.FiniteType ℂ R]

theorem distinct_test (p : Polynomial R) (n : ℕ) : Decides (distinctRoots p n) := by
  let J := {z : Fin n × Fin n // z.1 ≠ z.2}
  let u (i : Fin n) : vars R n := p.eval₂ MvPolynomial.C (X i)
  let v (j : J) : vars R n := X j.val.1 - X j.val.2
  have he (x : Pt R) : distinctRoots p n x ↔ ∃ t : Fin n → ℂ,
      (∀ i, chart x t (u i) = 0) ∧ (∀ j, chart x t (v j) ≠ 0) := by
    unfold distinctRoots
    refine exists_congr fun t => and_congr (by simp only [u,chart_eval]) ?_
    simp only [v,map_sub,chart_X,sub_ne_zero]
    exact ⟨fun h j => h.ne j.2,fun h i j eq => by_contra fun hn => h ⟨(i,j),hn⟩ eq⟩
  obtain ⟨s,hs⟩ := equations u v
  exact ⟨s,fun x y eq => (propext (he x)).trans ((hs x y eq).trans (propext (he y)).symm)⟩

/-- Simultaneous tests cover all degree drops except the identically
zero specialization, which callers can discard separately. -/
theorem root_tests (p : Polynomial R) : ∃ T : Finset R, ∀ x y : Pt R,
    Same T x y → p.map x.toRingHom ≠ 0 → p.map y.toRingHom ≠ 0 →
      (Motion.roots (p.map x.toRingHom)).card = (Motion.roots (p.map y.toRingHom)).card := by
  obtain ⟨T,hT⟩ := Decides.join (Finset.Iic p.natDegree) _ (fun i _ => distinct_test p i)
  have hl (x y : Pt R) (h : Same T x y) (hx : p.map x.toRingHom ≠ 0) (hy : p.map y.toRingHom ≠ 0) :
      (Motion.roots (p.map x.toRingHom)).card ≤ (Motion.roots (p.map y.toRingHom)).card := by
    let n := (Motion.roots (p.map x.toRingHom)).card
    have hn : n ≤ p.natDegree := (Motion.roots_card _).trans Polynomial.natDegree_map_le
    have eq := hT x y h n (Finset.mem_Iic.mpr hn)
    exact (many _ hy n).mpr (Eq.mp eq ((many _ hx n).mp le_rfl))
  exact ⟨T,fun x y h hx hy => (hl x y h hx hy).antisymm (hl y x h.symm hy hx)⟩

end SharpPeriods.RelativeBetti.Strata
