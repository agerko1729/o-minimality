module

public import PeriodCurveTest.Center
public import Mathlib.RingTheory.Nakayama

@[expose] public section

/-!
# First-order equations for the generators imply every relation by Nakayama's lemma
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open MvPolynomial

variable {k I : Type} [Field k]

/-- Equations $Y_i-c_i=t P_i(Y)/Q_i(Y)$ with invertible
denominators. They are used both in a curve local ring and
in the ring of convergent germs. -/
structure Remainder (k I : Type) [Field k] where
  center : I → k
  num : I → MvPolynomial I k
  den : I → MvPolynomial I k

namespace Remainder

variable (D : Remainder k I) {R S : Type} [CommRing R] [Algebra k R]

structure Solves (v : MvPolynomial I k →ₐ[k] R) (t : R) : Prop where
  unit : ∀ i, IsUnit (v (D.den i))
  eqn : ∀ i, (v (X i) - algebraMap k R (D.center i)) * v (D.den i) = t * v (D.num i)

theorem divide (p : MvPolynomial I k) :
    ∃ a b : MvPolynomial I k, ∀ (T : Type) [CommRing T] [Algebra k T]
      (v : MvPolynomial I k →ₐ[k] T) (t : T), D.Solves v t →
      IsUnit (v b) ∧ (v p - algebraMap k T (eval D.center p)) * v b = t * v a := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,1,fun T _ _ v _ _ => ?_⟩
    rw [map_zero,map_one,eval_C,← algebraMap_eq,v.commutes]
    exact ⟨isUnit_one,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,b,hp⟩ := hp
    obtain ⟨c,d,hq⟩ := hq
    refine ⟨a*d+c*b,b*d,fun T _ _ v t h => ?_⟩
    obtain ⟨hu,he⟩ := hp T v t h
    obtain ⟨hv,hf⟩ := hq T v t h
    simp only [map_add,map_mul]
    exact ⟨hu.mul hv,by linear_combination v d * he + v b * hf⟩
  | mul_X p i hp =>
    obtain ⟨a,b,hp⟩ := hp
    refine ⟨a*C (D.center i)*D.den i + p*D.num i*b,b*D.den i,fun T _ _ v t h => ?_⟩
    obtain ⟨hu,he⟩ := hp T v t h
    have hf := h.eqn i
    simp only [map_add,map_mul,eval_X,← algebraMap_eq,v.commutes]
    refine ⟨hu.mul (h.unit i),?_⟩
    linear_combination algebraMap k T (D.center i) * v (D.den i) * he + v p * v b * hf

variable [IsDomain R] [CommRing S] [Algebra k S] [Finite I]
  {v : MvPolynomial I k →ₐ[k] R} {t : R} {w : MvPolynomial I k →ₐ[k] S} {s : S}

theorem relations (hv : D.Solves v t) (hw : D.Solves w s) (ht : t ≠ 0)
    (hs : s ∈ (⊥ : Ideal S).jacobson) (h : ∀ p, v p = 0 → eval D.center p = 0) :
    ∀ p, v p = 0 → w p = 0 := by
  let J := RingHom.ker v.toRingHom
  let K := Ideal.map w.toRingHom J
  let H := Ideal.span {s}
  have hh : K ≤ H • K := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    change v p = 0 at hp
    obtain ⟨a,b,he⟩ := D.divide p
    rw [h p hp] at he
    obtain ⟨_,hv'⟩ := he R v t hv
    obtain ⟨hu,hw'⟩ := he S w s hw
    rw [hp,map_zero,sub_self,zero_mul,eq_comm,mul_eq_zero] at hv'
    rw [map_zero,sub_zero] at hw'
    have ha : w a ∈ K := Ideal.mem_map_of_mem w.toRingHom (hv'.resolve_left ht)
    have hb : w p * w b ∈ H • K := hw'.symm ▸ Submodule.smul_mem_smul (Ideal.mem_span_singleton_self s) ha
    change w p ∈ H • K
    obtain ⟨e,he⟩ := isUnit_iff_exists_inv.mp hu
    simpa only [mul_assoc,he,mul_one] using (H • K).mul_mem_right e hb
  have hf : K.FG := Ideal.FG.map (IsNoetherian.noetherian J) _
  have hk : K = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot H K hf hh
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hs))
  intro p hp
  exact (show w p ∈ (⊥ : Ideal S) from hk ▸ Ideal.mem_map_of_mem w.toRingHom hp)

end Remainder

end SharpPeriods.CurveTest
