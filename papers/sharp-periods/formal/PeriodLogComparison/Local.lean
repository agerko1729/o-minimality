module

public import PeriodCoframe.Inverse
public import PeriodLogComparison.Poles

@[expose] public section

/-!
# Logarithmic comparison on one affine open
-/

namespace SharpPeriods.LogComparison

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Lowering a pole by an exact form
-/

section Pole

open Cartan Spread SharpPeriods.Coframe
open scoped Classical

variable {K R : Type} [Field K] [CharZero K] [CommRing R] [Algebra K R] (P : Smooth K R)
  (i : P.Index) (v : List P.Index) (hi : i ∈ P.logarithmic)
  (z e : Form P.Index R)

def iterate (v : List P.Index) := twisted P.vertical (gradient P v)

def coefficient := inverseNat K R (order P i (i::v))

def primitive := coefficient P i v • ins i z

def numerator := coefficient P i v • (act ((plain P).vertical i) z - denominator P v • ins i e)

omit [CharZero K] in
theorem primitive_skew (h : Skew z) : Skew (primitive P i v z) :=
  (forms P.Index R).smul_mem _ (h.ins i)

omit [CharZero K] in
theorem numerator_skew (h : Skew z) (g : Skew e) : Skew (numerator P i v z e) :=
  (forms P.Index R).smul_mem _ ((forms P.Index R).sub_mem (h.act _) ((forms P.Index R).smul_mem _ (g.ins i)))

include hi in
theorem descend (he : iterate P (i::v) z = denominator P (i::v) • e) :
    z + iterate P (i::v) (primitive P i v z) = P.weight i • numerator P i v z e := by
  let q := gradient P (i::v)
  let c := coefficient P i v
  have hu : c * q i = 1 := (mul_comm ..).trans (nat_inverse K R _ (leading P i v hi))
  have hb (j : P.Index) : (P.vertical j).op c = 0 := P.vertical_const j _
  have hh := ins_twisted (D := P.vertical) q z i
  change ins i (iterate P (i::v) z) + twisted P.vertical q (ins i z) = _ at hh
  rw [he,map_smul,denominator_cons,contraction] at hh
  change z + twisted P.vertical q (c • ins i z) =
    P.weight i • c • (act ((plain P).vertical i) z - denominator P v • ins i e)
  have ht := eq_sub_of_add_eq' hh
  rw [twisted_smul _ _ _ hb,ht]
  simp only [smul_sub,smul_smul,hu,one_smul]
  rw [mul_comm c (P.weight i),← mul_assoc c,mul_comm c (P.weight i),mul_assoc]
  abel

end Pole

/-!
## Logarithmic comparison on one affine open
-/

section Local

open Cartan Spread SharpPeriods.Lattice
open scoped Classical

namespace Chart

variable {K R S H : Type} [Field K] [CharZero K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  [Fintype H] {P : Smooth K R} {Q : Smooth K S} {f : R →ₐ[K] S} (h : Chart P Q f)
  {D : Calculus K H} (d : Commuting D)

omit [CharZero K] [Fintype H] in
theorem scale (a : R) (z : Form P.Index R) : (h.rel D).pull (a • z) = f a • (h.rel D).pull z :=
  (h.rel D).pull_smul a z

include d in
omit [CharZero K] in
theorem twisted (v : List P.Index) {z : Form P.Index R} (hz : Skew z)
    {w : Form Q.Index S} (he : (h.rel D).pull z = f (denominator P v) • w) :
    (h.rel D).pull (iterate P v z) = f (denominator P v) • exterior Q.vertical w :=
  cleared (h.rel D) (h.closed D d) _ _ (funext (rate P v)) (h.invertible v) hz he

include d in
theorem step (v : List P.Index) {w : Form Q.Index S} {z e : Form P.Index R} (hz : Skew z) (he : Skew e)
    (hc : (h.rel D).pull z = f (denominator P v) • w)
    (h₀ : exterior Q.vertical w = (h.rel D).pull e) :
    ∃ x : Form P.Index R, ∃ y : Form Q.Index S, Skew x ∧ Skew y ∧ w + exterior Q.vertical y = (h.rel D).pull x := by
  induction v generalizing z w with
  | nil =>
    refine ⟨z,0,hz,(forms _ _).zero_mem,?_⟩
    simpa only [map_zero,add_zero,denominator,List.map_nil,List.prod_nil,map_one,one_smul] using hc.symm
  | cons i v ih =>
    by_cases hi : i ∈ P.logarithmic
    swap
    · rw [denominator_cons,Smooth.weight,ite_eq_right hi,one_mul] at hc
      exact ih hz hc h₀
    have hd : iterate P (i::v) z = denominator P (i::v) • e := by
      apply h.faithful D
      rw [h.twisted d _ hz hc,h₀,h.scale]
    let a := primitive P i v z
    let b := numerator P i v z e
    let m := denominator P (i::v)
    obtain ⟨t,ht⟩ := (h.invertible (i::v)).exists_right_inv
    let y := t • (h.rel D).pull a
    have ha : Skew a := primitive_skew _ _ _ _ hz
    have hy : Skew y := (forms _ _).smul_mem _ ((h.rel D).skew ha)
    have hb : (h.rel D).pull a = f m • y := by rw [show f m • y = (f m * t) • (h.rel D).pull a from smul_smul ..,ht,one_smul]
    have hg : (h.rel D).pull b = f (denominator P v) • (w + exterior Q.vertical y) := by
      apply cancel_unit (h.unit i)
      rw [← h.scale,smul_smul,← map_mul,← denominator_cons,smul_add,← hc,← h.twisted d _ ha hb,← map_add]
      exact congrArg _ (descend P i v hi z e hd).symm
    have hp : commute Q.vertical := fun i j => Q.commutes d (.inr i) (.inr j)
    have hh : exterior Q.vertical (w + exterior Q.vertical y) = (h.rel D).pull e := by rw [map_add,square hp,add_zero,h₀]
    obtain ⟨x,u,hx,hu,heq⟩ := ih (numerator_skew _ _ _ _ _ hz he) hg hh
    exact ⟨x,y+u,hx,(forms _ _).add_mem hy hu,by rw [map_add,← add_assoc,heq]⟩

include d in
theorem reduce {w : Form Q.Index S} {e : Form P.Index R} (hw : Skew w) (he : Skew e)
    (hc : exterior Q.vertical w = (h.rel D).pull e) :
    ∃ x : Form P.Index R, ∃ y : Form Q.Index S, Skew x ∧ Skew y ∧ w + exterior Q.vertical y = (h.rel D).pull x := by
  obtain ⟨v,z,hz,hh⟩ := h.clear D hw
  exact h.step d v hz he hh hc

end Chart

end Local

end
end SharpPeriods.LogComparison
