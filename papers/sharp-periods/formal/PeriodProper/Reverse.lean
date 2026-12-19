module

public import PeriodProper.Forms
public import PeriodSpread.Transition

@[expose] public section

/-!
# Recovering invertible coframe matrices on overlaps
-/

namespace SharpPeriods.Proper

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Extending a derivation through a localization
-/

section Extend

open SharpPeriods.Lattice

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (q : R)

structure Localized : Prop where
  unit : IsUnit (f q)
  lift : Lifts f q
  kill : Kills f q

theorem Localized.away (h : Localized f q) : letI := f.toAlgebra; IsLocalization.Away q S := by
  let : Algebra R S := f.toAlgebra
  refine IsLocalization.Away.mk q h.unit (fun x => ?_) fun a b he => ?_
  · obtain ⟨n,z,hz⟩ := h.lift x
    exact ⟨n,z,(mul_comm ..).trans hz.symm⟩
  · obtain ⟨n,hn⟩ := h.kill (a-b) (by change f a = f b at he; rw [map_sub,he,sub_self])
    exact ⟨n,sub_eq_zero.mp ((mul_sub ..).symm.trans hn)⟩

def jet (D : RingDerivative R) : R →+* TrivSqZeroExt S S where
  toFun a := (f a,f (D.op a))
  map_one' := TrivSqZeroExt.ext (map_one f) (by change f (D.op 1) = 0; rw [D.one,map_zero])
  map_zero' := TrivSqZeroExt.ext (map_zero f) (by change f (D.op 0) = 0; rw [map_zero,map_zero])
  map_add' a b := TrivSqZeroExt.ext (map_add f a b) (by
    change f (D.op (a+b)) = f (D.op a) + f (D.op b)
    rw [map_add,map_add])
  map_mul' a b := TrivSqZeroExt.ext (map_mul f a b) (by
    change f (D.op (a*b)) = f a * f (D.op b) + f (D.op a) * f b
    rw [D.product,map_add,map_mul,map_mul,add_comm])

namespace Localized

variable {f q} (h : Localized f q)

include h in
theorem extends_derivative (D : RingDerivative R) :
    ∃ E : RingDerivative S, ∀ a, E.op (f a) = f (D.op a) := by
  let : Algebra R S := f.toAlgebra
  let : IsLocalization.Away q S := h.away f q
  have hu : IsUnit (jet f D q) := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h.unit
  let g := IsLocalization.Away.lift (S := S) q hu
  have he (a : R) : g (f a) = jet f D a := IsLocalization.Away.lift_eq q hu a
  let v := (TrivSqZeroExt.fstHom ℤ S S).toRingHom.comp g
  have hi : v = RingHom.id S := IsLocalization.ringHom_ext (Submonoid.powers q) (RingHom.ext fun x => by
    change (g (f x)).fst = f x
    rw [he]; rfl)
  have hv (x) : (g x).fst = x := DFunLike.congr_fun hi x
  let U : RingDerivative S :=
    { op := (TrivSqZeroExt.sndHom S S).toAddMonoidHom.comp g.toAddMonoidHom
      product a b := by
        change (g (a*b)).snd = (g a).snd * b + a * (g b).snd
        rw [map_mul,TrivSqZeroExt.snd_mul,hv,hv,add_comm]
        rfl }
  exact ⟨U,fun a => congrArg TrivSqZeroExt.snd (he a)⟩

include h in
theorem unique (U V : RingDerivative S) (he : ∀ a, U.op (f a) = V.op (f a)) (x : S) : U.op x = V.op x := by
  obtain ⟨n,y,hy⟩ := h.lift x
  apply (h.unit.pow n).mul_left_cancel
  have ht := he y
  rw [hy,U.product,V.product,← map_pow,he,map_pow] at ht
  exact add_left_cancel ht

end Localized

end Extend

/-!
## Logarithmic derivatives in both directions
-/

section Back

open SharpPeriods.Lattice Spread
open scoped Classical

variable {K R S I : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  (P : Smooth K R) (Q : Smooth K S) (f : R →ₐ[K] S)

/-- On an overlap each target boundary parameter is a unit times
a product of source boundary parameters. -/
def Backwards := ∀ j ∈ Q.logarithmic, IsLeftRegular (Q.x j) ∧
  Q.x j ∈ Submonoid.closure ({x : S | IsUnit x} ∪ range (fun i => f (P.weight i)))

theorem ordinary (h : Q.logarithmic = ∅) : Backwards P Q f := by
  simp [Backwards,h]

def logs (E : RingDerivative S) : Submonoid S where
  carrier := {x | x ∣ E.op x}
  one_mem' := one_dvd _
  mul_mem' hx hy := by
    change _ ∣ E.op (_ * _)
    rw [E.product]
    exact dvd_add (mul_dvd_mul_right hx _) (mul_dvd_mul_left _ hy)

def linear [Fintype I] (c : I → S) (E : I → RingDerivative S) : RingDerivative S :=
  let F := Cross.fromSource (RingHom.id S) c E
  ⟨F.op,F.product⟩

theorem expand (E : RingDerivative S) (c : Q.Index → S)
    (hc : ∀ a, E.op (algebraMap K S a) = 0) (hx : ∀ j, E.op (Q.x j) = Q.weight j * c j) (x : S) :
    E.op x = ∑ j, c j * (Q.vertical j).op x := by
  refine Q.unique (Cross.fromTarget (RingHom.id S) E)
    (Cross.fromSource (RingHom.id S) c Q.vertical) (fun a => ?_) (fun j => ?_) x
  · change E.op (algebraMap K S a) = ∑ j, c j * (Q.vertical j).op (algebraMap K S a)
    simp only [hc,Q.vertical_const,mul_zero,Finset.sum_const_zero]
  · change E.op (Q.x j) = ∑ k, c k * (Q.vertical k).op (Q.x j)
    simp [hx,Q.vertical_param,mul_comm]
variable {P Q f} (b : Backwards P Q f)

include b in
theorem Backwards.regular (j : Q.Index) : IsLeftRegular (Q.weight j) := by
  by_cases hj : j ∈ Q.logarithmic
  · rw [Smooth.weight,ite_eq_left hj]; exact (b j hj).1
  · rw [Smooth.weight,ite_eq_right hj]; exact isUnit_one.isRegular.left

include b in
theorem Backwards.divides (i : P.Index) (E : RingDerivative S)
    (he : ∀ a, E.op (f a) = f ((P.vertical i).op a)) (j : Q.Index) : Q.weight j ∣ E.op (Q.x j) := by
  by_cases hj : j ∈ Q.logarithmic
  · rw [Smooth.weight,ite_eq_left hj]
    have ht : Submonoid.closure ({x : S | IsUnit x} ∪ range (fun k => f (P.weight k))) ≤ logs E := by
      apply Submonoid.closure_le.mpr
      rintro x (hu | ⟨k,rfl⟩)
      · exact (show IsUnit x from hu).dvd
      change f (P.weight k) ∣ E.op (f (P.weight k))
      by_cases hk : k ∈ P.logarithmic
      · rw [Smooth.weight,ite_eq_left hk,he,P.vertical_param]
        split
        · rw [Smooth.weight,ite_eq_left hk]
        · rw [map_zero]; exact dvd_zero _
      · rw [Smooth.weight,ite_eq_right hk,map_one]; exact one_dvd _
    exact ht (b j hj).2
  · rw [Smooth.weight,ite_eq_right hj]; exact one_dvd _

end Back

/-!
## Recovering invertible coframe matrices on overlaps
-/

section Reversible

open SharpPeriods.Lattice Spread
open scoped Classical

variable {K R S H : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Fintype H]
  {P : Smooth K R} {Q : Smooth K S} {f : R →ₐ[K] S} {D : Calculus K H} {q : R}

theorem reversible (g : P.Compatible Q D f) (b : Backwards P Q f) (h : Localized f.toRingHom q) :
    Reversible g.transition.rel := by
  choose E he using fun i => h.extends_derivative (P.vertical i)
  have hv (i : P.Index) (a : R) : (E i).op (f a) = f ((P.vertical i).op a) := he i a
  choose N hn using fun i j => b.divides i (E i) (hv i) j
  let M := g.transition.rel.matrix
  have hc (i : P.Index) (a : K) : (E i).op (algebraMap K S a) = 0 := by
    rw [← f.commutes,hv,P.vertical_const,map_zero]
  have hm (j : Q.Index) (i : P.Index) :
      (Q.vertical j).op (f (P.x i)) = f (P.weight i) * M j i := g.parameter (.inr j) i
  have hf (j : Q.Index) (x : S) : (Q.vertical j).op x = ∑ i, M j i * (E i).op x := by
    refine h.unique (Q.vertical j) (linear (M j) E) (fun a => ?_) x
    change (Q.vertical j).op (f a) = ∑ i, M j i * (E i).op (f a)
    simp only [hv]
    have ht := g.chain (.inr j) a
    rw [Fintype.sum_sum_type] at ht
    simp only [g.adapted.zero,zero_mul,Finset.sum_const_zero,zero_add] at ht
    exact ht
  refine ⟨N,fun i l => ?_,fun j k => ?_⟩
  · have ht := expand Q (E i) (N i) (hc i) (hn i) (f (P.x l))
    rw [hv,P.vertical_param] at ht
    simp only [hm,apply_ite f,map_zero] at ht
    apply g.regular l
    change f (P.weight l) * (∑ j, N i j * M j l) = _
    simp only [Finset.mul_sum,mul_ite,mul_one,mul_zero]
    rw [ht]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  · have ht := hf j (Q.x k)
    simp only [Q.vertical_param,hn] at ht
    apply b.regular k
    change Q.weight k * (∑ i, M j i * N i k) = _
    simp only [Finset.mul_sum,mul_ite,mul_one,mul_zero]
    rw [ht]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

end Reversible

end
end SharpPeriods.Proper
