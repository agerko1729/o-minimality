module

public import PeriodGeometry.PrimeChain
public import PeriodGeometry.PullPrime

@[expose] public section

/-!
# Transfer to ordinary coordinates in a second algebraic chart
-/

namespace SharpPeriods.ArithmeticOpen

open Set Function Filter Arithmetic

set_option autoImplicit false

noncomputable section

/-!
## The Frobenius chain rule for an ordinary target derivative
-/

section oChain

open Chain Finset
variable {R M T ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable [Fintype ι] (U : End M) (D : R → R)
  (hu : ∀ (a : R) (x : M), U (a • x) = D a • x + a • U x)
  (d : ι → T → T) (hd : ∀ i j, Function.Commute (d i) (d j))
  (a : ι → R) (H : T → M)
  (hc : ∀ z, U (H z) = ∑ i, a i • H (d i z))
  {p : ℕ} (hp : p.Prime) (hz : (p:R) = 0)

include hu hd hc hp hz in
theorem prime (ha : ∀ i, D^[p-1] (a i) = 0) :
    post (U^p) H = (∑ i, (pre (M := M) (a i) (d i))^p) H := by
  let y := fun j i => pre (M := M) (D^[i] (a j)) (d j)
  let S := ∑ i, y i 0
  let x := post U - S
  have hk : post U H = S H := by
    funext z
    simp only [S,LinearMap.sum_apply,Finset.sum_apply]
    exact hc z
  have hx : x H = 0 := sub_eq_zero.mpr hk
  have he : (x^p) H = 0 := by
    rw [← Nat.sub_add_cancel hp.pos,pow_succ,Module.End.mul_apply,hx,map_zero]
  have hh (i j k) : y i 0 * y j k = y j k * y i 0 := (pre_comm _ _ (hd i j)).eq
  have hy (j i) : x*y j i = y j i*x+y j (i+1) := by
    have hg : S*y j i = y j i*S := by simp only [S,sum_mul,mul_sum,hh _ j i]
    have ht : post U * y j i = y j i * post U + y j (i+1) := by
      ext f z
      change U (D^[i] (a j) • f (d j z)) = D^[i] (a j) • U (f (d j z)) + D^[i+1] (a j) • f (d j z)
      rw [hu,iterate_succ_apply',add_comm]
    unfold x
    rw [sub_mul,mul_sub,ht,hg,add_sub_right_comm]
  have ht := Perturbation.sum_formula hp (end_zero (M := T → M) hz) x y hy hh univ
  change (post U - S + S)^p = _ at ht
  have hq (i) : y i (p-1) = 0 := by
    rw [show y i (p-1) = pre (D^[p-1] (a i)) (d i) from rfl,ha]
    ext f z
    exact zero_smul R (f (d i z))
  simp only [sub_add_cancel,post_pow,hq,zero_add] at ht
  rw [ht,LinearMap.add_apply,he,zero_add]
  rfl

include hu hd hc hp hz in
theorem powers (ha : ∀ i, D^[p-1] (a i) = 0) (hb : ∀ i, D (a i ^ p) = 0) (k : ℕ) (z : T) :
    ((U^p)^(p^k)) (H z) = ∑ i, (a i)^(p*p^k) • H ((d i)^[p*p^k] z) := by
  let V := post (T := T) (U^p)
  let y := fun i => (pre (M := M) (a i) (d i))^p
  let W := ∑ i, y i
  have hv : V H = W H := prime U D hu d hd a H hc hp hz ha
  have hj (i) : Commute (post U) (y i) := by
    rw [show y i = _ from pre_pow _ _ _]
    apply LinearMap.ext
    intro f
    funext x
    change U ((a i)^p • f ((d i)^[p] x)) = (a i)^p • U (f ((d i)^[p] x))
    rw [hu,hb,zero_smul,zero_add]
  have hq (i) : V * y i = y i * V := by
    rw [show V = post (U^p) from rfl,← post_pow,((hj i).pow_left p).eq]
  have hw : Commute V W := by
    change V * W = W * V
    simp only [W,mul_sum,sum_mul,hq]
  have hm (l : ℕ) : (V^l) H = (W^l) H := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [pow_succ',Module.End.mul_apply,ih,← Module.End.mul_apply,(hw.pow_right l).eq,
        Module.End.mul_apply,hv,← Module.End.mul_apply,← pow_succ]
  have he := congrFun (hm (p^k)) z
  have hs (i j) : Commute (y i) (y j) := (pre_comm _ _ (hd i j)).pow_pow p p
  rw [show V = post _ from rfl,post_pow,show W = ∑ i, y i from rfl,
    Perturbation.sum_prime_pow hp (end_zero (M := T → M) hz) _ hs univ k] at he
  simp only [LinearMap.sum_apply,Finset.sum_apply,y,← pow_mul,pre_pow,← iterate_mul] at he
  rw [← pow_mul]
  exact he

end oChain

/-!
## Transfer to ordinary coordinates in a second algebraic chart
-/

section oPrime

open RowEquation
variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] {r : ℕ}
    (X : ι → RowEquation R r) (Y : RowEquation S r) (f : R →+* S) (a : ι → S)
    (hc : ∀ x, Y.op (send f x) = ∑ i, a i • send f ((X i).op x))
    (hd : ∀ i j, Function.Commute (X i).op (X j).op)
    {p : ℕ} (hp : p.Prime)

include hc hd hp in
theorem pull_kills (v : ι → S) (hv : ∀ i, a i = Y.E.op (v i))
    (he : ∀ i, (Y.E.modPrime p).op^[p] (residue S p (v i)) = 0) (hn : ∀ i, ∃ k, (X i).Kills p (p*k)) :
    ∃ m, Y.Kills p (p*m) := by
  choose k hk using hn
  let l := Finset.univ.sup k
  let Z := Y.reduced p
  let h := residue S p
  let g := h.comp f
  let W := send (r := r) g
  have hs (x) : Z.op (W x) = ∑ i, h (a i) • W ((X i).op x) := by
    change (Y.reduced p).op (send h (send f x)) = _
    rw [← (Y.reduction p).action,hc,map_sum]
    simp only [send_smul]
    rfl
  have hb (i) : Z.E.op^[p-1] (h (a i)) = 0 := by
    rw [hv,← Y.E.modPrime_map]
    exact (Function.iterate_succ_apply _ (p-1) _).symm.trans (by
      rw [Nat.succ_eq_add_one,Nat.sub_add_cancel hp.pos]
      exact he _)
  refine ⟨p^l,fun b => ?_⟩
  have hq := powers Z.op Z.E.op Z.leibniz (fun i => (X i).op) hd (fun i => h (a i)) W
    hs hp (cast_zero S p) hb (fun i => Z.E.prime_zero hp (cast_zero S p) (h (a i))) l (Pi.single b 1)
  rw [(Y.reduction p).powers,send_basis,← send_basis g,pow_mul]
  change ((Z.op^p)^(p^l)) (W (Pi.single b 1)) = 0
  rw [hq]
  apply Finset.sum_eq_zero
  intro i hi
  have he' : k i ≤ p^l := le_trans (Finset.le_sup hi) (Nat.lt_pow_self hp.one_lt).le
  have hv' := ((hk i).mono (Nat.mul_le_mul_left p he')).send f b
  rw [Module.End.pow_apply] at hv'
  rw [show W _ = 0 from hv',smul_zero]

end oPrime

end
end SharpPeriods.ArithmeticOpen
