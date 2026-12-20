module

public import PeriodCoherent.Free
public import PeriodCoherent.Augmentation

@[expose] public section

/-! # Acyclic twists and global homogeneous sections. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureTwists
open Koszul Coherent
variable {ι A : Type} [LinearOrder ι] [Fintype ι] [CommRing A]
  {j : ℕ} (d : Fin j → ℤ) (c : ℤ)

variable (b : ∀a,d a-c < Fintype.card ι)
include b

omit [LinearOrder ι] in
theorem normal_zero {k : ℕ} {x : Row ι (Free ι A j)}
    (h : x ∈ (twist ι A d).numerators c k) (r : Normal k Finset.univ x) : x=0 := by
  funext S a
  apply MvPolynomial.eq_zero_iff.mpr
  intro u
  by_contra v
  have q (i) := r S a u v i (Finset.mem_univ _)
  have all : S=Finset.univ := Finset.eq_univ_iff_forall.mpr fun i => (q i).1
  have e := (mem_forms _ _).mp ((mem_twist d _ _).mp (h S (mem_univ S)) a) u v
  have t : u.degree + Fintype.card ι ≤ k*Fintype.card ι := by
    have f : (∑i,(u i + 1)) ≤ ∑_i : ι,k := Finset.sum_le_sum fun i _ => (q i).2
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
      Nat.cast_id,←Finsupp.degree_eq_sum,Nat.mul_comm] using f
  have a' := b a
  rw [weightAt,all,Finset.card_univ,←Nat.cast_mul] at e
  omega

theorem augmented (x : Cochains (Free ι A j) (vars ι A)) (a : x∈(twist ι A d).sections c)
    (e : boundary _ (vars ι A) x = 0) :
    ∃ y∈(twist ι A d).sections c,boundary _ (vars ι A) y = x := by
  let W := twist ι A d
  obtain ⟨k,v,hv,he,hclosed⟩ := W.lift_cycle c a e
  obtain ⟨u,hu,hr⟩ := normalize k d c hv hclosed Finset.univ
  have eq := normal_zero d c b ((W.numerators c k).sub_mem hv (differential_mem d c k hu)) hr
  refine ⟨_,W.decode_mem c hu,?_⟩
  rw [decode_commutes,←sub_eq_zero.mp eq,he]

theorem ordinary (x : (twist ι A d).OpenRow c) (e : (twist ι A d).cech c x=0) :
    ∃ y,∃z∈(twist ι A d).piece c,
      (twist ι A d).embed c (x - (twist ι A d).cech c y) = boundary _ (vars ι A) (Pieces.slot z) := by
  let W := twist ι A d
  have a : boundary _ (vars ι A) (W.embed c x) = 0 := by rw [←W.embed_boundary,e,map_zero]
  obtain ⟨y,hy,h⟩ := augmented d c b _ (W.embed_mem c x) a
  obtain ⟨z,hz,he⟩ := W.augment c hy
  refine ⟨W.drop c y hy,z,hz,?_⟩
  rw [map_sub,W.embed_boundary,he,map_sub,h]

theorem vanishes (d' : ∀a,c < d a) (x : (twist ι A d).OpenRow c)
    (e : (twist ι A d).cech c x=0) : ∃y,(twist ι A d).cech c y=x := by
  obtain ⟨y,z,hz,he⟩ := ordinary d c b x e
  have h : z=0 := by
    funext a
    apply MvPolynomial.eq_zero_iff.mpr
    intro u
    by_contra v
    have e := (mem_forms _ _).mp ((mem_twist d c z).mp hz a) u v
    have t := d' a
    omega
  rw [h,map_zero,map_zero] at he
  refine ⟨y,Eq.symm (sub_eq_zero.mp ?_)⟩
  exact (twist ι A d).embed_inj c (he.trans (map_zero _).symm)

end SharpPeriods.PureTwists
