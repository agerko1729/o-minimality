module

public import PeriodFormalSmooth.Factor
public import Mathlib.RingTheory.Smooth.Basic

@[expose] public section

/-!
# Contracting the kernel of a smooth presentation

Formal smoothness gives a section of the
first infinitesimal neighborhood. Lift the
resulting substitution to the polynomial
ring and iterate it.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.DeRham
open scoped Classical

namespace SharpPeriods.FormalSmooth

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B)

abbrev kernel := RingHom.ker f.toRingHom

structure Shrink where
  onto : Function.Surjective f
  map : A →ₐ[K] A
  fixed : f.comp map = f
  high : kernel f ≤ ((kernel f)^2).comap map

theorem exists_shrink {ι : Type} (p : MvPolynomial ι K →ₐ[K] B) (hp : Function.Surjective p)
    [Algebra.FormallySmooth K B] : Nonempty (Shrink p) := by
  obtain ⟨s,hs⟩ := (Algebra.FormallySmooth.iff_split_surjection p hp).mp inferInstance
  let q := Ideal.Quotient.mkₐ K ((kernel p)^2)
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective K _
  choose y hy using fun i : ι => hq (s (p (MvPolynomial.X i)))
  let g : MvPolynomial ι K →ₐ[K] MvPolynomial ι K := MvPolynomial.aeval y
  have he : q.comp g = s.comp p := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply,g,MvPolynomial.aeval_X,hy]
  refine ⟨⟨hp,g,?_,?_⟩⟩
  · have hi : p.kerSquareLift.comp q = p := AlgHom.ext p.kerSquareLift_mk
    exact (congrArg (fun a => a.comp g) hi.symm).trans (by rw [AlgHom.comp_assoc,he,← AlgHom.comp_assoc,hs])
  intro x hx
  change g x ∈ (kernel p)^2
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (g x) = 0
  exact (DFunLike.congr_fun he x).trans (by rw [AlgHom.comp_apply,show p x = 0 from hx,map_zero])

namespace Shrink

variable {f} (P : Shrink f) (r : ℕ) (J : Ideal B)

theorem fixes : f.comp (P.map ^ r) = f := by
  induction r with
  | zero => simp only [pow_zero]; rfl
  | succ r ih =>
    rw [pow_succ']
    change f.comp (P.map.comp (P.map ^ r)) = _
    rw [← AlgHom.comp_assoc,P.fixed,ih]

theorem gain : kernel f ^ (r+1) ≤ (kernel f ^ (r+2)).comap P.map := by
  rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
  refine (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr P.high) _).trans ?_
  rw [← pow_mul]
  exact Ideal.pow_le_pow_right (by omega)

theorem advance : kernel f ≤ (kernel f ^ (r+1)).comap (P.map ^ r) := by
  induction r with
  | zero => simp only [pow_zero,zero_add,pow_one]; exact le_rfl
  | succ r ih =>
    rw [pow_succ' P.map]
    intro x hx
    exact P.gain r (ih hx)

theorem along : J.comap f ≤ (J.comap f).comap (P.map ^ r) := by
  intro x hx
  change (f.comp (P.map ^ r)) x ∈ J
  rw [P.fixes]
  exact hx

theorem factors : Factor f (P.map ^ r) (J.comap f) r := by
  have h : kernel f ≤ J.comap f := by
    intro x hx
    change f x ∈ J
    rw [show f x = 0 from hx]
    exact J.zero_mem
  refine ⟨P.onto,fun x hx => ?_⟩
  change (P.map ^ r) x ∈ J.comap f ^ (r+1)
  exact Ideal.pow_right_mono h _ (P.advance r hx)

end Shrink
end SharpPeriods.FormalSmooth

end

/-!
## Iteration on the completed forms

The rth iterate of every element of the
kernel vanishes modulo the rth ideal power.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.DeRham
open scoped Classical

namespace SharpPeriods.FormalSmooth

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (J : Ideal B)

abbrev project (n : ℕ) := transfer (I := J.comap f) (J := J) f le_rfl n

namespace Shrink

variable {f} (P : Shrink f) {n : ℕ}

def act (r : ℕ) (x : Completed K (J.comap f) n) := transfer (P.map^r) (P.along r J) n x

variable {J} (x : Completed K (J.comap f) n)

theorem start : P.act J 0 x = x := by
  simp only [act,pow_zero]
  exact transfer_id x le_rfl

theorem single (h : J.comap f ≤ (J.comap f).comap P.map) :
    P.act J 1 x = transfer P.map h n x := by simp only [act,pow_one]

theorem iterate (r : ℕ) : P.act J (r+1) x = P.act J 1 (P.act J r x) := by
  have he : (P.map^1).comp (P.map^r) = P.map^(r+1) := by rw [pow_one,pow_succ']; rfl
  have hi : J.comap f ≤ (J.comap f).comap ((P.map^1).comp (P.map^r)) := he.symm ▸ P.along (r+1) J
  have hg := transfer_comp (P.map^r) (P.along r J) (P.map^1) (P.along 1 J) hi x
  simpa only [act,he] using hg

theorem closed (hx : differentiate K (J.comap f) n x = 0) (r : ℕ) :
    differentiate K (J.comap f) n (P.act J r x) = 0 := by rw [act,← commute,hx,map_zero]

theorem decay (hx : project f J n x = 0) (r : ℕ) : Adic.Vanishes (J.comap f) r (P.act J r x) :=
  (P.factors r J).completed (P.along r J) hx

theorem fixed_zero (hx : project f J n x = 0) (he : P.act J 1 x = x) : x = 0 := by
  have hu (i) : P.act J i x = x := by
    induction i with
    | zero => exact P.start _
    | succ i ih => rw [iterate,ih,he]
  exact Adic.eq_zero fun i => (hu i) ▸ P.decay x hx i

end Shrink

structure Contraction (P : Shrink f) where
  lower : ∀ n, Completed K (J.comap f) (n+1) →+ Completed K (J.comap f) n
  degree_zero : ∀ x, differentiate K (J.comap f) 0 x = 0 → P.act J 1 x = x
  primitive : ∀ n x, differentiate K (J.comap f) (n+1) x = 0 →
    differentiate K (J.comap f) n (lower n x) = x-P.act J 1 x
  kernel : ∀ n x, project f J n (lower n x) = 0
  continuous : ∀ n r x, Adic.Vanishes (J.comap f) r x → Adic.Vanishes (J.comap f) r (lower n x)

end SharpPeriods.FormalSmooth

end

/-!
## The kernel is acyclic

For a closed form in the kernel, integrate
the substitution homotopy on every iterate.
The partial sums stabilize at each order.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.DeRham
open scoped Classical

namespace SharpPeriods.FormalSmooth

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (J : Ideal B)

structure Acyclic : Prop where
  zero : ∀ x, project f J 0 x = 0 → differentiate K (J.comap f) 0 x = 0 → x = 0
  positive : ∀ n x, project f J (n+1) x = 0 → differentiate K (J.comap f) (n+1) x = 0 →
    ∃ y, project f J n y = 0 ∧ differentiate K (J.comap f) n y = x

namespace Contraction

variable {f J} {P : Shrink f} (C : Contraction f J P) {n : ℕ} (x : Completed K (J.comap f) (n+1))

def sums (r : ℕ) := ∑ i ∈ Finset.range r, C.lower n (P.act J i x)

theorem step (r : ℕ) : C.sums x (r+1) = C.sums x r + C.lower n (P.act J r x) := Finset.sum_range_succ _ _

theorem in_kernel (r : ℕ) : project f J n (C.sums x r) = 0 := by simp only [sums,map_sum,C.kernel,Finset.sum_const_zero]

theorem telescopes (h : differentiate K (J.comap f) (n+1) x = 0) (r : ℕ) :
    differentiate K (J.comap f) n (C.sums x r) = x - P.act J r x := by
  induction r with
  | zero => simp only [sums,Finset.range_zero,Finset.sum_empty,map_zero,P.start,sub_self]
  | succ r ih => rw [step,map_add,ih,C.primitive _ _ (P.closed x h r),← P.iterate,sub_add_sub_cancel]

theorem stable (h : project f J (n+1) x = 0) : Adic.Stable (C.sums x) := by
  intro r
  rw [Adic.agree_iff,step,add_sub_cancel_left]
  exact C.continuous _ _ _ (P.decay x h r)

include C in
theorem acyclic : Acyclic f J := by
  refine ⟨fun x hx hd => P.fixed_zero x hx (C.degree_zero x hd),fun n x hx hd => ?_⟩
  let h := C.stable x hx
  refine ⟨h.limit,?_,?_⟩
  · apply (Adic.morphism (f := f) (J := J) le_rfl n).limiting h
    intro r
    change Adic.Agree J r (project f J n (C.sums x r)) 0
    rw [in_kernel]
    rfl
  apply (Adic.differential (J.comap f) n).limiting h
  intro r
  change Adic.Agree (J.comap f) r (differentiate K (J.comap f) n (C.sums x (r+1))) x
  rw [telescopes _ _ hd,Adic.Agree,map_sub]
  have hz := (P.decay x hx (r+1)).lower (Nat.le_succ r)
  rw [show AdicCompletion.eval _ _ r (P.act J (r+1) x) = 0 from hz,sub_zero]

end Contraction
end SharpPeriods.FormalSmooth