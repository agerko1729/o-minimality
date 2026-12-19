module

public import PeriodDescent.Nilpotence

@[expose] public section

/-!
# Commuting étale lifts
-/

namespace SharpPeriods.Gauss

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Prime derivatives on smooth étale coordinate rings
-/

section Jac

open SharpPeriods.Lattice Arithmetic Descent Function Matrix MvPolynomial

variable (C R : Type*) [CommRing C] [CommRing R]

/-- Localized affine coordinates. The entries of the selected
polynomial list include parameters and defining equations. No
reducedness of the residual scheme is required. -/
structure Coordinates where
  m : ℕ
  poly : MvPolynomial (Fin m) C →+* R
  chart : Fin m → MvPolynomial (Fin m) C
  unit : IsUnit (Arithmetic.jacobian poly chart).det
  generates : ∀ T : Subring R, (∀ a, poly a ∈ T) → (∀ a ∈ T, ∀ b, a*b = 1 → b ∈ T) → T = ⊤

namespace Coordinates

variable {C R} (A : Coordinates C R)

/-- The horizontal coordinate lifts have constant speed on
the base and preserve the fiber parameters. -/
structure Ordinary (D : RingDerivative R) : Prop where
  constants : ∀ a, D.op (A.poly (MvPolynomial.C a)) = 0
  second : ∀ i, D.op (D.op (A.poly (A.chart i))) = 0

theorem kills {S : Type*} [CommRing S] (f : R →+* S) (U : RingDerivative S)
    (hc : ∀ a, U.op (f (A.poly (MvPolynomial.C a))) = 0)
    (hq : ∀ i, U.op (f (A.poly (A.chart i))) = 0) (x : R) : U.op (f x) = 0 := by
  let g := f.comp A.poly
  let J := Arithmetic.jacobian A.poly A.chart
  let v := fun j => U.op (g (X j))
  have hj : J.map f *ᵥ v = 0 := funext fun i => (U.chain g hc (A.chart i)).symm.trans (hq i)
  have he := congrArg (fun w => (J⁻¹).map f *ᵥ w) hj
  rw [mulVec_mulVec,← Matrix.map_mul,nonsing_inv_mul J A.unit,Matrix.map_one _ (map_zero _) (map_one _),
    one_mulVec,mulVec_zero] at he
  let L := U.fixed.comap f
  have hh : L = ⊤ := by
    refine A.generates L (fun q => eval_inside A.poly L hc (congrFun he) q) ?_
    intro a ha b hb
    exact U.fixed_inv ha (by rw [← map_mul,hb,map_one])
  change x ∈ L
  rw [hh]
  exact Subring.mem_top x

variable {A} {D : RingDerivative R} (h : A.Ordinary D) {p : ℕ} (hp : p.Prime)

include h hp in
theorem Ordinary.prime (x : R) : (D.modPrime p).op^[p] (residue R p x) = 0 := by
  let B := D.modPrime p
  let U := primeDiff B hp (cast_zero R p)
  let f := residue R p
  have ht (a : R) (ha : D.op (D.op a) = 0) : U.op (f a) = 0 := by
    have ha' : B.op^[2] (f a) = 0 := by
      change B.op (B.op (f a)) = 0
      rw [D.modPrime_map,D.modPrime_map,ha,map_zero]
    rw [primeDiff_eq]
    conv_lhs => enter [2]; rw [← Nat.sub_add_cancel hp.two_le]
    rw [iterate_add_apply,ha']
    exact iterate_fixed (map_zero _) _
  rw [← primeDiff_eq B hp (cast_zero R p)]
  exact A.kills f U (fun a => ht _ (by rw [h.constants,map_zero])) (fun i => ht _ (h.second i)) x

include h hp in
theorem Ordinary.divisible (x : R) : ∃ y : R, D.op^[p] x = p • y := by
  have ht (k : ℕ) : (D.modPrime p).op^[k] (residue R p x) = residue R p (D.op^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply',ih,D.modPrime_map,iterate_succ_apply']
  obtain ⟨y,hy⟩ := (residue_zero R p _).mp ((ht p).symm.trans (h.prime hp x))
  exact ⟨y,hy.trans (nsmul_eq_mul ..).symm⟩

end Coordinates

end Jac

/-!
## Coordinate derivatives in a polynomial quotient
-/

section LiftCoord

open SharpPeriods.Lattice Arithmetic Descent Function Matrix MvPolynomial

variable {C R : Type*} [CommRing C] [CommRing R] (A : Coordinates C R)

namespace Coordinates

/-- A standard smooth affine presentation. Inverses can be
among the variables, with their defining equations included. -/
structure Smooth (s : Set (Fin A.m)) : Prop where
  onto : Function.Surjective A.poly
  kernel : RingHom.ker A.poly = Ideal.span (A.chart '' s)

def speed (u : Fin A.m → R) := (Arithmetic.jacobian A.poly A.chart)⁻¹ *ᵥ u

def total (u : Fin A.m → R) (q : MvPolynomial (Fin A.m) C) := ∑ j, A.poly (pderiv j q) * A.speed u j

variable (u : Fin A.m → R)

theorem total_add (a b) : A.total u (a+b) = A.total u a + A.total u b := by
  simp only [total,map_add,add_mul,Finset.sum_add_distrib]

theorem total_mul (a b) : A.total u (a*b) = A.total u a * A.poly b + A.poly a * A.total u b := by
  simp only [total,pderiv_mul,map_add,map_mul,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem total_chart (i : Fin A.m) : A.total u (A.chart i) = u i := by
  have he : Arithmetic.jacobian A.poly A.chart *ᵥ A.speed u = u := by
    rw [speed,mulVec_mulVec,mul_nonsing_inv _ A.unit,one_mulVec]
  exact congrFun he i

def null : Ideal (MvPolynomial (Fin A.m) C) where
  carrier := {q | A.poly q = 0 ∧ A.total u q = 0}
  add_mem' ha hb := ⟨by rw [map_add,ha.1,hb.1,add_zero],by rw [total_add,ha.2,hb.2,add_zero]⟩
  zero_mem' := ⟨map_zero _,by simp [total]⟩
  smul_mem' _ _ hx := ⟨by rw [smul_eq_mul,map_mul,hx.1,mul_zero],by rw [smul_eq_mul,total_mul,hx.1,hx.2,mul_zero,mul_zero,add_zero]⟩

variable {A u} {s : Set (Fin A.m)} (h : A.Smooth s) (hu : ∀ i ∈ s, u i = 0)

include h hu in
theorem Smooth.null_ker : RingHom.ker A.poly ≤ A.null u := by
  rw [h.kernel]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i,hi,rfl⟩
  have hf : A.chart i ∈ RingHom.ker A.poly := h.kernel.symm ▸ Ideal.subset_span ⟨i,hi,rfl⟩
  exact ⟨hf,(A.total_chart u i).trans (hu i hi)⟩

def Smooth.value (h : A.Smooth s) (u : Fin A.m → R) (x : R) := A.total u (h.onto x).choose

include hu in
theorem Smooth.value_map (q : MvPolynomial (Fin A.m) C) : h.value u (A.poly q) = A.total u q := by
  let p := (h.onto (A.poly q)).choose
  have he : A.poly (p-q) = 0 := by rw [map_sub,(h.onto _).choose_spec,sub_self]
  have ht := (h.null_ker hu he).2
  simp only [total,map_sub,sub_mul,Finset.sum_sub_distrib,sub_eq_zero] at ht
  exact ht

def Smooth.derivation : RingDerivative R where
  op :=
    { toFun := h.value u
      map_zero' := by rw [← A.poly.map_zero,h.value_map hu]; simp [total]
      map_add' a b := by
        obtain ⟨p,rfl⟩ := h.onto a
        obtain ⟨q,rfl⟩ := h.onto b
        rw [← map_add,h.value_map hu,h.value_map hu,h.value_map hu,total_add] }
  product a b := by
    obtain ⟨p,rfl⟩ := h.onto a
    obtain ⟨q,rfl⟩ := h.onto b
    change h.value u _ = h.value u _ * _ + _ * h.value u _
    rw [← map_mul,h.value_map hu,h.value_map hu,h.value_map hu,total_mul]

theorem Smooth.deriv_poly (x : MvPolynomial (Fin A.m) C) : (h.derivation hu).op (A.poly x) = A.total u x :=
  h.value_map hu x

theorem Smooth.deriv_chart (i : Fin A.m) : (h.derivation hu).op (A.poly (A.chart i)) = u i :=
  (h.deriv_poly hu _).trans (A.total_chart u i)

theorem Smooth.deriv_const (x : C) : (h.derivation hu).op (A.poly (MvPolynomial.C x)) = 0 := by
  rw [h.deriv_poly hu]
  simp [total]

end Coordinates

end LiftCoord

/-!
## Commuting étale lifts
-/

section Derive

open SharpPeriods.Lattice Arithmetic Descent Function Matrix MvPolynomial

variable {C R : Type*} [CommRing C] [CommRing R] (P Q : RingDerivative R)

def bracket : RingDerivative R where
  op := P.op.comp Q.op - Q.op.comp P.op
  product a b := by
    change P.op (Q.op (a*b)) - Q.op (P.op (a*b)) =
      (P.op (Q.op a) - Q.op (P.op a))*b + a*(P.op (Q.op b) - Q.op (P.op b))
    simp only [P.product,Q.product,map_add]
    ring

namespace Coordinates

variable {A : Coordinates C R}

theorem commute (hP : A.Ordinary P) (hQ : A.Ordinary Q)
    (he : ∀ i, P.op (Q.op (A.poly (A.chart i))) = Q.op (P.op (A.poly (A.chart i)))) :
    Function.Commute P.op Q.op := by
  intro x
  apply sub_eq_zero.mp
  refine A.kills (RingHom.id R) (bracket P Q) (fun c => ?_) (fun i => sub_eq_zero.mpr (he i)) x
  change P.op (Q.op _) - Q.op (P.op _) = 0
  simp only [RingHom.id_apply,hP.constants,hQ.constants,map_zero,sub_zero]

namespace Smooth

variable {s : Set (Fin A.m)} (h : A.Smooth s) (i : ↥(sᶜ))

def lift : RingDerivative R :=
  h.derivation (u := Pi.single i.val 1) (by
    intro j hj
    have he : j ≠ i.val := fun h => i.2 (h ▸ hj)
    simp [he])

theorem on_const (a : C) : (h.lift i).op (A.poly (MvPolynomial.C a)) = 0 := h.deriv_const _ a

theorem on_param (j : Fin A.m) : (h.lift i).op (A.poly (A.chart j)) = if j = i.val then 1 else 0 := by
  rw [lift,h.deriv_chart,Pi.single_apply]

theorem second (j : ↥(sᶜ)) (k : Fin A.m) : (h.lift i).op ((h.lift j).op (A.poly (A.chart k))) = 0 := by
  rw [on_param]
  split
  · exact (h.lift i).one
  · exact map_zero _

theorem ordinary : A.Ordinary (h.lift i) := ⟨h.on_const i,h.second i i⟩

theorem commutes (j : ↥(sᶜ)) : Function.Commute (h.lift i).op (h.lift j).op :=
  commute _ _ (h.ordinary i) (h.ordinary j) (fun k => (h.second i j k).trans (h.second j i k).symm)

theorem divisible {p : ℕ} (hp : p.Prime) (x : R) : ∃ y : R, (h.lift i).op^[p] x = p • y :=
  (h.ordinary i).divisible hp x

end Smooth
end Coordinates

end Derive

end
end SharpPeriods.Gauss
