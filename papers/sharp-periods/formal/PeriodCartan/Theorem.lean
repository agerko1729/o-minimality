module

public import PeriodCartan.Coherent
public import PeriodGauss.Theorem

@[expose] public section

/-!
# Differential modules from absolute forms
-/

namespace SharpPeriods.Cartan

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Detection of derivatives on an algebraic base
-/

section Elementary

open SharpPeriods.Lattice Descent Function Arithmetic

variable {C R : Type} [CommRing C] [CommRing R] (D : RingDerivative R)

/-- Ordinary coordinates or separable algebraic functions of
ordinary coordinates. This test can be made in characteristic
zero using the defining equations and a Jacobian inverse. -/
def OrdinaryTest := ∀ (S : Type) [CommRing S] (f : R →+* S) (E : RingDerivative S),
  (∀ t, D.op (D.op t) = 0 → E.op (f t) = 0) → ∀ x, E.op (f x) = 0

theorem horizontal_of_coordinates (A : Gauss.Coordinates C R)
    (hc : ∀ (S : Type) [CommRing S] (f : R →+* S) (E : RingDerivative S),
      (∀ t, D.op (D.op t) = 0 → E.op (f t) = 0) → ∀ c, E.op (f (A.poly (MvPolynomial.C c))) = 0)
    (hp : ∀ i, D.op (D.op (A.poly (A.chart i))) = 0) : OrdinaryTest D :=
  fun _ _ f E h => A.kills f E (hc _ f E h) (fun i => h _ (hp i))

theorem horizontal_of_ordinary {A : Gauss.Coordinates C R} (h : A.Ordinary D) : OrdinaryTest D :=
  horizontal_of_coordinates D A (fun _ _ _ _ ht c => ht _ (by rw [h.constants c,map_zero])) h.second

variable {D} (h : OrdinaryTest D) {p : ℕ} (hp : p.Prime)

include h hp in
theorem OrdinaryTest.divisible (x : R) : ∃ y : R, D.op^[p] x = p • y := by
  let B := D.modPrime p
  let U := primeDiff B hp (cast_zero R p)
  let f := residue R p
  have ht (a : R) (k : ℕ) : B.op^[k] (f a) = f (D.op^[k] a) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply',iterate_succ_apply',ih,D.modPrime_map]
  have hz (t : R) (he : D.op (D.op t) = 0) : U.op (f t) = 0 := by
    rw [primeDiff_eq,ht]
    have he' : D.op^[2] t = 0 := he
    have hh : D.op^[p] t = 0 := by
      rw [← Nat.sub_add_cancel hp.two_le,iterate_add_apply,he']
      exact iterate_fixed (map_zero _) _
    rw [hh,map_zero]
  have hh := h _ f U hz x
  rw [primeDiff_eq,ht] at hh
  obtain ⟨y,hy⟩ := (residue_zero R p _).mp hh
  exact ⟨y,hy.trans (nsmul_eq_mul ..).symm⟩

namespace Data.Stable

variable {K J : Type} {I A : J → Type} [Field K] [∀ j, CommRing (A j)] [∀ j, Algebra K (A j)]
  [Fintype J] [∀ j, Fintype (I j)] {B : Index J} {n : ℕ}
  {T : Data B (total (Fin n) I) A} {F : Calculus K (Fin n)} (g : T.Absolute F)
  {U : Data.Lattice K A} (w : Stable U T)

def Regular := ∀ i j, OrdinaryTest (w.deriv i j)

theorem regular_of_ordinary (X : ∀ j, Gauss.Coordinates C (U.entry j)) (ho : w.Ordinary X) : w.Regular :=
  fun i j => horizontal_of_ordinary _ (ho i j)

theorem regular_divisible (hr : w.Regular) : g.lifts.Divisible U.scalar (U.space I) (fun _ _ => B.levels) := by
  let Z := w.charts g
  refine Eventually.of_forall fun p hp i x hx _ => ?_
  obtain ⟨y,rfl⟩ := Z.onto x hx
  obtain ⟨z,hz⟩ := (Z.diagonal i).divisible (fun j a => (hr i j.1).divisible hp a) y
  refine ⟨Z.represent z,Z.integral z,?_⟩
  rw [← Z.iterate,hz,map_nsmul,sub_self]
  exact g.groups.exact.zero_mem

end Data.Stable

end Elementary

/-!
## Subquotients of integral Gauss–Manin cohomology
-/

section Partial

open SharpPeriods.Lattice Descent Gauss

variable {K M N : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {n r : ℕ} {D : Calculus K (Fin n)} {C : Groups K M} {L : Lift C D} {S : Subring K} {Λ : Submodule S M}
  {B : Descent.Connection D N} (F : Descent.Basis K N r) (Q : Subquotient L.connection B)
  {m : ℕ → Fin n → ℕ}

/-- Only the class being differentiated has to have an integral
representative. The chosen model can depend on that class. -/
theorem quotient_bounded (h : L.Divisible S Λ m) (hs : Arithmetic.Generated S) (hf : (C.classes S Λ).FG)
    {v : C.Cohomology} (hv : v ∈ C.classes S Λ) (hq : v ∈ Q.source) : Bounded B F m (Q.map v) := by
  obtain ⟨x,hx,hc,rfl⟩ := (C.mem_classes S Λ v).mp hv
  let U := (C.classes S Λ).map (Q.map.restrictScalars S)
  obtain ⟨T,hT,ht⟩ := Gauss.coordinates S U F hs (hf.map _)
  refine ⟨T,hT,?_⟩
  filter_upwards [h] with p hp hp' i b
  obtain ⟨y,hy,he⟩ := hp hp' i x hx hc
  have h' := (L.closed i).iterate (p*m p i) hc
  have cy := Lift.Divisible.closed hp' h' he
  have hm := (C.class_eq h' (C.closed.toAddSubmonoid.nsmul_mem cy p)).mpr he
  have hy' : Q.map (C.quotient y) ∈ U := ⟨_,(C.mem_classes S Λ _).mpr ⟨y,hy,cy,rfl⟩,rfl⟩
  refine ⟨F (Q.map (C.quotient y)) b,ht _ hy' b,?_⟩
  rw [← Q.iterates hq,L.iterate hc,hm,map_nsmul,map_nsmul,map_nsmul,Pi.smul_apply,nsmul_eq_mul]

end Partial

/-!
## Integral models for geometric periods
-/

section Provenance

open SharpPeriods.Lattice Descent Horizontal.Principal

namespace Data.Absolute

variable {K J : Type} {I R : J → Type} [Field K] [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
  [Fintype J] [∀ j, Fintype (I j)] {B : Index J} {n : ℕ} {T : Data B (total (Fin n) I) R}
  {D : Calculus K (Fin n)} (h : T.Absolute D)

/-- A ring of definition with smooth horizontal coordinates and
finite coherent cohomology in each relative form degree. -/
structure Model where
  ring : Data.Lattice K R
  stable : Stable ring T
  generated : Arithmetic.Generated ring.scalar
  coherent : (stable.rel h.adapted).Coherent h.relative
  regular : stable.Regular

def Spread := ∀ x ∈ h.groups.closed, ∃ A : h.Model, x ∈ A.ring.space I

variable {N : Type} [AddCommGroup N] [Module K N] {V : Descent.Connection D N}
  (Q : Gauss.Subquotient h.connection V) {r : ℕ} (F : Descent.Basis K N r) [CharZero K]

include Q in
theorem Model.origin (A : h.Model) {C : Type} [CommRing C] (X : ∀ j, Gauss.Coordinates C (A.ring.entry j))
    (ho : A.stable.Ordinary X) (ht : Stable.Spans (U := A.ring) h.relative) : Gauss.Origin V :=
  ⟨_,inferInstance,inferInstance,h.groups,A.ring.scalar,A.ring.space I,h.lifts,
    (A.stable.rel h.adapted).finite h.relative A.generated A.coherent ht,⟨Q⟩,
    B.levels,Label I,(fun j => B.degree j.1),A.ring.Coefficient,inferInstance,C,
    inferInstance,(fun j => X j.1),A.stable.charts h,fun i j => ho i j.1⟩

theorem Model.finite (A : h.Model) : (h.groups.classes A.ring.scalar (A.ring.space I)).FG :=
  ((A.stable.rel h.adapted).columns h.relative).finite_classes A.generated
    (fun i => finite_sign _ _ (A.coherent i.val i.isLt))

include Q in
theorem Spread.arithmetic (ht : h.Spread) : V.Arithmetic F := by
  apply Gauss.arithmetic_basis (m := fun _ _ => B.levels)
  intro b
  obtain ⟨v,hv,he⟩ := Q.onto (vec F b)
  obtain ⟨x,hx,rfl⟩ := h.groups.rep_exists v
  obtain ⟨A,ha⟩ := ht x hx
  have hz := (h.groups.mem_classes A.ring.scalar (A.ring.space I) _).mpr ⟨x,ha,hx,rfl⟩
  rw [← he]
  exact quotient_bounded F Q (A.stable.regular_divisible h A.regular) A.generated (A.finite h) hz hv

end Data.Absolute

end Provenance

/-!
## Differential modules from absolute forms
-/

section Claim

open SharpPeriods.Lattice Descent Horizontal.Principal AlgebraicChart

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n a r d : ℕ}
  {D : Calculus K (Fin n)} (B : Descent.Connection D M)

/-- Differential subquotient of the de Rham cohomology of a
finite diagram in smooth or logarithmic local coordinates. -/
def Origin : Prop :=
  ∃ (J : Type) (_ : Fintype J) (I R : J → Type) (_ : ∀ j, Fintype (I j))
    (_ : ∀ j, CommRing (R j)) (_ : ∀ j, Algebra K (R j)) (N : Index J)
    (T : Data N (total (Fin n) I) R) (h : T.Absolute D), h.Spread ∧ Nonempty (Gauss.Subquotient h.connection B)

theorem Origin.arithmetic {B : Descent.Connection D M} (h : Origin B) [CharZero K] (F : Descent.Basis K M r) :
    B.Arithmetic F := by
  obtain ⟨_,_,_,_,_,_,_,_,_,p,hs,⟨Q⟩⟩ := h
  exact hs.arithmetic p Q F

def Geometric (A : Affine n a) (Y : LocalCoeffs n a r) : Prop :=
  ∃ (d : ℕ) (K M : Type) (_ : Field K) (_ : Algebra (FunctionField n) K)
    (_ : AddCommGroup M) (_ : Module K M) (_ : Module (FunctionField n) M)
    (_ : IsScalarTower (FunctionField n) K M) (D : Calculus K (Fin n)) (G : Generic D A)
    (_ : Descent.Basis (FunctionField n) K d) (B : Descent.Connection D M)
    (F : Descent.Basis K M r) (T : ∀ i, Entries G (B.matrix F i)), G.Generates ∧ Origin B ∧ actual T = Y

theorem Geometric.intrinsic {A : Affine n a} {Y : LocalCoeffs n a r} (h : Geometric A Y) : Intrinsic A Y := by
  obtain ⟨d,K,M,_,_,_,_,_,_,D,G,E,B,F,T,g,ha,rfl⟩ := h
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap (FunctionField n) K).injective
  exact ⟨d,K,M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,D,G,E,B,F,T,
    g,ha.arithmetic F,rfl⟩

structure Claims : Prop where
  arithmetic : ∀ (n r : ℕ) (K M : Type) [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    (D : Calculus K (Fin n)) (B : Descent.Connection D M) (F : Descent.Basis K M r), Origin B → B.Arithmetic F
  graph : ∀ n a r (A : Affine n a) (Y : LocalCoeffs n a r), Geometric A Y → Regular A Y ∧ PrincipalGraphs A Y

theorem verified : Claims where
  arithmetic _ _ _ _ _ _ _ _ _ _ F h := h.arithmetic F
  graph _ _ _ _ _ h := h.intrinsic.open_graph

end Claim

end
end SharpPeriods.Cartan
