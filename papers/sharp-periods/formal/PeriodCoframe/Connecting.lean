module

public import PeriodCoframe.Filtration
public import PeriodMixed.Operations
public import PeriodMixed.Theorem
public import PeriodPoint.Reduction

@[expose] public section

/-!
# Geometric origin of the intrinsic Gauss–Manin operator
-/

namespace SharpPeriods.Coframe

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Transport of a flat connection across an isomorphism
-/

section Transport

open Descent SharpPeriods.Lattice

variable {K M N H : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {D : Calculus K H} (C : Connection D N) (F : M ≃ₗ[K] N)

def transport : Connection D M where
  op i := F.symm.toLinearMap.toAddMonoidHom.comp ((C.op i).comp F.toLinearMap.toAddMonoidHom)
  product i a x := by
    change F.symm (C.op i (F (a • x))) = D.diff i a • x + a • F.symm (C.op i (F x))
    rw [map_smul,C.product,map_add,map_smul,map_smul,F.symm_apply_apply]
  commute i j x := by
    change F.symm (C.op i (F (F.symm (C.op j (F x))))) = F.symm (C.op j (F (F.symm (C.op i (F x)))))
    rw [F.apply_symm_apply,F.apply_symm_apply,C.commute]

theorem transport_apply (i : H) (x : M) : F ((transport C F).op i x) = C.op i (F x) := F.apply_symm_apply _

theorem transport_origin {n : ℕ} {G : Calculus K (Fin n)} {Z : Connection G N} (h : Mixed.Origin Z) :
    Mixed.Origin (transport Z F) :=
  (Mixed.Hom.mk F.toLinearMap (transport_apply Z F)).subspace F.injective h

theorem equal {A B : Connection D M} (h : ∀ i x, A.op i x = B.op i x) : A = B := by
  have he : A.op = B.op := funext fun i => AddMonoidHom.ext (h i)
  cases A; cases B; cases he; rfl

end Transport

/-!
## An intrinsic formula for the Gauss–Manin operator
-/

section Canonical

open Descent SharpPeriods.Lattice
open scoped Classical
attribute [local instance] termsModule

variable {K L J H : Type} [Field K] [Field L] [Algebra K L] [Fintype J] [Fintype H] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] [∀ j, Algebra L (R j)] [∀ j, IsScalarTower K L (R j)]
  {T : Diagram L B R} (u : T.Complex) (p : H → L) {D : Calculus L H}

/-- The connecting map on algebraic de Rham cohomology.
Here K is the field of constants and p the differential parameters
in the base field L. Any absolute lift and decomposition may be used. -/
structure Connecting (C : Connection D u.groups.Cohomology) : Prop where
  lift : ∀ x : Terms L R, ∃ z : Terms K R, relativePart z = x
  decompose : ∀ w : Terms K R, T.Closed (relativePart w) → ∃ v : H → Terms K R, T.absolute.delta w = wedge p v
  rule : ∀ (w : Terms K R) (v : H → Terms K R), T.Closed (relativePart w) → T.absolute.delta w = wedge p v →
    ∀ i, T.Closed (relativePart (v i)) ∧
      C.op i (u.groups.quotient (relativePart w)) = u.groups.quotient (relativePart (v i))

variable {u p} {C A : Connection D u.groups.Cohomology}

theorem Connecting.unique (h : Connecting (K := K) u p C) (g : Connecting (K := K) u p A) : C = A := by
  refine equal fun i x => ?_
  obtain ⟨a,ha,rfl⟩ := u.groups.rep_exists x
  obtain ⟨w,rfl⟩ := h.lift a
  obtain ⟨v,hv⟩ := h.decompose w ha
  exact (h.rule w v ha hv i).2.trans (g.rule w v ha hv i).2.symm

namespace Ordinary

variable {S : Spread.Family L B R} (o : Ordinary S) (Q : Coordinates K L H) [CharZero L]

include o Q in
omit [∀ j, Algebra K (R j)] [∀ j, IsScalarTower K L (R j)] in
theorem complex : (algebraic S).Complex := (o.model Q.commuting).complex

def connection : Connection Q.calculus (o.complex Q).groups.Cohomology :=
  transport (S.connection Q.commuting) (o.model Q.commuting).cohomology

theorem rule (w : Terms K R) (v : H → Terms K R) (hc : (algebraic S).Closed (relativePart w))
    (he : (algebraic S).absolute.delta w = wedge Q.x v) (i : H) :
    (algebraic S).Closed (relativePart (v i)) ∧
    (o.connection Q).op i ((o.complex Q).groups.quotient (relativePart w)) =
      (o.complex Q).groups.quotient (relativePart (v i)) := by
  let U := o.model Q.commuting
  let V := o.absolute Q
  let g := S.absolute Q.commuting
  have hw := V.alternates w
  have h₀ : U.code (relativePart w) = Cartan.base (V.code w) := o.reduce Q w
  have h₁ : Cartan.one i ((S.data Q.commuting).differential (V.code w)) = U.code (relativePart (v i)) := by
    rw [← V.delta,he]
    exact o.component Q v i
  have hm : Cartan.base (V.code w) ∈ g.groups.closed := h₀ ▸ (U.closed _).mpr hc
  have hd : (algebraic S).Closed (relativePart (v i)) := (U.closed _).mp (by
    rw [← h₁,g.adapted.one_diff]
    exact g.groups.closed.sub_mem (g.lifts.closed i hm) (g.groups.le ⟨_,hw.one i,rfl⟩))
  refine ⟨hd,U.cohomology.injective ?_⟩
  change U.cohomology ((transport (S.connection Q.commuting) U.cohomology).op i _) = _
  rw [transport_apply,U.compare_class hc,U.compare_class hd,h₀,S.connecting Q.commuting hw hm i,h₁]

theorem connecting [CharZero K] : Connecting (K := K) (o.complex Q) Q.x (o.connection Q) :=
  ⟨o.lifts Q,o.decomposition Q,o.rule Q⟩

theorem existsUnique [CharZero K] :
    ∃! C : Connection Q.calculus (o.complex Q).groups.Cohomology, Connecting (K := K) (o.complex Q) Q.x C :=
  ⟨o.connection Q,o.connecting Q,fun _ h => h.unique (o.connecting Q)⟩

end Ordinary

end Canonical

/-!
## Differential systems represented by algebraic cocycles
-/

section Reductions

open Descent SharpPeriods.Lattice Matrix
open scoped Classical
attribute [local instance] termsModule

variable {K L J : Type} [Field K] [Field L] [Algebra K L] [Fintype J] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] [∀ j, Algebra L (R j)] [∀ j, IsScalarTower K L (R j)]
  (T : Diagram L B R) {n r : ℕ} (p : Fin n → L) (Y : Fin n → Matrix (Fin r) (Fin r) L)

/-- Only exterior powers of algebraic differentials, their pullbacks,
and the coordinates of the base occur in these reductions. -/
structure Reduction where
  lift : Fin r → Terms K R
  differential : Fin r → Fin n → Terms K R
  closed : ∀ j, T.Closed (relativePart (lift j))
  independent : ∀ a : Fin r → L, T.Exact (∑ j, a j • relativePart (lift j)) → a = 0
  decompose : ∀ j, T.absolute.delta (lift j) = wedge p (differential j)
  exact : ∀ i j, T.Exact (relativePart (differential j i) - ∑ k, Y i j k • relativePart (lift k))

variable {T p Y} {u : T.Complex} {D : Calculus L (Fin n)} {C : Connection D u.groups.Cohomology}
  (h : Connecting (K := K) u p C)

namespace Connecting

def sections (X : Reduction (K := K) T p Y) : Point.Sections C Y where
  z j := u.groups.quotient (relativePart (X.lift j))
  independent := Fintype.linearIndependent_iff.mpr fun a ha j => by
    have he : (∑ k, a k • relativePart (X.lift k)) ∈ u.groups.closed :=
      u.groups.closed.sum_mem fun k _ => u.groups.closed.smul_mem _ (X.closed k)
    have hf := (u.groups.class_zero he).mp (by simpa only [map_sum,map_smul] using ha)
    exact congrFun (X.independent a hf) j
  rule i j := by
    obtain ⟨hl,hr⟩ := h.rule _ _ (X.closed j) (X.decompose j) i
    have hg : (∑ k, Y i j k • relativePart (X.lift k)) ∈ u.groups.closed :=
      u.groups.closed.sum_mem fun k _ => u.groups.closed.smul_mem _ (X.closed k)
    have he := (u.groups.class_eq hl hg).mpr (X.exact i j)
    simp only [map_sum,map_smul] at he
    exact hr.trans he

def reduction (X : Point.Sections C Y) : Reduction (K := K) T p Y := by
  choose w hw using fun j => h.lift (u.groups.rep (X.z j))
  have hc (j : Fin r) : T.Closed (relativePart (w j)) := by rw [hw]; exact u.groups.rep_mem _
  have he (j : Fin r) : u.groups.quotient (relativePart (w j)) = X.z j := by rw [hw,u.groups.quotient_rep]
  choose v hv using fun j => h.decompose (w j) (hc j)
  refine ⟨w,v,hc,?_,hv,?_⟩
  · intro a ha
    have hg := (u.groups.class_zero (u.groups.le ha)).mpr ha
    simp only [map_sum,map_smul,he] at hg
    exact funext (Fintype.linearIndependent_iff.mp X.independent a hg)
  · intro i j
    obtain ⟨hl,hr⟩ := h.rule _ _ (hc j) (hv j) i
    have hg : (∑ k, Y i j k • relativePart (w k)) ∈ u.groups.closed :=
      u.groups.closed.sum_mem fun k _ => u.groups.closed.smul_mem _ (hc k)
    apply (u.groups.class_eq hl hg).mp
    rw [← hr,map_sum]
    simp only [map_smul,he,X.rule]

include h in
theorem iff_sections : Nonempty (Reduction (K := K) T p Y) ↔ Nonempty (Point.Sections C Y) :=
  ⟨fun x => ⟨h.sections x.some⟩,fun x => ⟨h.reduction x.some⟩⟩

include h in
theorem basis (F : Descent.Basis L u.groups.Cohomology r) :
    Nonempty (Reduction (K := K) T p (C.matrix F)) := ⟨h.reduction (Point.frame C F)⟩

end Connecting

end Reductions

/-!
## Geometric origin of the intrinsic Gauss–Manin operator
-/

section Origin

open Descent SharpPeriods.Lattice
open scoped Classical
attribute [local instance] termsModule

variable {K L J : Type} [Field K] [Field L] [CharZero K] [CharZero L] [Algebra K L] [Fintype J] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] [∀ j, Algebra L (R j)] [∀ j, IsScalarTower K L (R j)]
  {T : Spread.Family L B R} (o : Ordinary T) {n : ℕ} (Q : Coordinates K L (Fin n))

namespace Ordinary

omit [CharZero K] [∀ j, Algebra K (R j)] [∀ j, IsScalarTower K L (R j)] in
theorem origin (h : Mixed.Origin (T.connection Q.commuting)) : Mixed.Origin (o.connection Q) :=
  transport_origin (o.model Q.commuting).cohomology h

include o in
theorem any (h : Mixed.Origin (T.connection Q.commuting)) {u : (algebraic T).Complex}
    {C : Connection Q.calculus u.groups.Cohomology} (hc : Connecting (K := K) u Q.x C) : Mixed.Origin C := by
  rw [hc.unique (o.connecting Q)]
  exact o.origin Q h

end Ordinary

open AlgebraicChart Horizontal.Principal

variable {a r : ℕ} {A : Affine n a} (S : Point.Component A)

theorem coefficients_eq (c : ℂ) : algebraMap ℂ S.K c = algebraMap (FunctionField n) S.K (coefficients c) :=
  S.coordinates.constants c

def parameter := finite S.frame (coefficients_eq S) S.extension_rule

theorem parameter_rule : (parameter S).calculus = S.D := rfl

variable {V : J → Type} [∀ j, CommRing (V j)] [∀ j, Algebra ℂ (V j)] [∀ j, Algebra S.K (V j)]
  [∀ j, IsScalarTower ℂ S.K (V j)] {W : Spread.Family S.K B V} (s : Ordinary W)
  (P : Point.Equation A r)

include s in
theorem geometric (h : Mixed.Origin (W.connection S.commutes))
    (X : Reduction (K := ℂ) (algebraic W) (parameter S).x (P.atPoint S)) :
    Mixed.Geometric A P.localMatrix := by
  let : CharZero S.K := charZero_of_injective_algebraMap (algebraMap ℂ S.K).injective
  exact Mixed.sections P S _ (s.origin (parameter S) h) ((s.connecting (parameter S)).sections X)

include s in
theorem unrestricted (hA : General.Semialgebraic A) (h : Mixed.Origin (W.connection S.commutes))
    (X : Reduction (K := ℂ) (algebraic W) (parameter S).x (P.atPoint S)) : GraphsOn A P.localMatrix 1 :=
  ((geometric S s P h X).admissible hA).unrestricted

end Origin

end
end SharpPeriods.Coframe
