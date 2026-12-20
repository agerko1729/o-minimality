module

public import PeriodDeligneMorphism

@[expose] public section

/-! # Zariski-local constancy forced by joint generation and Hodge symmetry -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneDescentFlags
open CategoryTheory AlgebraicGeometry Filter AlgebraicBundle GeometricPeriods HodgeBundles
open MixedComparison (V)
open HodgeWeights (Flag)
open MixedFlags (read sections)
open scoped Schemes AlgebraicGeometry Topology
variable {S:Schemes.Space} [Smooth S.hom] {P Q:Pair S}
  (f:BoundaryProjection.Map P Q)

open DeligneStrata (Variation Structure F W)
open DeligneMorphism (Parallel)
open MixedFlags (rank)
variable {M:Structure P} {N:Structure Q}

abbrev joint (M:Structure P) (n p:ℤ) := W M n⊓F M p
theorem balance (n p:ℤ) (x:Schemes.Point S) :
    rank (joint M n p) x + rank (joint M n (n+1-p)) x + rank (W M (n-1)) x =
    rank (joint M (n-1) p) x + rank (joint M (n-1) (n+1-p)) x + rank (W M n) x := by
  have h := DeligneDimension.balance (M x) n p
  unfold KashiwaraNumbers.jump at h
  rw [inf_comm ((M x).F p),inf_comm ((M x).F p),inf_comm ((M x).F (n+1-p)),inf_comm ((M x).F (n+1-p))] at h
  change (rank (joint M n p) x:ℤ)-rank (joint M (n-1) p) x +
    ((rank (joint M n (n+1-p)) x:ℤ)-rank (joint M (n-1) (n+1-p)) x)=
    (rank (W M n) x:ℤ)-rank (W M (n-1)) x at h
  omega

variable {a:ℤ} (D:PerversePeriods.Realization P a)
  (u:∀n,Parallel (W M n)) (z:∀x,(M x).W (-1)=⊥)
  (v:∀n p,MixedFlags.Generated D.image (joint M n p))
include D u in
theorem weight (n:ℤ) : MixedFlags.Constant (W M n) := by
  obtain ⟨Y,hY,_⟩ := (HodgeWeights.correspondence D (W M n) (fun x =>
    (RationalHodge.rational_iff _ _).mp ((M x).rational n))).mp (u n)
  exact MixedFlags.locally_constant D.image _ ((HodgeFlags.criterion D.image _).mpr ⟨Y,hY⟩)

include D u z v in
theorem constant (n:ℤ) (p:ℤ) : MixedFlags.Constant (joint M n p) := by
  have b (j:ℤ) (hj:j≤ -1) (p:ℤ) : MixedFlags.Constant (joint M j p) := by
    have t (x:Schemes.Point S) : rank (joint M j p) x=0 := by
      have k : (M x).W j=⊥ := bot_unique (((M x).up hj).trans (z x).le)
      change Module.finrank ℂ ↥((M x).W j⊓(M x).F p)=0
      rw [k,bot_inf_eq,finrank_bot]
    exact fun x => Eventually.of_forall fun y => (t y).trans (t x).symm
  have r (j:ℤ) (w:∀p,MixedFlags.Constant (joint M (j-1) p)) (p:ℤ) : MixedFlags.Constant (joint M j p) := by
    intro x
    filter_upwards [MixedFlags.lower D.image _ (v j p) x,MixedFlags.lower D.image _ (v j (j+1-p)) x,
      w p x,w (j+1-p) x,weight D u (j-1) x,weight D u j x] with y t s a c d e
    have q := balance (M:=M) j p x
    have m := balance (M:=M) j p y
    omega
  cases n with
  | negSucc n => exact b _ (by omega) p
  | ofNat n =>
    induction n generalizing p with
    | zero => exact r (Int.ofNat 0) (b (Int.ofNat 0-1) (by decide)) p
    | succ n ih =>
      apply r (Int.ofNat n.succ)
      rw [show Int.ofNat n.succ-1=Int.ofNat n by change (↑(n+1):ℤ)-1=↑n;omega]
      exact ih

end SharpPeriods.DeligneDescentFlags


end

/-! ## Strict direct images of pointwise mixed Hodge structures -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneDescentFlags
open CategoryTheory AlgebraicGeometry Filter AlgebraicBundle GeometricPeriods HodgeBundles
open MixedComparison (V)
open HodgeWeights (Flag)
open MixedFlags (read sections)
open scoped Schemes AlgebraicGeometry Topology
variable {S:Schemes.Space} [Smooth S.hom] {P Q:Pair S}
  (f:BoundaryProjection.Map P Q)

open DeligneStrata (Variation Structure F W)
open DeligneMorphism (Parallel)
open MixedFlags (rank)
variable {M:Structure P} {N:Structure Q}

abbrev Maps (M:Structure P) (N:Structure Q) := ∀x,(M x).Maps (N x) (f.field x)
structure Quotient (M:Structure P) (N:Structure Q) : Prop where
  onto : f.Onto
  maps : Maps f M N

variable {f}
namespace Quotient
variable (q:Quotient f M N)
include q
theorem weights (j:ℤ) : f.sub (W M j)=W N j := by
  funext x
  have w := ((q.maps x).strict j).2
  rw [LinearMap.range_eq_top.mpr (q.onto x),inf_top_eq] at w
  exact w
theorem hodge (j:ℤ) : f.sub (F M j)=F N j := by
  funext x
  have w := ((q.maps x).strict j).1
  rw [LinearMap.range_eq_top.mpr (q.onto x),inf_top_eq] at w
  exact w
theorem both (j k:ℤ) : f.sub (joint M j k)=joint N j k := by
  funext x
  have w := (q.maps x).joint j k
  rw [LinearMap.range_eq_top.mpr (q.onto x),inf_top_eq,inf_comm ((M x).F k),inf_comm ((N x).F k)] at w
  exact w
theorem top (j:ℤ) (r:∀x,(M x).W j=⊤) (x) : (N x).W j=⊤ := by
  have w := congrFun (q.weights j) x
  change ((M x).W j).map (f.field x)=(N x).W j at w
  rw [←w,r,Submodule.map_top,LinearMap.range_eq_top.mpr (q.onto x)]
theorem bot (j:ℤ) (r:∀x,(M x).W j=⊥) (x) : (N x).W j=⊥ := by
  have w := congrFun (q.weights j) x
  change ((M x).W j).map (f.field x)=(N x).W j at w
  rw [←w,r,Submodule.map_bot]

variable (h:Variation M)
include h
theorem effective (x) : DeligneEffective.Effective (N x) := by
  refine ⟨q.bot _ (fun x => (h.effective x).negative) x,?_⟩
  have w := congrFun (q.hodge 0) x
  change ((M x).F 0).map (f.field x)=(N x).F 0 at w
  rw [←w,(h.effective x).zero,Submodule.map_top,LinearMap.range_eq_top.mpr (q.onto x)]

theorem parallel (j:ℤ) : Parallel (W N j) := by
  rw [←q.weights]
  apply DeligneMorphism.parallel
  exact (h.accepted 0 (PerversePeriods.canonical P 0) 0 (fun _ => j) monotone_const).parallel 0

theorem generated {d:ℤ} (E:PerversePeriods.Realization Q d) (j p:ℤ) :
    MixedFlags.Generated E.image (joint N j p) := by
  let D := PerversePeriods.canonical P 0
  rw [←q.both]
  exact f.generated D E (MixedFlags.generated _ _ (h.joint 0 D j p).1)
theorem constant (j p:ℤ) : MixedFlags.Constant (joint N j p) :=
  DeligneDescentFlags.constant (PerversePeriods.canonical Q 0) (q.parallel h)
    (fun x => (q.effective h x).negative) (q.generated h _) j p
end Quotient

end SharpPeriods.DeligneDescentFlags


end

/-! ## Descent of the whole variation on the same base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneDescentFlags
open CategoryTheory AlgebraicGeometry Filter AlgebraicBundle GeometricPeriods HodgeBundles
open MixedComparison (V)
open HodgeWeights (Flag)
open MixedFlags (read sections)
open scoped Schemes AlgebraicGeometry Topology
variable {S:Schemes.Space} [Smooth S.hom] {P Q:Pair S}
  (f:BoundaryProjection.Map P Q)

open DeligneStrata (Variation Structure F W)
open DeligneMorphism (Parallel)
open MixedFlags (rank)
variable {M:Structure P} {N:Structure Q}

variable {f}
namespace Quotient
variable (q:Quotient f M N) (h:Variation M)
include q h
theorem jointStep {s:ℤ} (E:PerversePeriods.Realization Q s) (n p:ℤ) :
    HodgeFlags.Step E.image (joint N n p) ∧ HodgeFlags.Transverse E.image (joint N n p) (joint N n (p-1)) := by
  refine ⟨MixedFlags.algebraic E.image _ (q.generated h E n p) (q.constant h n p),?_⟩
  let D := PerversePeriods.canonical P 0
  have e (t:ℤ) : MixedFlags.Constant (f.sub (joint M n t)) := by
    rw [q.both];exact q.constant h n t
  rw [←q.both,←q.both]
  exact DeligneMorphism.transverse f D E _ _ (h.joint 0 D n p).1 (h.joint 0 D n (p-1)).1
    (fun x => inf_le_inf_left _ ((M x).down (by omega))) (h.joint 0 D n p).2 (e p) (e (p-1))

theorem variation (a:P.degree≤Q.degree) : Variation N := by
  have t := q.top _ h.top
  have b : W N P.degree=⊤ := funext t
  refine ⟨q.effective h,fun x => top_unique ((t x).ge.trans ((N x).up (by omega))),fun _ => q.jointStep h,?_⟩
  intro s E l w hw
  have r (p:ℤ) := q.jointStep h E P.degree p
  simp only [joint,b,top_inf_eq] at r
  exact ⟨fun i x => (N x).up (hw (by change i.val ≤ i.val+1;omega)),fun i => q.parallel h _,
    fun p x => (N x).down (by omega),fun p => (r p).1,
    fun p => by simpa only [add_sub_cancel_right] using (r (p+1)).2⟩
end Quotient

structure Claims : Prop where
  ranks : ∀{S:Schemes.Space} [Smooth S.hom] {P:Pair S} {M:Structure P}
    {a:ℤ} (D:PerversePeriods.Realization P a),
    (∀n,Parallel (W M n)) → (∀x,(M x).W (-1)=⊥) →
    (∀n p,MixedFlags.Generated D.image (joint M n p)) → ∀n p,MixedFlags.Constant (joint M n p)
  quotient : ∀{S:Schemes.Space} [Smooth S.hom] {P Q:Pair S}
    {f:BoundaryProjection.Map P Q} {M:Structure P} {N:Structure Q},
    Quotient f M N → Variation M → P.degree≤Q.degree → Variation N
theorem verified : Claims := ⟨@constant,@Quotient.variation⟩
end SharpPeriods.DeligneDescentFlags
