module

public import PeriodDeligneInjection

@[expose] public section

/-! # Upper semicontinuity determines the restricted ranks -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSubflags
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

open DeligneDescentFlags (joint balance weight Maps)
open DeligneInjection (Into pre)

variable {a:ℤ} (D:PerversePeriods.Realization P a)
    (u:∀n,Parallel (W M n)) (z:∀x,(M x).W (-1)=⊥)
    (v:∀n p x,∀ᶠ y in MixedFlags.near x,rank (joint M n p) y≤rank (joint M n p) x)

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
    filter_upwards [v j p x,v j (j+1-p) x,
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

end SharpPeriods.DeligneSubflags


end

/-! ## Pullback of mixed flags through an injective morphism -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSubflags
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

open DeligneDescentFlags (joint balance weight Maps)
open DeligneInjection (Into pre)

structure Sub (M:Structure P) (N:Structure Q) : Prop where
  into : Into f
  maps : Maps f M N

variable {f}
namespace Sub
variable (q:Sub f M N)
include q
theorem weights (j:ℤ) : pre f (W N j)=W M j :=
  funext fun x => (DeligneTransport.reflects _ (q.into x) (q.maps x) j).1
theorem hodge (j:ℤ) : pre f (F N j)=F M j :=
  funext fun x => (DeligneTransport.reflects _ (q.into x) (q.maps x) j).2
theorem both (j k:ℤ) : pre f (joint N j k)=joint M j k := by
  unfold joint;rw [←q.weights,←q.hodge];rfl
theorem top (j:ℤ) (r:∀x,(N x).W j=⊤) (x) : (M x).W j=⊤ := by
  have w := congrFun (q.weights j) x
  change ((N x).W j).comap (f.field x)=(M x).W j at w
  rw [←w,r,Submodule.comap_top]
theorem bot (j:ℤ) (r:∀x,(N x).W j=⊥) (x) : (M x).W j=⊥ := by
  have w := congrFun (q.weights j) x
  change ((N x).W j).comap (f.field x)=(M x).W j at w
  rw [←w,r,Submodule.comap_bot,LinearMap.ker_eq_bot.mpr (q.into x)]

variable (h:Variation N)
include h
theorem effective (x) : DeligneEffective.Effective (M x) := by
  refine ⟨q.bot _ (fun x => (h.effective x).negative) x,?_⟩
  have w := congrFun (q.hodge 0) x
  change ((N x).F 0).comap (f.field x)=(M x).F 0 at w
  rw [←w,(h.effective x).zero,Submodule.comap_top]

theorem parallel (j:ℤ) : Parallel (W M j) := by
  rw [←q.weights]
  apply DeligneInjection.parallel
  exact (h.accepted 0 (PerversePeriods.canonical Q 0) 0 (fun _ => j) monotone_const).parallel 0

theorem entire {a:ℤ} (D:PerversePeriods.Realization P a) : HodgeFlags.Step D.image ⊤ := by
  obtain ⟨Y,t,_⟩ := (HodgeWeights.correspondence D (W M Q.degree) (fun x =>
    (RationalHodge.rational_iff _ _).mp ((M x).rational _))).mp (q.parallel h _)
  rw [show W M Q.degree=⊤ from funext (q.top _ h.top)] at t
  exact (HodgeFlags.criterion _ _).mpr ⟨Y,t⟩
theorem constant (n p:ℤ) : MixedFlags.Constant (joint M n p) := by
  let D := PerversePeriods.canonical P 0
  let E := PerversePeriods.canonical Q 0
  apply DeligneSubflags.constant D (q.parallel h) (fun x => (q.effective h x).negative)
  intro j t x
  rw [←q.both]
  exact DeligneInjection.upper f D E q.into (q.entire h D) _ (h.joint 0 E j t).1 x
end Sub
end SharpPeriods.DeligneSubflags


end

/-! ## The inverse-image variation over the original base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSubflags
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

open DeligneDescentFlags (joint balance weight Maps)
open DeligneInjection (Into pre)

variable {f}
namespace Sub
variable (q:Sub f M N) (h:Variation N)
include q h
theorem jointStep {s:ℤ} (D:PerversePeriods.Realization P s) (n p:ℤ) :
    HodgeFlags.Step D.image (joint M n p) ∧ HodgeFlags.Transverse D.image (joint M n p) (joint M n (p-1)) := by
  let E := PerversePeriods.canonical Q 0
  have e (t:ℤ) : HodgeFlags.Step D.image (pre f (joint N n t)) := by
    apply DeligneInjection.step f D E q.into (q.entire h D) _ (h.joint 0 E n t).1
    rw [q.both];exact q.constant h n t
  rw [←q.both,←q.both]
  refine ⟨e p,?_⟩
  exact DeligneInjection.transverse f D E _ _ (h.joint 0 E n p).1 (h.joint 0 E n (p-1)).1
    (fun x => inf_le_inf_left _ ((N x).down (by omega))) (h.joint 0 E n p).2 (e p) (e (p-1))

theorem variation (a:Q.degree≤P.degree) : Variation M := by
  have t := q.top _ h.top
  have b : W M Q.degree=⊤ := funext t
  refine ⟨q.effective h,fun x => top_unique ((t x).ge.trans ((M x).up (by omega))),fun _ => q.jointStep h,?_⟩
  intro s D l w hw
  have r (p:ℤ) := q.jointStep h D Q.degree p
  simp only [joint,b,top_inf_eq] at r
  exact ⟨fun i x => (M x).up (hw (by change i.val ≤ i.val+1;omega)),fun i => q.parallel h _,
    fun p x => (M x).down (by omega),fun p => (r p).1,
    fun p => by simpa only [add_sub_cancel_right] using (r (p+1)).2⟩
end Sub

structure Claims : Prop where
  variation : ∀{S:Schemes.Space} [Smooth S.hom] {P Q:Pair S}
    {f:BoundaryProjection.Map P Q} {M:Structure P} {N:Structure Q},
    Sub f M N → Variation N → Q.degree≤P.degree → Variation M
theorem verified : Claims := ⟨@Sub.variation⟩
end SharpPeriods.DeligneSubflags
