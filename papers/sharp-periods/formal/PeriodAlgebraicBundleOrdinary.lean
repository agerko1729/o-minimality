module

public import PeriodAlgebraicBundleCech
public import PeriodFormalSmooth.SmoothPeriod

@[expose] public section

/-! # Full faithfulness of the first jet on ordinary intersections -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleOrdinary
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech DeRham
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    (A : AlgebraicPairs.Covering m K)
    [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
variable (ha : Plain A) {k : ℕ}
theorem recover {B N : Type} [CommRing B] [AddCommGroup N] [Module B N]
    {I : Ideal B} (hI : I=⊥) {x : AdicCompletion I N} {u : N}
    (h : Adic.Lifts I 1 x u) : AdicCompletion.of I N u=x := by
  apply Adic.ext
  intro j
  let w := Adic.lifts I (j+1) x
  have eq := unique_lift hI h (w.lower (by omega))
  exact ⟨u,Adic.of ..,eq.symm ▸ w.lower (Nat.le_succ j)⟩
def complete (v : (rings A).rel.E) : A.cochains.Cochain :=
  fun n i => AdicCompletion.of (A.ideal i) _ (v i n)
theorem complete_grade (v : (rings A).rel.E) :
    complete A ((rings A).grade.part k v) ∈ A.cochains.grade k := by
  intro n i hi
  unfold complete
  rw [Rings.part,ite_eq_right hi,map_zero]
theorem complete_zero : complete A 0 = 0 := by
  funext n i;exact map_zero _
include ha
theorem left : LeftInverse (complete A) (ordinary A) :=
  fun w => funext fun n => funext fun i => recover (ha i) (first A w n i)
theorem right : RightInverse (complete A) (ordinary A) :=
  fun v => funext fun i => funext fun n => unique_lift (ha i) (first A _ n i) (Adic.of _ _ (v i n))
theorem diff (v : (rings A).rel.E) : A.cochains.D (complete A v) = complete A ((rings A).rel.d v) := by
  apply (left A ha).injective
  rw [Hartshorne.Algebras.D_eq,chain A ha,right A ha,right A ha]
theorem onto : Surjective (relative A ha (k := k)) := by
  intro x
  let T := rings A
  obtain ⟨w,hw⟩ := T.rel.onto x.val
  let v := T.grade.z k w
  have e : T.rel.cls v=x.val := by rw [← Grade.cls,hw];exact (Grade.mem _ _ _).mp x.prop
  let u : A.cochains.cycles k := ⟨complete A v.val,complete_grade A w.val,by
    change A.cochains.D (complete A v.val)=0
    rw [diff A ha,show (rings A).rel.d v.val=0 from v.prop,complete_zero]⟩
  refine ⟨A.cochains.classOf k u,?_⟩
  rw [class_eq]
  apply Subtype.ext
  exact (congrArg T.rel.cls (Subtype.ext (right A ha v.val))).trans e
theorem bounds (u v : A.cochains.cycles k) (w : (rings A).rel.E)
    (hw : (rings A).rel.d w = ordinary A u.val - ordinary A v.val) :
    u.val-v.val ∈ A.cochains.boundaries k := by
  have eq : (rings A).grade.part k ((rings A).rel.d w)=ordinary A (u.val-v.val) := by
    rw [hw,← subtract A ha];exact grade A ha (u-v)
  cases k with
  | zero =>
    rw [Grade.zero] at eq
    change u.val-v.val = 0
    rw [← left A ha (u.val-v.val),← eq,complete_zero]
  | succ j =>
    refine ⟨complete A ((rings A).grade.part j w),complete_grade A w,?_⟩
    rw [diff A ha,Grade.succ,eq,left A ha]
theorem injective : Injective (relative A ha (k := k)) := by
  intro x y h
  obtain ⟨u,rfl⟩ := A.cochains.surj k x
  obtain ⟨v,rfl⟩ := A.cochains.surj k y
  rw [class_eq,class_eq] at h
  obtain ⟨w,hw⟩ := ((rings A).rel.equality _ _).mp (congrArg Subtype.val h)
  exact (A.cochains.same k).mpr (bounds A ha u v w hw)
end SharpPeriods.AlgebraicBundleOrdinary


end

/-! ## The comparison from completed cochains to Kähler cohomology is base-linear -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleOrdinary
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech DeRham
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    (A : AlgebraicPairs.Covering m K)
    [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
variable (ha : Plain A) {k : ℕ}
open AlgebraicBundleBase
abbrev scalars (k : ℕ) : Module K ((rings A).H k) := baseModule (rings A) k
attribute [local instance] scalars
include ha
theorem term_add (u v : A.cochains.cycles k) : term A ha (u+v)=term A ha u+term A ha v := by
  have e : cocycle A ha (u+v)=cocycle A ha u + cocycle A ha v := by
    apply Subtype.ext
    funext i n
    exact unique_lift (ha i) (first A _ n i) ((first A _ n i).add (first A _ n i))
  apply Subtype.ext
  exact (congrArg (rings A).rel.cls e).trans (map_add _ _ _)
theorem term_scale (b : K) (u : A.cochains.cycles k) : term A ha (b • u)=b • term A ha u := by
  have e : cocycle A ha (b • u)=(times (rings A) b).z (cocycle A ha u) := by
    apply Subtype.ext
    funext i n
    have h := (first A u.val n i).smul (algebraMap K (A.ring i) b)
    rw [algebraMap_smul] at h
    exact unique_lift (ha i) (first A _ n i) h
  exact Subtype.ext (congrArg (rings A).rel.cls e)
def map (k : ℕ) : A.cochains.Cohomology k →ₗ[K] (rings A).H k where
  toFun := relative A ha
  map_add' u v := by
    obtain ⟨u,rfl⟩ := A.cochains.surj k u
    obtain ⟨v,rfl⟩ := A.cochains.surj k v
    rw [← map_add,class_eq,class_eq,class_eq,term_add]
  map_smul' b u := by
    obtain ⟨u,rfl⟩ := A.cochains.surj k u
    rw [← map_smul,class_eq,class_eq,term_scale]
    rfl
def equiv (k : ℕ) : A.cochains.Cohomology k ≃ₗ[K] (rings A).H k :=
  LinearEquiv.ofBijective (map A ha k) ⟨injective A ha,onto A ha⟩
variable [∀i,Algebra.FormallySmooth K (A.ring i)] (P : Embeddings.Generators A)
def comparison (k : ℕ) : P.H k ≃ₗ[K] (rings A).H k :=
  (FormalSmooth.restrict P k).trans (equiv A ha k)
theorem comparison_apply (z : P.H k) : comparison A ha P k z=relative A ha (P.π.induced k z) := rfl
end SharpPeriods.AlgebraicBundleOrdinary


end

/-! ## Canonical Kähler presentation of smooth Čech diagrams -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleOrdinary
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech DeRham
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    (A : AlgebraicPairs.Covering m K)
    [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
variable (ha : Plain A) {k : ℕ}
attribute [local instance] scalars
def Claims : Prop :=
  ∀(K : Type) [CommRing K] [Algebra ℂ K] (m : ℕ) (A : AlgebraicPairs.Covering m K)
    [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    [∀i,Algebra.FormallySmooth K (A.ring i)] (h : Plain A) (P : Embeddings.Generators A) (k : ℕ),
    ∃ e : P.H k ≃ₗ[K] (rings A).H k,∀w,e w=relative A h (P.π.induced k w)
theorem verified : Claims :=
  fun _ _ _ _ A _ _ _ h P k => ⟨comparison A h P k,comparison_apply A h P⟩
end SharpPeriods.AlgebraicBundleOrdinary
