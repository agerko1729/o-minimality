module

public import PeriodAlgebraicBundleOrigin
public import PeriodLocalPeriods

@[expose] public section

/-! # The weighted algebraic diagram of a Čech pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCech
open AlgebraicBundleDiagram AlgebraicBundleSheet DeRham
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    (A : AlgebraicPairs.Covering m K)
    [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
open Cech Cycles.Chains
abbrev rings : Rings K (shape m) where
  R := A.ring
  map := A.cochains.map
  cancel i j := by
    change Index m at i j
    by_cases h : AlgebraicPairs.Le i j
    · let u := atom (A.restrict i j h)
      have he (t : Index m) : (∑ e, ∑ f, (shape m).weight i t e * (shape m).weight t j f) =
          coefficient i t * coefficient t j := by
        rw [← Finset.sum_mul_sum,weight_sum,weight_sum]
      have hs : ∑ t : Index m, ∑ e, ∑ f, ((shape m).weight i t e * (shape m).weight t j f) • u = 0 := by
        simp only [← Finset.sum_smul,he,coefficient_sq,zero_smul]
      refine Eq.trans ?_ hs
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
      exact congrArg (fun v => ((shape m).weight i t e * (shape m).weight t j f) • atom v)
        (A.comp i t j (adj e).subset (adj f).subset)
    exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun e _ =>
      Finset.sum_eq_zero fun f _ => (h (le_trans (adj e).subset (adj f).subset)).elim

abbrev Plain := ∀i,A.ideal i=⊥
def presentation (E : AffineRings.Layout A.cochains) : (rings A).Presentation := E.space

end SharpPeriods.AlgebraicBundleCech


end

/-! ## The first adic jet on zero-ideal intersections -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCech
open AlgebraicBundleDiagram AlgebraicBundleSheet DeRham
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    (A : AlgebraicPairs.Covering m K)
    [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
variable (ha : Plain A) {k : ℕ}
open Cech

theorem unique_lift {B N : Type} [CommRing B] [AddCommGroup N] [Module B N]
    {I : Ideal B} (hI : I=⊥) {x : AdicCompletion I N} {u v : N}
    (h : Adic.Lifts I 1 x u) (g : Adic.Lifts I 1 x v) : u=v := by
  have t := h.dif g
  simp [Adic.power,hI] at t
  exact sub_eq_zero.mp t

def ordinary (w : A.cochains.Cochain) : (rings A).rel.E :=
  fun i n => Adic.approx (A.ideal i) 2 (w n i)

theorem lifts (w : A.cochains.Cochain) (n : ℕ) (i : Index m) :
    Adic.Lifts (A.ideal i) 2 (w n i) (ordinary A w i n) := Adic.lifts ..

theorem first (w : A.cochains.Cochain) (n : ℕ) (i : Index m) :
    Adic.Lifts (A.ideal i) 1 (w n i) (ordinary A w i n) := (lifts A w n i).lower (by decide)

variable (w : A.cochains.Cochain)

theorem vertical (n : ℕ) (i : Index m) :
    Adic.Lifts (A.ideal i) 1 (A.cochains.vertical i w n)
      (((rings A).block.X i).d (ordinary A w i) n) := by
  cases n with
  | zero => exact Adic.zero _ _
  | succ n => exact d_lift (lifts A w n i)

theorem horizontal (n : ℕ) (j : Index m) :
    Adic.Lifts (A.ideal j) 1 (A.cochains.horizontal n j w) ((rings A).block.h (ordinary A w) j n) := by
  rw [Block.horiz]
  let L : ((rings A).block.X j).E →ₗ[ℂ] Omega K (A.ring j) n := LinearMap.proj n
  change Adic.Lifts _ _ _ (L (∑i, ∑e, (shape m).weight i j e • ((rings A).block.map i j e).f (ordinary A w i)))
  simp only [map_sum,map_smul]
  unfold Hartshorne.Algebras.horizontal
  apply Adic.Lifts.sum
  intro i _
  apply Adic.Lifts.sum
  intro e _
  have h := (pull_lift (A.cochains.map i j e) (A.cochains.along i j e) (first A w n i)).smul
    (A.cochains.scalar i j e)
  change Adic.Lifts _ _ _ ((algebraMap K (A.ring j) (algebraMap ℂ K _)) • _) at h
  rw [← IsScalarTower.algebraMap_apply ℂ K,algebraMap_smul] at h
  exact h

include ha in
theorem chain : ordinary A (A.cochains.diff w) = (rings A).rel.d (ordinary A w) := by
  funext j n
  have h := ((vertical A w n j).smul (A.cochains.sign j)).add (horizontal A w n j)
  have he : A.cochains.sign j = algebraMap ℂ (A.ring j) ((shape m).sign j) := by
    simp [Hartshorne.Algebras.sign,Diagram.Shape.sign]
  change Adic.Lifts (A.ideal j) 1 (A.cochains.diff w n j) _ at h
  rw [he,algebraMap_smul] at h
  exact unique_lift (ha j) (first A _ _ _) h
end SharpPeriods.AlgebraicBundleCech


end

/-! ## The induced relative Kähler cohomology class -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCech
open AlgebraicBundleDiagram AlgebraicBundleSheet DeRham
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    (A : AlgebraicPairs.Covering m K)
    [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
variable (ha : Plain A) {k : ℕ}
open Cech
include ha
theorem zero (w : A.cochains.Cochain) (n) (j) (e : w n j=0) : ordinary A w j n=0 := by
  have q := first A w n j
  rw [e] at q
  exact unique_lift (ha j) q (Adic.zero _ _)
theorem subtract (v w : A.cochains.Cochain) : ordinary A (v-w) = ordinary A v - ordinary A w := by
  funext j n
  exact unique_lift (ha j) (first A (v-w) n j) ((first A v n j).sub (first A w n j))

variable (v : A.cochains.cycles k)
theorem closed : (rings A).rel.d (ordinary A v.val)=0 := by
  rw [← chain A ha,← Hartshorne.Algebras.D_eq,show A.cochains.D v.val=0 from v.2.2]
  funext j n
  exact zero A ha _ n j rfl
theorem grade : (rings A).grade.part k (ordinary A v.val)=ordinary A v.val := by
  funext j n
  rw [Rings.part]
  split
  · rfl
  exact (zero A ha _ n j (v.2.1 n j ‹_›)).symm

def cocycle : (rings A).rel.Z := ⟨ordinary A v.val,closed A ha v⟩
def term : (rings A).H k :=
  ⟨(rings A).rel.cls (cocycle A ha v),((rings A).grade.mem k _).mpr (by
    rw [Grade.cls]
    exact congrArg _ (Subtype.ext (grade A ha v)))⟩
def relative (z : A.cochains.Cohomology k) : (rings A).H k :=
  term A ha (A.cochains.representative k z)
theorem class_eq : relative A ha (A.cochains.classOf k v)=term A ha v := by
  let w := A.cochains.representative k (A.cochains.classOf k v)
  have h := (A.cochains.same k).mp (A.cochains.class_representative k (A.cochains.classOf k v))
  obtain ⟨u,hu⟩ := A.cochains.primitive _ h
  apply Subtype.ext
  refine ((rings A).rel.equality _ _).mpr ⟨ordinary A u,?_⟩
  rw [← chain A ha,hu,subtract A ha]
  rfl

omit ha in
def absolute (w : ∀n i,Raw (A.ring i) n) : (rings A).absolute.E :=
  fun i n => project ℂ _ _ (w n i)

variable {w : ∀ n i,Raw (A.ring i) n}
theorem lifts_absolute (hw : A.cochains.Represents v.val w) :
    (AlgebraicBundleTruncation.Diagram.reduction (rings A)).f (absolute A w) = ordinary A v.val := by
  funext j n
  rw [AlgebraicBundleTruncation.Diagram.node]
  change AlgebraicBundleRelative.forget K (A.ring j) n (project ℂ _ n (w n j)) = _
  rw [AlgebraicBundleRelative.forget_sum]
  exact unique_lift (ha j) ((hw n j).lower (by decide)) (first A v.val n j)

end SharpPeriods.AlgebraicBundleCech
