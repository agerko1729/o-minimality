module

public import PeriodDeligneLineBase.Points
public import PeriodDeligneLinePeriods
public import PeriodAlgebraicBundlePeriod

@[expose] public section

/-! # Pullback on relative cohomology and coordinates -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineBase
open DeligneLine DeligneKummer AlgebraicBundleSheet
open scoped AffineRings
variable {B A : Type} [CommRing B] [CommRing A] [Algebra ℂ B] [Algebra ℂ A]
  {n m : ℕ} (P : Poles B n) (f : B →ₐ[ℂ] A)
open AlgebraicBundleDiagram AlgebraicBundleBase
variable {P} (M : Marks P m)

def sendQ (v : Q P m) : Q (poles P f) m := (move P f v.1,elements f v.2)

theorem at_pair (v : Q P m) : (morph f M).rel.f (pair M v)=pair (marks f M) (sendQ f v) := by
  let U := morph f M
  let N := marks f M
  change U.rel.f (pair M v)=pair N (sendQ f v)
  conv_lhs => rw [← graded M v,← U.grade,DeligneLine.part _ 0]
  change pack (D N) 0 (U.pull 0 1 (pack (D M) 0 (line B P.Ring P.t v.1) (fn B (Marks.Ring B m) v.2) 0 1)) (U.pull 1 0 (pack (D M) 0 (line B P.Ring P.t v.1) (fn B (Marks.Ring B m) v.2) 1 0)) =
    pack (D N) 0 (line A (poles P f).Ring (poles P f).t (move P f v.1)) (fn A (Marks.Ring A m) (elements f v.2))
  rw [pack₁,pack₂]
  congr 1
  · change U.pull 0 1 (v.1 • DeRham.symbol B (fun _ => P.t)) = _
    rw [U.pull_scale,(U.lift 0).pull_symbol]
    change move P f v.1 • DeRham.symbol A (fun _ => move P f P.t) = _
    rw [move_t];rfl
  change U.pull 1 0 (v.2 • DeRham.symbol B (A:=Marks.Ring B m) Fin.elim0) = _
  rw [U.pull_scale,(U.lift 1).pull_symbol]
  rw [Subsingleton.elim ((U.lift 1).map ∘ Fin.elim0) Fin.elim0]
  rfl

theorem at_class (v : Q P m) :
    (morph f M).coho 1 (classOf M v)=classOf (marks f M) (sendQ f v) := by
  apply Subtype.ext
  change (morph f M).rel.h (classOf M v).val = _
  rw [DeligneLine.value,DeligneLine.value]
  exact congrArg (family f M).rel.cls (Subtype.ext (at_pair f M v))

theorem at_normal (v : V B m n) : sendQ f (Marks.normal (P:=P) v)=Marks.normal (f ∘ v) := by
  apply Prod.ext
  · change move P f (∑i,v (.inr i) • P.u i)=∑i,f (v (.inr i)) • (poles P f).u i
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def,Algebra.smul_def,map_mul,move_c,move_u]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact map_zero f
  exact map_neg f _

theorem at_entry (v : V B m n) :
    (morph f M).coho 1 (DeligneLine.entry M v) = DeligneLine.entry (marks f M) (f ∘ v) := by
  change (morph f M).coho 1 (classOf M (Marks.normal v))=_
  rw [at_class,at_normal]
  rfl

theorem at_point (x : Pt B) (v : V B m n) :
    (special M x).coho 1 (DeligneLine.entry M v) =
      DeligneLineBetti.abs (family x M) 1 (DeligneLineBetti.linear (marks x M) (x ∘ v)) := by
  refine ((morph x M).homology (DeligneLineBetti.absolute (family x M)) 1 _).trans ?_
  rw [at_entry];rfl

end SharpPeriods.DeligneLineBase


end

/-! ## Integration over the whole configuration base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineBase
open DeligneLine DeligneKummer AlgebraicBundleSheet
open scoped AffineRings
variable {B A : Type} [CommRing B] [CommRing A] [Algebra ℂ B] [Algebra ℂ A]
  {n m : ℕ} (P : Poles B n) (f : B →ₐ[ℂ] A)
open AlgebraicBundleDiagram AlgebraicBundleBase
variable {P} (M : Marks P m)

variable (x : Pt B)

def betti (k : ℕ) : ((D M).bundle.fiber x).Betti k ≃ₗ[ℂ] RelativeBetti.H (DeligneLineBetti.pair (marks x M)) k :=
  (LinearEquiv.ofBijective ((special M x).place.betti k) ((invertible M x).betti k)).symm.trans
    (DeligneLineBetti.resolution (marks x M) k).linear

theorem betti_apply (k : ℕ) (z : (family x M).space.Betti k) :
    betti M x k ((special M x).place.betti k z) = (DeligneLineBetti.resolution (marks x M) k).linear z :=
  congrArg (DeligneLineBetti.resolution (marks x M) k).linear
    ((LinearEquiv.ofBijective ((special M x).place.betti k) ((invertible M x).betti k)).symm_apply_apply z)

variable [Algebra.FiniteType ℂ B] (E : (D M).Presentation) (v : V B m n)

theorem period (z : ((D M).bundle.fiber x).Betti 1) :
    AlgebraicBundlePeriod.period (D M) E x 1 (DeligneLine.entry M v) z =
      ∑i,x (v i) * DeligneLinePeriods.forms (marks x M) i (betti M x 1 z) := by
  obtain ⟨b,rfl⟩ := ((invertible M x).betti 1).2 z
  change (family x M).space.Betti 1 at b
  let F := DeligneLineBetti.E (marks x M)
  have e := AlgebraicBundlePeriod.value (D M) E (T:=family x M) F (special M x) 1 (DeligneLine.entry M v) b
  rw [at_point] at e
  rw [e,betti_apply M x 1 b]
  refine (DeligneLineBetti.evaluates (marks x M) F 1 _ b).symm.trans ?_
  change DeligneLineBetti.comparison (marks x M) F (x ∘ v)
    ((DeligneLineBetti.resolution (marks x M) 1).linear b)=_
  rw [DeligneLinePeriods.expands,LinearMap.sum_apply]
  rfl

structure Claims : Prop where
  cartesian : ∀{B A : Type} [CommRing B] [CommRing A] [Algebra ℂ B] [Algebra ℂ A]
    {n m} {P : Poles B n} (f : B →ₐ[ℂ] A) (M : Marks P m),(morph f M).Cartesian
  compatibility : ∀{B A : Type} [CommRing B] [CommRing A] [Algebra ℂ B] [Algebra ℂ A]
    {n m} {P : Poles B n} (f : B →ₐ[ℂ] A) (M : Marks P m) (v : V B m n),
    (morph f M).coho 1 (DeligneLine.entry M v) = DeligneLine.entry (marks f M) (f ∘ v)
  evaluates : ∀{B : Type} [CommRing B] [Algebra ℂ B] {n m} {P : Poles B n} (M : Marks P m)
    (x : Pt B) [Algebra.FiniteType ℂ B] (E : (D M).Presentation) (v : V B m n)
    (z : ((D M).bundle.fiber x).Betti 1),
    AlgebraicBundlePeriod.period (D M) E x 1 (DeligneLine.entry M v) z =
      ∑i,x (v i) * DeligneLinePeriods.forms (marks x M) i (betti M x 1 z)

theorem verified : Claims := ⟨cartesian,at_entry,period⟩

end SharpPeriods.DeligneLineBase
