module

public import PeriodDeligneLineHodge.Basic

@[expose] public section

/-! # Logarithmic increments of all regular units -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineHodge
open DeligneKummer DeligneLine DeligneLineBetti
variable {n m : ℕ} {P : Poles ℂ n} (M : Marks P m) (A : (D M).Presentation)

open PathCocycles (Arc)
open scoped AffineRings
def value (u : P.Ringˣ) : C(MarkedLine.Line P.a,ℂ) :=
  ⟨fun x => atPoint P x (u:P.Ring),(AffineRings.continuous_eval _).comp (continuous_atPoint P)⟩

theorem compatible (u : P.Ringˣ) : PathHomology.Cocycle (DeligneLineBetti.pair M) (PathCocycles.dlog (value u)) :=
  MarkedLine.compatible (distinct M) _ (PathCocycles.dlog_closed _ fun x => ((u.isUnit.map (atPoint P x)).ne_zero))

def period (u : P.Ringˣ) := PathHomology.period _ ℂ (compatible M u)

theorem unit (u : P.Ringˣ) : differential M A (dlog ℂ P.Ring u)=period M u := by
  let ω := dlog ℂ P.Ring u
  let z := contract ℂ P.Ring P.dx ω
  let f := PathCocycles.dlog (value u)
  change perfect M A 1 (classOf M (z,0))=period M u
  apply DeligneLinePeriods.compare M A (z,0) (DeligneLinePeriods.projected M f)
  · intro σ
    rw [DeligneLinePeriods.initial]
    change AlgebraicBundleCompare.read (A 0) univ 1 (line ℂ P.Ring P.t z) σ = _
    rw [show line ℂ P.Ring P.t z=ω from line_contract P ω]
    refine (DeligneLinePeriods.logReading (R:=P.Ring) (A 0) univ _ _ u.inv_mul σ).trans ?_
    unfold f PathCocycles.dlog
    congr 1
    apply ContinuousMap.ext
    intro t
    let x : AlgebraicBundleSheet.Pt P.Ring := σ.val (PathCocycles.param t)
    change x (u:P.Ring)=atPoint P (coord P x) (u:P.Ring)
    rw [inverse]
  · intro σ;rw [DeligneLinePeriods.lower]
    change AlgebraicBundleCompare.read (A 1) univ 0 (fn ℂ (Marks.Ring ℂ m) 0) σ=0
    rw [map_zero,AlgebraicBundleCompare.zero]
  exact DeligneLinePeriods.value M _ (compatible M u)

theorem units : F₁ (distinct M) = Submodule.span ℂ (range (period M)) := by
  rw [intrinsic M (E M),show differential M (E M) ∘ dlog ℂ P.Ring=period M from funext (unit M (E M))];rfl

end SharpPeriods.DeligneLineHodge


end

/-! ## Strict functoriality and coordinate independence for all algebraic maps of pairs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineHodge
open DeligneKummer DeligneLine DeligneLineBetti
variable {n m : ℕ} {P : Poles ℂ n} (M : Marks P m) (A : (D M).Presentation)
open CategoryTheory
variable {l d : ℕ} {Q : Poles ℂ l} (N : Marks Q d)
    (f : DeligneLineBetti.pair N ⟶ DeligneLineBetti.pair M)
    (u : P.Ring →ₐ[ℂ] Q.Ring)

def Geometric : Prop :=
  ∀x : MarkedLine.Line Q.a,atPoint P (f.hom.right x)=(atPoint Q x).comp u

variable (e : Geometric M N f u)

include e in
theorem pull_unit (v : P.Ringˣ) : RelativeBetti.pull 1 f (period M v)=
    period N (Units.map u.toMonoidHom v) := by
  unfold period
  rw [PathHomology.restriction]
  apply PathHomology.equal
  intro p
  change PathCocycles.increment ((value v).comp (PathHomology.image f p)) =
    PathCocycles.increment ((value (Units.map u.toMonoidHom v)).comp p)
  congr 1
  apply ContinuousMap.ext;intro x
  exact DFunLike.congr_fun (e (p x)) (v:P.Ring)

theorem pull_weight : W₀ (distinct M) ≤ (W₀ (distinct N)).comap (RelativeBetti.pull 1 f) := by
  intro x hx
  apply (loops (distinct N) _).mpr
  intro p hp
  have g : (PathHomology.image f p) 1 = (PathHomology.image f p) 0 := congrArg f.hom.right hp
  change x (PathHomology.push ℂ f (PathHomology.path _ ℂ p _))=0
  refine (congrArg x (PathHomology.map_path ℂ f p (Or.inl hp))).trans ?_
  exact kills (distinct M) x hx _ g

include e in
theorem pull_hodge : F₁ (distinct M) ≤ (F₁ (distinct N)).comap (RelativeBetti.pull 1 f) := by
  rw [units M,units N]
  apply Submodule.span_le.mpr
  rintro _ ⟨v,rfl⟩
  change RelativeBetti.pull 1 f (period M v)∈Submodule.span _ (range (period N))
  rw [pull_unit M N f u e v]
  exact Submodule.subset_span (mem_range_self _)

include e in
theorem natural : (mixed (distinct M)).Maps (mixed (distinct N)) (RelativeBetti.pull 1 f) :=
  DeligneTate.maps (full (distinct M)) (rational (distinct M)) (splitting (distinct M))
    (full (distinct N)) (rational (distinct N)) (splitting (distinct N)) _
    (fun _ h => RationalHodge.integral _ (RelativeBetti.integral_pull 1 f h))
    (pull_weight M N f) (pull_hodge M N f u e)

theorem identifies (g : DeligneLineBetti.pair N ≅ DeligneLineBetti.pair M)
    (v : Geometric M N g.hom u) (i : ℤ) :
    ((mixed (distinct M)).F i).map (RelativeBetti.pull 1 g.hom)=(mixed (distinct N)).F i ∧
    ((mixed (distinct M)).W i).map (RelativeBetti.pull 1 g.hom)=(mixed (distinct N)).W i :=
  (natural M N g.hom u v).identifies (RelativeBetti.backward 1 g).surjective i

end SharpPeriods.DeligneLineHodge


end

/-! ## Geometric comparison on the ordinary pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineHodge
open DeligneKummer DeligneLine DeligneLineBetti
variable {n m : ℕ} {P : Poles ℂ n} (M : Marks P m) (A : (D M).Presentation)
open CategoryTheory
variable {l d : ℕ} {Q : Poles ℂ l} (N : Marks Q d)
    (f : DeligneLineBetti.pair N ⟶ DeligneLineBetti.pair M)
    (u : P.Ring →ₐ[ℂ] Q.Ring)

def Claims : Prop :=
  (∀ {n m : ℕ} {a : Fin n → ℂ} {b : Fin (m+1) → ℂ} (h : MarkedLine.Distinct a b),
    DeligneTate.graded (mixed h) ∧
    (∀ k:ℕ,Nonempty (PureDegeneration.Polarized ((mixed h).gr_full (2*(k:ℤ))) (2*k)
      ((mixed h).grF (2*(k:ℤ))))) ∧
    (∀ v, v∈W₀ h ↔ ∀p : PathCocycles.Arc (MarkedLine.Line a), ∀hp:p 1=p 0,
      v (cycle (b:=b) p hp)=0)) ∧
  (∀ {n m : ℕ} {P : Poles ℂ n} (M : Marks P m) (A : (D M).Presentation),
    W₀ (distinct M)=(marked M A).range ∧ F₁ (distinct M)=Submodule.span ℂ (range (period M)) ∧
    ∀v, v∈F₁ (distinct M) ↔ ∃z, DeligneLineLog.logarithmic P z ∧
      perfect M A 1 (classOf M (z,0))=v) ∧
  (∀ {n m : ℕ} {P : Poles ℂ n} (M : Marks P m) {l d : ℕ} {Q : Poles ℂ l} (N : Marks Q d)
    (f : DeligneLineBetti.pair N ⟶ DeligneLineBetti.pair M) (u : P.Ring →ₐ[ℂ] Q.Ring),
    Geometric M N f u → (mixed (distinct M)).Maps (mixed (distinct N)) (RelativeBetti.pull 1 f))

theorem verified : Claims :=
  ⟨fun h => ⟨graded h,polarized h,loops h⟩,
   fun M A => ⟨weight_eq M A,units M,simple M A⟩, @natural⟩

end SharpPeriods.DeligneLineHodge
