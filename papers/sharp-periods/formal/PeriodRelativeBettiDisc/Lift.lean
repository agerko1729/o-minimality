module

public import PeriodRelativeBettiDisc.Criterion
public import PeriodRelativeBettiDisc.Zariski

@[expose] public section

/-!
# Meromorphic germs lift from any ambient scheme through a locally closed immersion
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.DiscMonodromy

open scoped BigOperators

open Set Filter Function CategoryTheory AlgebraicGeometry AlgebraicBundle CurveTest GeometricPeriods Monodromy
open scoped Classical Topology Schemes CurveTest.DiscGerm AlgebraicGeometry

theorem eventually_punctured (c : ℝ) : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ punctured c := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 (Real.exp_pos c))] with z hz hh
  exact ⟨hz,by simpa [Metric.mem_ball] using hh⟩

variable {S T : Schemes.Space} (i : S ⟶ T)

def points : C(Schemes.Point S,Schemes.Point T) := ⟨Schemes.along i,Schemes.continuous_along i⟩

def enter (U : Op T) : Schemes.affine (Op.ring U) ⟶ T := (Op.chart U).enter

instance opened (U : Op T) : IsOpenImmersion (enter U).left := (Op.chart U).opened

instance (U : Op T) : Mono (enter U) where
  right_cancellation _ _ e := Over.OverMorphism.ext ((cancel_mono (enter U).left).mp (congrArg Over.Hom.left e))

theorem support (U : Op T) : range (enter U).left = (U.val : Set T.left) :=
  Schemes.Chart.support_open_eq U.val U.property

theorem square (U : Op T) (V : Op S) (h : V.val ≤ i.left ⁻¹ᵁ U.val) :
    ∃ φ : Op.ring U →ₐ[ℂ] Op.ring V,
      Schemes.specMap φ ≫ enter U = enter V ≫ i := by
  have he : range (enter V ≫ i).left ⊆ range (enter U).left := by
    rintro _ ⟨v,rfl⟩
    have hh : (enter V).left v ∈ V.val := by
      change _ ∈ (V.val : Set S.left)
      rw [← support V]
      exact ⟨v,rfl⟩
    rw [support U]
    exact h hh
  let j := Schemes.lift (enter U) (enter V ≫ i) he
  exact ⟨Schemes.algebraMapOf j,by rw [Schemes.spec_recover]; exact Schemes.lift_fac _ _ he⟩

variable [IsImmersion i.left] [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom]
  {c : ℝ} (f : C(punctured c,Schemes.Point S))

theorem lifting (U : Op T) (A : Germ (Op.ring U)) (h : (FieldPoint.ofMap U A.germ).center ∈ range i.left) :
    ∃ (V : Op S) (B : Germ (Op.ring V)), ∀ᶠ z in 𝓝[≠] (0:ℂ),
      Op.point U (A.point z) = points i (Op.point V (B.point z)) := by
  let _ : Algebra.FiniteType ℂ (Op.ring U) := inferInstanceAs (Algebra.FiniteType ℂ (Op.chart U).ring)
  let p := FieldPoint.ofMap U A.germ
  have hm : p.center ∈ range i.left := h
  obtain ⟨q,hq⟩ := through i p hm
  have hp : q.center ∈ i.left ⁻¹ᵁ U.val := by
    change FieldPoint.center (q ≫ i) ∈ U.val
    rw [hq]
    exact FieldPoint.from_mem ..
  obtain ⟨V,hV,hU⟩ := Op.neighborhood _ q.center hp
  let _ : Algebra.FiniteType ℂ (Op.ring V) := inferInstanceAs (Algebra.FiniteType ℂ (Op.chart V).ring)
  obtain ⟨φ,hφ⟩ := square i U V hU
  obtain ⟨B,hB⟩ := models (q.onRing V hV)
  have he : B.germ.comp φ = A.germ := by
    apply Schemes.spec_inj
    apply (cancel_mono (enter U)).mp
    rw [Schemes.spec_comp,Category.assoc,hφ,← Category.assoc,hB]
    have ht : Schemes.specMap (q.onRing V hV) ≫ enter V = q :=
      Over.OverMorphism.ext (q.factors V hV)
    rw [ht,hq]
    rfl
  have hr : A.point =ᶠ[𝓝[≠] (0:ℂ)] (fun z => (B.point z).comp φ) :=
    joint fun a => (A.germ_rep a).eq (B.germ_rep _) (DFunLike.congr_fun he a).symm
  refine ⟨V,B,?_⟩
  filter_upwards [hr] with z hh
  rw [hh]
  change Schemes.specMap _ ≫ enter U = (Schemes.specMap _ ≫ enter V) ≫ i
  rw [Schemes.spec_comp,Category.assoc,hφ,Category.assoc]

theorem descend (h : Meromorphic ((points i).comp f)) : Meromorphic f := by
  obtain ⟨U,A,hA⟩ := h
  let _ : Algebra.FiniteType ℂ (Op.ring U) := inferInstanceAs (Algebra.FiniteType ℂ (Op.chart U).ring)
  let p := FieldPoint.ofMap U A.germ
  have hm : p.center ∈ range i.left := by
    obtain ⟨z,hz,hv,hp⟩ := ((eventually_punctured c).and (hA.and (locally_closed U A i.left.isLocallyClosed_range))).exists
    apply hp.mp
    rw [← hv hz]
    exact ⟨Schemes.origin (f ⟨z,hz⟩),rfl⟩
  obtain ⟨V,B,hB⟩ := lifting i U A hm
  exact ⟨V,B,(hA.and hB).mono fun z hz ht => Schemes.along_inj i ((hz.1 ht).trans hz.2)⟩

end SharpPeriods.RelativeBetti.DiscMonodromy
