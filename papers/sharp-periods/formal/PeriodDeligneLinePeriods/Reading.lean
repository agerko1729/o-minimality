module

public import PeriodDeligneLineBetti
public import PeriodPathIntegral
public import PeriodMarkedLine.Forms

@[expose] public section

/-! # The logarithmic integral of any algebraic unit on tame arcs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLinePeriods
open DeRham DeligneLine Cycles.Chains AlgebraicBundleSheet AlgebraicBundleStokes
open MeasureTheory Filter
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] (E : Emb R) (U : Set (Pt R))

theorem param (t : unitInterval) : asDelta (PathIntegral.axis t.val)=PathCocycles.param t := by
  have e : PathIntegral.axis t.val∈Cycles.simplex 1 := by
    change t.val∈PathIntegral.axis ⁻¹' Cycles.simplex 1
    rw [PathIntegral.interval];exact t.prop
  rw [asDelta_mem e]
  apply Convexity.StdSimplex.homeomorphI.injective
  apply Subtype.ext
  rw [show Convexity.StdSimplex.homeomorphI (PathCocycles.param t)=t from PathCocycles.time_param t,
    Convexity.StdSimplex.homeomorphI_apply_coe,enter_weights]
  rfl

theorem empty (x : Sample ℂ R ℂ 0) (u : R) : x.read (fn ℂ R u)=x.point u := by
  change x.read (u • symbol ℂ Fin.elim0)=_
  rw [Sample.read_scale,Sample.read_symbol]
  change x.point u * Matrix.det (Matrix.of (x.tangent ∘ Fin.elim0)) = _
  rw [Matrix.det_fin_zero,mul_one]

theorem one (x : Sample ℂ R ℂ 1) (a b : R) :
    x.read (line ℂ R a b)=x.point b * x.tangent a 0 := by
  change x.read (b • symbol ℂ (fun _ => a))=_
  rw [Sample.read_scale,Sample.read_symbol]
  change x.point b * Matrix.det (Matrix.of (fun _ => x.tangent a))=_
  rw [Matrix.det_fin_one];rfl

def path (u : R) (σ : Simp (Pt R) 1) : PathCocycles.Arc ℂ :=
  (⟨fun z => z u,AffineRings.continuous_eval u⟩ : C(Pt R,ℂ)).comp (σ.comp PathCocycles.param)

theorem pointReading (u : R) (σ : AlgebraicBundleCompare.simplex E U 0) :
    AlgebraicBundleCompare.read E U 0 (fn ℂ R u) σ = σ.val (asDelta 0) u := by
  let g := sample ((AlgebraicBundleSheet.frame E).map.comp σ.val)
  have e : g = (fun _ => g 0) := funext fun a => congrArg g (Subsingleton.elim a 0)
  let t : Intrinsic.Test ((AlgebraicBundleSheet.frame E).map '' U) 0 :=
    ⟨g,0,by rw [e];exact contDiffAt_const,Eventually.of_forall fun y => ⟨_,σ.prop.1 _,rfl⟩⟩
  change (∫x in Cycles.simplex 0,Cycles.density g _ x)=_
  rw [Cycles.integral_zero_simplex]
  refine ((Integral.good _ _).value t).trans ?_
  rw [empty,Hartshorne.Reads.point_apply]
  exact E.value_store _ _

theorem logReading (u v : R) (e : v*u=1) (σ : AlgebraicBundleCompare.simplex E U 1) :
    AlgebraicBundleCompare.read E U 1 (line ℂ R u v) σ =
      PathCocycles.increment (path u σ.val) := by
  let g := sample ((AlgebraicBundleSheet.frame E).map.comp σ.val)
  let F := E.value u
  let A := fderiv ℝ F
  have hF : ContDiff ℝ 2 F := (E.polynomial u).smooth
  have hw : ∀ x : Pt R,x v * x u=1 := fun x => by rw [← map_mul,e,map_one]
  have hne : ∀x:Pt R,x u≠0 := fun x z => by
    have h := hw x
    rw [z,mul_zero] at h
    exact zero_ne_one h
  obtain ⟨d,h⟩ := σ.prop.2
  have a : ContinuousOn A (g '' Cycles.simplex 1) := (hF.continuous_fderiv (by norm_num)).continuousOn
  have b : ∀x∈g '' Cycles.simplex 1,HasFDerivAt F (A x) x := fun x _ =>
    (hF.differentiable (by norm_num) x).hasFDerivAt
  have f : ∀t:unitInterval, F (g (PathIntegral.axis t.val)) = path u σ.val t := by
    intro t
    change E.value u (E.store (σ.val (asDelta _)))=_
    rw [E.value_store,param];rfl
  rw [← (PathIntegral.smooth h (sample_continuous _) F A a b _ (fun _ => hne _) f).2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Cycles.analytic_ae h),
    ae_restrict_mem (Cycles.compact_simplex 1).isClosed.measurableSet] with x hx he
  let s : Intrinsic.Test ((AlgebraicBundleSheet.frame E).map '' U) 1 :=
    ⟨g,x,hx he,Eventually.of_forall fun y => ⟨_,σ.prop.1 _,rfl⟩⟩
  refine ((Integral.good _ _).value s).trans ?_
  rw [one,Hartshorne.Reads.point_apply]
  change E.value v (g x) * fderiv ℝ (F ∘ g) x (Cycles.frame 1 0) =
    A (g x) (fderiv ℝ g x (Cycles.frame 1 0)) / F (g x)
  rw [fderiv_comp _ (hF.differentiable (by norm_num) _) ((hx he).differentiableAt (by simp))]
  have eq : E.value v (g x)=(F (g x))⁻¹ := by
    change E.value v (E.store _)=(E.value u (E.store _))⁻¹
    rw [E.value_store,E.value_store]
    exact eq_inv_of_mul_eq_one_left (hw _)
  rw [eq,div_eq_mul_inv,mul_comm];rfl

end SharpPeriods.DeligneLinePeriods


end

/-! ## A criterion for comparison with all ordinary singular cycles -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLinePeriods

open AlgebraicBundleDiagram Cycles.Chains
variable {G : Diagram.Shape} (S : Rings ℂ G) (A : S.Presentation) (k : ℕ)
  (x : S.absolute.Z) (f : S.space.Total →ₗ[ℂ] ℂ) (t : Evaluation.Dual S.space k)

theorem criterion
    (hz : ∀z:S.space.cycles k, f z.val=t (S.space.classOf k z))
    (he : (S.integrate A).total.f x.val =
      (S.restrict A).total.f ((Evaluation.P _ S.square).part k (Evaluation.encode S.square f))) :
    S.read A k (S.absolute.cls x)=t := by
  let D := S.space
  let h := S.square
  let u := Evaluation.encode h f
  have hu : S.singular.d ((Evaluation.P D h).part k u)=0 := by
    rw [Grade.succ]
    apply Evaluation.detect
    intro v hv
    let z : D.cycles k := ⟨D.diff v,D.complex h k ⟨v,hv,rfl⟩⟩
    rw [Evaluation.boundary h _ k hv,Evaluation.reads h _ _ (D.diff_grade hv)]
    exact (hz z).trans (((congrArg t ((D.class_zero k).mpr ⟨v,hv,rfl⟩)).trans (map_zero t)))
  let y : S.singular.Z := ⟨_,hu⟩
  have g : S.comparison A (S.absolute.cls x)=S.singular.cls y := by
    apply (S.captures A).1
    rw [S.determines]
    exact congrArg ((S.tame A).total S.square).cls (Subtype.ext he)
  change Evaluation.pairing S.square k (S.comparison A (S.absolute.cls x))=t
  rw [g]
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := Evaluation.onto D k v
  exact (Evaluation.marked h u k w.prop.1).trans ((Evaluation.reads h k f w.prop.1).trans (hz w))

end SharpPeriods.DeligneLinePeriods


end

/-! ## Pairing a path cocycle with an arbitrary relative singular cycle -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLinePeriods

open CategoryTheory RelativeBetti Cycles.Chains Cycles.Transport
variable {X : TopCat.{0}} (A : Set X) (u : PathCocycles.Arc X → ℂ)
    (h : PathHomology.Cocycle (pair A) u)

def arcValue : Chain X 1 →ₗ[ℂ] ℂ := extend fun σ : Simp X 1 => u (σ.comp PathCocycles.param)

include h in
theorem arcValue_eq (z : Chain X 1) :
    PathHomology.integrate (pair A) ℂ u (rel A 1 z) = arcValue u z := by
  rw [← sum_atoms z];simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [arcValue,extend_atom,rel,LinearMap.comp_apply,encode_atom]
  let T := pair A
  let c : Zero.edge (singularPair T) := (simplexEquiv X 1).symm σ
  have e : (PathHomology.edges T) c = σ.comp PathCocycles.param :=
    congrArg (fun v : Simp X 1 => v.comp PathCocycles.param) ((simplexEquiv X 1).apply_symm_apply σ)
  rw [← e,← PathHomology.arc_eq T ℂ u h.relative,PathHomology.arc,(PathHomology.edges T).symm_apply_apply]
  rfl

theorem arc_period {v : Cycles.Chains.H A 1} {x : Chain X 1}
    (e : Represents A 1 x v) : PathHomology.period (pair A) ℂ h v = arcValue u x := by
  let T := Scalar.short ℂ (pair A) 1
  have hp : T.pOpcycles (rel A 1 x) = T.homologyι v := e
  have he : T.g (rel A 1 x)=0 := by
    have g := ConcreteCategory.congr_hom T.p_fromOpcycles (rel A 1 x)
    exact g.symm.trans ((congrArg T.fromOpcycles hp).trans
      (ConcreteCategory.congr_hom T.homologyι_comp_fromOpcycles v))
  let z : Kronecker.Closed T := ⟨_,he⟩
  have ex : Kronecker.cls T z = v := by
    apply (ModuleCat.mono_iff_injective T.homologyι).mp inferInstance
    rw [Kronecker.cls_eq,← hp]
    exact (ConcreteCategory.congr_hom T.homology_π_ι (T.moduleCatCyclesIso.inv z)).trans
      (congrArg T.pOpcycles (ConcreteCategory.congr_hom T.moduleCatCyclesIso_inv_iCycles z))
  rw [← ex]
  exact (PathHomology.evaluate (pair A) ℂ h z).trans (arcValue_eq A u h x)

end SharpPeriods.DeligneLinePeriods
