module

public import Hilbert16.Interior.SceneReal

@[expose] public section

/-!
# Analytic functions of bounded algebraic base expressions

Equalities hold in the base filter, hence on open interval fibres.
This is important when differentiating with respect to the abscissa.
-/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Prepare

variable {α E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Generic α}

theorem real_limit {z : RealAt α} (hz : RealExpr U z) {l : ℝ}
    (hl : Tendsto z U.line (𝓝 l)) : Tendsto z U.base (𝓝 l) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have h := (hz.sub (RealExpr.const U b)).trace.lift_pos
      (((tendsto_order.mp hl).1 b hb).mono fun _ h => sub_pos.mpr h)
    exact h.mono fun _ h => sub_pos.mp h
  · intro b hb
    have h := ((RealExpr.const U b).sub hz).trace.lift_pos
      (((tendsto_order.mp hl).2 b hb).mono fun _ h => sub_pos.mpr h)
    exact h.mono fun _ h => sub_pos.mp h

theorem parameter_limit [FiniteDimensional ℝ E] (b : α → E) {l : E}
    (h : Tendsto (fun z : Line α => b z.1) U.line (𝓝 l)) :
    Tendsto (fun z : Line α => b z.1) U.base (𝓝 l) := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have ht := e.continuous.continuousAt.tendsto.comp h
  have ht' : Tendsto (fun z : Line α => e (b z.1)) U.base (𝓝 (e l)) :=
    tendsto_pi_nhds.mpr fun i => real_limit (RealExpr.parameter U (fun p => e (b p) i))
      (tendsto_pi_nhds.mp ht i)
  simpa [Function.comp_def] using e.symm.continuous.continuousAt.tendsto.comp ht'

structure Features (U : Generic α) (f : Line α → E) (l : E) where
  I : Type
  [count : Fintype I]
  x : Line α → I → ℝ
  p : I → ℝ
  controlled : ∀ i, RealExpr U (fun z => x z i)
  limit : Tendsto x U.base (𝓝 p)
  read : (I → ℝ) → E
  analytic : AnalyticAt ℝ read p
  at_point : read p = l
  equal : f =ᶠ[U.base] (fun z => read (x z))

attribute [instance] Features.count

def Bounded (U : Generic α) (f : Line α → E) (l : E) := Nonempty (Features U f l)

namespace Bounded
variable {f g : Line α → E} {u : Line α → F} {v : E → F} {a : E} {b : F}

theorem congr (h : Bounded U f a) (he : f =ᶠ[U.base] g) : Bounded U g a := by
  obtain ⟨A⟩ := h
  exact ⟨{A with equal := he.symm.trans A.equal}⟩

theorem tendsto (h : Bounded U f a) : Tendsto f U.base (𝓝 a) := by
  obtain ⟨A⟩ := h
  exact A.at_point ▸ (A.analytic.continuousAt.tendsto.comp A.limit).congr' A.equal.symm

theorem comp (h : Bounded U f a) (hv : AnalyticAt ℝ v a) :
    Bounded U (fun z => v (f z)) (v a) := by
  obtain ⟨A⟩ := h
  exact ⟨⟨A.I,A.x,A.p,A.controlled,A.limit,v ∘ A.read,hv.comp_of_eq A.analytic A.at_point,
    congrArg v A.at_point,A.equal.mono fun _ h => congrArg v h⟩⟩

theorem vector {ι : Type} [Fintype ι] {x : Line α → ι → ℝ} {p : ι → ℝ}
    (hx : ∀ i, RealExpr U (fun t => x t i)) (ht : Tendsto x U.line (𝓝 p)) : Bounded U x p :=
  ⟨⟨ι,x,p,hx,tendsto_pi_nhds.mpr fun i => real_limit (hx i) (tendsto_pi_nhds.mp ht i),
      id,analyticAt_id,rfl,.rfl⟩⟩

theorem expr {f : RealAt α} {a : ℝ} (h : RealExpr U f) (ht : Tendsto f U.line (𝓝 a)) :
    Bounded U f a := by
  have hh : Bounded U (fun z : Line α => fun _ : Unit => f z) (fun _ => a) :=
    vector (fun _ => h) (tendsto_pi_nhds.mpr fun _ => ht)
  exact hh.comp ((ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).analyticAt _)

theorem parameter [FiniteDimensional ℝ E] (b : α → E) {l : E}
    (h : Tendsto (fun z : Line α => b z.1) U.line (𝓝 l)) :
    Bounded U (fun z => b z.1) l := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have hv : Bounded U (fun z : Line α => e (b z.1)) (e l) :=
    vector (fun i => RealExpr.parameter U (fun p => e (b p) i))
      (e.continuous.continuousAt.tendsto.comp h)
  simpa using hv.comp (e.symm.analyticAt (e l))

theorem const (U : Generic α) (a : E) : Bounded U (fun _ => a) a :=
  ⟨⟨Empty,fun _ _ => 0,fun _ => 0,fun _ => .const U 0,tendsto_const_nhds,
     fun _ => a,analyticAt_const,rfl,.rfl⟩⟩

theorem pair (h : Bounded U f a) (k : Bounded U u b) :
    Bounded U (fun t => (f t,u t)) (a,b) := by
  obtain ⟨A⟩ := h
  obtain ⟨B⟩ := k
  let I := A.I ⊕ B.I
  let p : I → ℝ := Sum.elim A.p B.p
  let x : Line α → I → ℝ := fun t => Sum.elim (A.x t) (B.x t)
  have hv (i : I) : RealExpr U (fun t => x t i) := by
    cases i with
    | inl i => exact A.controlled i
    | inr i => exact B.controlled i
  have ht : Tendsto x U.base (𝓝 p) := tendsto_pi_nhds.mpr fun i => by
    cases i with
    | inl i => exact tendsto_pi_nhds.mp A.limit i
    | inr i => exact tendsto_pi_nhds.mp B.limit i
  have hA : AnalyticAt ℝ (fun w : I → ℝ => w ∘ Sum.inl) p := AnalyticAt.pi fun i =>
    (ContinuousLinearMap.proj (Sum.inl i : I) : (I → ℝ) →L[ℝ] ℝ).analyticAt p
  have hB : AnalyticAt ℝ (fun w : I → ℝ => w ∘ Sum.inr) p := AnalyticAt.pi fun i =>
    (ContinuousLinearMap.proj (Sum.inr i : I) : (I → ℝ) →L[ℝ] ℝ).analyticAt p
  exact ⟨⟨I,x,p,hv,ht,fun w => (A.read (w ∘ Sum.inl),B.read (w ∘ Sum.inr)),
    (A.analytic.comp_of_eq hA rfl).prod (B.analytic.comp_of_eq hB rfl),
    congrArg₂ Prod.mk A.at_point B.at_point,
    (A.equal.and B.equal).mono fun _ ⟨h,k⟩ => congrArg₂ Prod.mk h k⟩⟩

end Bounded
end Speissegger.Prepare
