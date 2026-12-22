module

public import Speissegger.Subanalytic.Monomial

@[expose] public section

/-! # Analytic functions of finitely many bounded monomials -/

noncomputable section
open Filter Set
open scoped Topology
namespace Speissegger.Subanalytic

variable {X E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Place X} {K : Algebra P} {w : X → ℝ}

def Feature (K : Algebra P) (w f : X → ℝ) := ∃ c r, K.mem c ∧ f = mon w c r

theorem Feature.base {f : X → ℝ} (hf : K.mem f) : Feature K w f :=
  ⟨f,0,hf,(mon_zero ..).symm⟩

structure Profile (K : Algebra P) (w : X → ℝ) (f : X → E) (l : E) where
  I : Type
  [count : Fintype I]
  x : X → I → ℝ
  p : I → ℝ
  controlled : ∀ i, Feature K w (fun z => x z i)
  limit : Tendsto x P.l (𝓝 p)
  read : (I → ℝ) → E
  analytic : AnalyticAt ℝ read p
  at_point : read p = l
  equal : f =ᶠ[P.l] (fun z => read (x z))

attribute [instance] Profile.count

def Profiled (K : Algebra P) (w : X → ℝ) (f : X → E) (l : E) := Nonempty (Profile K w f l)

namespace Profiled
variable {f g : X → E} {u : X → F} {v : E → F} {a : E} {b : F}

theorem congr (h : Profiled K w f a) (he : f =ᶠ[P.l] g) : Profiled K w g a := by
  obtain ⟨A⟩ := h
  exact ⟨{A with equal := he.symm.trans A.equal}⟩

theorem tendsto (h : Profiled K w f a) : Tendsto f P.l (𝓝 a) := by
  obtain ⟨A⟩ := h
  exact A.at_point ▸ (A.analytic.continuousAt.tendsto.comp A.limit).congr' A.equal.symm

theorem comp (h : Profiled K w f a) (hv : AnalyticAt ℝ v a) :
    Profiled K w (fun z => v (f z)) (v a) := by
  obtain ⟨A⟩ := h
  exact ⟨⟨A.I,A.x,A.p,A.controlled,A.limit,v ∘ A.read,hv.comp_of_eq A.analytic A.at_point,
    congrArg v A.at_point,A.equal.mono fun _ h => congrArg v h⟩⟩

theorem vector {ι : Type} [Fintype ι] {x : X → ι → ℝ} {p : ι → ℝ}
    (hx : ∀ i, Feature K w (fun t => x t i)) (ht : Tendsto x P.l (𝓝 p)) : Profiled K w x p :=
  ⟨⟨ι,x,p,hx,ht,
      id,analyticAt_id,rfl,.rfl⟩⟩

theorem feature {f : X → ℝ} {a : ℝ} (h : Feature K w f) (ht : Tendsto f P.l (𝓝 a)) :
    Profiled K w f a := by
  have hh : Profiled K w (fun z : X => fun _ : Unit => f z) (fun _ => a) :=
    vector (fun _ => h) (tendsto_pi_nhds.mpr fun _ => ht)
  exact hh.comp ((ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).analyticAt _)

theorem base {f : X → ℝ} {a : ℝ} (h : K.mem f) (ht : Tendsto f P.l (𝓝 a)) :
    Profiled K w f a := feature (.base h) ht

theorem mono {f : X → ℝ} {a : ℝ} {q : ℚ} (h : K.mem f)
    (ht : Tendsto (mon w f q) P.l (𝓝 a)) : Profiled K w (mon w f q) a :=
  feature ⟨f,q,h,rfl⟩ ht

theorem maps [FiniteDimensional ℝ E] (h : K.Maps f) (ht : Tendsto f P.l (𝓝 a)) :
    Profiled K w f a := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have hh : Profiled K w (fun z : X => e (f z)) (e a) :=
    vector (fun i => .base (h ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)))
      (e.continuous.continuousAt.tendsto.comp ht)
  simpa using hh.comp (e.symm.analyticAt (e a))

theorem const (K : Algebra P) (w : X → ℝ) (a : E) : Profiled K w (fun _ => a) a :=
  ⟨⟨Empty,fun _ _ => 0,fun _ => 0,fun _ => .base (K.const 0),tendsto_const_nhds,
     fun _ => a,analyticAt_const,rfl,.rfl⟩⟩

theorem pair (h : Profiled K w f a) (k : Profiled K w u b) :
    Profiled K w (fun t => (f t,u t)) (a,b) := by
  obtain ⟨A⟩ := h
  obtain ⟨B⟩ := k
  let I := A.I ⊕ B.I
  let p : I → ℝ := Sum.elim A.p B.p
  let x : X → I → ℝ := fun t => Sum.elim (A.x t) (B.x t)
  have hv (i : I) : Feature K w (fun t => x t i) := by
    cases i with
    | inl i => exact A.controlled i
    | inr i => exact B.controlled i
  have ht : Tendsto x P.l (𝓝 p) := tendsto_pi_nhds.mpr fun i => by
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

end Profiled
variable {ι : Type} [Fintype ι]

theorem Profiled.pi {f : X → ι → ℝ} {p : ι → ℝ}
    (h : ∀ i, Profiled K w (fun z => f z i) (p i)) : Profiled K w f p := by
  classical
  let A := fun i => (h i).some
  let I := Σ i, (A i).I
  let x : X → I → ℝ := fun z j => (A j.1).x z j.2
  let q : I → ℝ := fun j => (A j.1).p j.2
  let read : (I → ℝ) → ι → ℝ := fun w i => (A i).read (fun j => w ⟨i,j⟩)
  have hx : ∀ j, Feature K w (fun z => x z j) := fun j => (A j.1).controlled j.2
  have ht : Tendsto x P.l (𝓝 q) := tendsto_pi_nhds.mpr fun j =>
    tendsto_pi_nhds.mp (A j.1).limit j.2
  have hr : AnalyticAt ℝ read q := by
    refine AnalyticAt.pi fun i => ?_
    have hj : AnalyticAt ℝ (fun w : I → ℝ => fun j : (A i).I => w ⟨i,j⟩) q :=
      AnalyticAt.pi fun j => (ContinuousLinearMap.proj (⟨i,j⟩ : I) :
        (I → ℝ) →L[ℝ] ℝ).analyticAt q
    exact (A i).analytic.comp_of_eq hj rfl
  have he := eventually_all.mpr fun i => (A i).equal
  exact ⟨⟨I,x,q,hx,ht,read,hr,funext fun i => (A i).at_point,he.mono fun _ h => funext h⟩⟩

theorem Profiled.component {f : X → ι → ℝ} {p : ι → ℝ}
    (h : Profiled K w f p) (i : ι) : Profiled K w (fun z => f z i) (p i) :=
  h.comp ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt _)

variable {f g : X → ℝ} {a b : ℝ}

namespace Profiled

theorem add (h : Profiled K w f a) (k : Profiled K w g b) : Profiled K w (f+g) (a+b) :=
  (h.pair k).comp (v := fun z : ℝ × ℝ => z.1+z.2) (analyticAt_fst.add analyticAt_snd)

theorem sub (h : Profiled K w f a) (k : Profiled K w g b) : Profiled K w (f-g) (a-b) :=
  (h.pair k).comp (v := fun z : ℝ × ℝ => z.1-z.2) (analyticAt_fst.sub analyticAt_snd)

theorem mul (h : Profiled K w f a) (k : Profiled K w g b) : Profiled K w (f*g) (a*b) :=
  (h.pair k).comp (v := fun z : ℝ × ℝ => z.1*z.2) (analyticAt_fst.mul analyticAt_snd)

theorem div (h : Profiled K w f a) (k : Profiled K w g b) (hb : b ≠ 0) : Profiled K w (f/g) (a/b) :=
  (h.pair k).comp (v := fun z : ℝ × ℝ => z.1/z.2) (analyticAt_fst.div analyticAt_snd hb)

end Profiled

end Speissegger.Subanalytic
