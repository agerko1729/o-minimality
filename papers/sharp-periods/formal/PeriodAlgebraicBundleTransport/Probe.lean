module

public import PeriodAlgebraicBundleTransport.Window

@[expose] public section

/-! # Holomorphic probe equations for the integration functional -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTransport

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
open AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization AlgebraicBundleSheet
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} {S : Rings K G}
    [∀i,Algebra.Smooth K (S.R i)] {k : ℕ} (A : Ready S k)

open scoped AffineRings Topology
variable {E : S.Presentation} {O : Set (Pt K)} {w : Pt K → Fin A.r → ℂ}

open Filter SharpLN.LN Horizontal
open scoped Matrix

variable [Algebra.Smooth ℂ K] (O : Set (Pt K)) (hO : IsOpen O) (b : Section S k) (h : Parallel S O k b)
    {l : ℕ} (q : Space l → Pt K) (x : Space l)
def scalar (c : K) := fun s => q s c
def response (j : Fin A.r) := fun s => row A b (q s) j
def rate (j : Fin A.r) (v : Space l) :=
  ∑ i,fderiv ℂ (scalar q (A.D.x i)) x v * ∑ a,q x (matrix A i j a) * row A b (q x) a
include hO h in
theorem probe (hc : ContinuousAt q x) (hx : q x∈O) (ha : ∀c,AnalyticAt ℂ (scalar q c) x) (j) :
    AnalyticAt ℂ (response A b q j) x ∧ ∀ v,
      fderiv ℂ (response A b q j) x v = rate A b q x j v := by
  obtain ⟨C,hC⟩ := Window.exists_window A.D (q x) hO hx
  have hb : Parallel S C.region k b := fun y z γ hγ => h y z γ (fun t => hC (hγ t))
  obtain ⟨u,hu,he⟩ := Window.horizontal A C b hb
  let t := Window.coord (p := q x) A ∘ q
  have hh : t x ∈ C.Q.domain := C.inside C.origin
  let f := fun s => u s j
  have ht : AnalyticAt ℂ t x := analyticAt_pi_iff.mpr fun i => (ha _).sub analyticAt_const
  have hf : AnalyticAt ℂ f (t x) := hu.1 j _ hh
  have hq : response A b q j =ᶠ[𝓝 x] f ∘ t :=
    (hc.eventually (C.isOpen.eventually_mem C.origin)).mono fun s hs => congrFun (he _ hs) j
  refine ⟨(hf.comp ht).congr hq.symm,fun v => ?_⟩
  rw [hq.fderiv_eq,fderiv_comp x hf.differentiableAt ht.differentiableAt,ContinuousLinearMap.comp_apply,Flow.expansion]
  unfold rate
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc' : fderiv ℂ t x v i = fderiv ℂ (scalar q (A.D.x i)) x v := by
    have e := fderiv_apply ht.differentiableAt i
    change fderiv ℂ (fun y => scalar q (A.D.x i) y - q x (A.D.x i)) x = _ at e
    rw [fderiv_sub_const] at e
    exact (DFunLike.congr_fun e v).symm
  rw [hc'];congr 1
  have e := congrFun (hu.2 i (t x) hh) j
  change direction i f (t x) = _
  refine e.trans ?_
  change (∑a,C.Q.val (matrix A i j a) (t x) * u (t x) a) = _
  refine Finset.sum_congr rfl fun a _ => ?_
  exact congrArg₂ (·*·) (C.value C.origin _) (congrFun (he _ C.origin).symm a)

end SharpPeriods.AlgebraicBundleTransport


end

/-! ## Horizontality for the algebraic sheaf of free Gauss–Manin sections -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTransport

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
open AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization AlgebraicBundleSheet
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} {S : Rings K G}
    [∀i,Algebra.Smooth K (S.R i)] {k : ℕ} (A : Ready S k)

open scoped AffineRings Topology
variable {E : S.Presentation} {O : Set (Pt K)} {w : Pt K → Fin A.r → ℂ}

open Filter SharpLN.LN Horizontal
open scoped Matrix

open scoped Schemes
variable [Algebra.Smooth ℂ K] (O : Set (Pt K)) (hO : IsOpen O) (b : Section S k) (h : Parallel S O k b)
set_option maxHeartbeats 1500000 in
include hO h in
theorem solves : FreeConnection.Solves A.D (connection A) (FreeConnection.read ⁻¹' O)
    (fun x => A.row (FreeConnection.read x) (b (FreeConnection.read x))) := by
  intro l p x hp hx j
  let q : Space l → Pt K := FreeConnection.read ∘ p
  have heq : Continuous (FreeConnection.read (A := K)) := (Schemes.affineHomeo K).symm.continuous
  have hc : ContinuousAt q x := heq.continuousAt.comp hp.continuous
  obtain ⟨ha,he⟩ := probe A O hO b h q x hc hx (FreeConnection.analytic p x hp) j
  refine ⟨ha,fun v => (he v).trans ?_⟩
  unfold rate FreeConnection.slope FreeConnection.value
  rw [show FreeConnection.standard K A.r j = Pi.single j 1 from Pi.basisFun_apply _ _ _]
  simp only [AlgebraicBundleRealization.derivative]
  rfl

end SharpPeriods.AlgebraicBundleTransport
