module

public import PeriodPurePotential.Maximum
public import PeriodPoincare.Primitive
public import PeriodAlgebraicBundleStokes.Reading

@[expose] public section

/-! # The holomorphic Poincaré lemma for a closed system of coefficients. -/

noncomputable section

open Set Function Filter
open scoped Topology Classical
namespace SharpPeriods.PurePotential
open AlgebraicBundleSheet
section Euler
variable {J : Type} [Fintype J]
variable {f : Vec J → ℂ} {x y : Vec J} (i : J)
open Poincare (euler)

def D (f : Vec J → ℂ) (x : Vec J) := fderiv ℂ f x (Pi.single i 1)

theorem derived (h : AnalyticAt ℂ f y) : AnalyticAt ℂ (D i f) y :=
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : Vec J)).analyticAt _).comp h.fderiv

theorem takes (h : AnalyticAt ℂ f y) (v : Vec J) :
    fderiv ℂ (D i f) y v = fderiv ℂ (fderiv ℂ f) y (Pi.single i 1) v := by
  let c := ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : Vec J)
  change fderiv ℂ (c ∘ fderiv ℂ f) y v = _
  rw [fderiv_comp _ c.differentiableAt h.fderiv.differentiableAt,c.fderiv]
  exact ((h.contDiffAt (n:=⊤)).isSymmSndFDerivAt le_top).eq _ _

theorem euler_derivative (h : AnalyticAt ℂ f y) :
    D i (euler x 1 f) y = euler x 2 (D i f) y := by
  have a := h.fderiv.differentiableAt.hasFDerivAt.clm_apply
    ((hasFDerivAt_id (𝕜:=ℂ) y).sub_const x)
  have e : euler x 1 f = (fun z => fderiv ℂ f z (id z - x)) + f := by
    ext; simp [euler]
  rw [e,D,(a.add h.differentiableAt.hasFDerivAt).fderiv,euler,takes _ h]
  simp [D,two_smul,add_comm,add_assoc]

theorem unique {g : Vec J → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (h : euler x 2 f =ᶠ[𝓝 x] euler x 2 g) : f =ᶠ[𝓝 x] g := by
  have a : euler x 2 (f-g) =ᶠ[𝓝 x] 0 := by
    filter_upwards [h,hf.eventually_analyticAt,hg.eventually_analyticAt] with z he p q
    simp only [euler,fderiv_sub p.differentiableAt q.differentiableAt,sub_apply,
      Pi.sub_apply,smul_sub,Pi.zero_apply] at *
    linear_combination he
  exact (Poincare.euler_unique 1
    ((hf.sub hg).eventually_analyticAt.mono fun _ h => h.differentiableAt) a).mono
      fun _ h => sub_eq_zero.mp h

end Euler

variable {J : Type} [Fintype J] (x : Vec J) (f : J → Vec J → ℂ)
open Poincare (euler)
def radial (y : Vec J) : ℂ := ∑ j,(y j-x j)*f j y

theorem diff_coord (y : Vec J) (j : J) : AnalyticAt ℂ (fun z : Vec J => z j-x j) y :=
  (contDiff_apply ℂ _ j).contDiffAt.analyticAt.sub analyticAt_const

theorem analytic {y : Vec J} (h : ∀ i,AnalyticAt ℂ (f i) y) : AnalyticAt ℂ (radial x f) y :=
  Finset.univ.analyticAt_fun_sum (fun j _ => (diff_coord x y j).mul (h j))

theorem radial_eq (y : Vec J) (h : ∀i,AnalyticAt ℂ (f i) y)
    (he : ∀i j,D i (f j) y=D j (f i) y) (i : J) :
    D i (radial x f) y = euler x 1 (f i) y := by
  have d (j : J) := (diff_coord x y j).differentiableAt
  have a (j : J) := (h j).differentiableAt
  have u (j : J) : D i (fun z => (z j-x j)*f j z) y =
      (y j-x j)*D j (f i) y + if j=i then f j y else 0 := by
    rw [← he,D,fderiv_fun_mul (d j) (a j),fderiv_sub_const,(hasFDerivAt_apply (𝕜:=ℂ) j y).fderiv]
    simp [Pi.single_apply,D]
  have e : (∑j,(y j-x j)*D j (f i) y)=fderiv ℂ (f i) y (y-x) :=
    AlgebraicBundleStokes.Analytic.expand (y-x) _
  unfold D radial
  rw [fderiv_fun_sum (fun j _ => (d j).fun_mul (a j)),sum_apply]
  change (∑j,D i (fun z => (z j-x j)*f j z) y) = _
  simp [u,Finset.sum_add_distrib,e,euler]

theorem primitive (h : ∀i,AnalyticAt ℂ (f i) x)
    (he : ∀i j,D i (f j) =ᶠ[𝓝 x] D j (f i)) :
    ∃g : Vec J → ℂ,AnalyticAt ℂ g x ∧ ∀ᶠy in 𝓝 x,∀i,D i g y=f i y := by
  choose v hv eq using fun i => Poincare.exists_euler 1 zero_lt_one (h i)
  have d (i j : J) : euler x 2 (D i (v j)) =ᶠ[𝓝 x] D i (f j) := by
    filter_upwards [(hv j).eventually_analyticAt,eventually_eventually_nhds.mpr (eq j)] with y hy e
    rw [← euler_derivative i hy,D,D,(show euler x 1 (v j) =ᶠ[𝓝 y] f j from e).fderiv_eq]
  have e (i j : J) : D i (v j) =ᶠ[𝓝 x] D j (v i) :=
    unique (derived i (hv j)) (derived j (hv i)) ((d i j).trans ((he i j).trans (d j i).symm))
  refine ⟨radial x v,analytic _ _ hv,?_⟩
  filter_upwards [eventually_all.mpr (fun i => (hv i).eventually_analyticAt),
    eventually_all.mpr (fun i => eventually_all.mpr (e i)),eventually_all.mpr eq] with y a b c i
  exact (radial_eq _ _ _ a b i).trans (c i)

end SharpPeriods.PurePotential
