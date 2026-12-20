module

public import PeriodAlgebraicBundleSheet.Coordinates

@[expose] public section

/-! # Analytic functions in local coordinates -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheet

open Filter Function AlgebraicBundleLine
open scoped Topology AffineRings
variable {I D : Type} [Fintype I] [TopologicalSpace D]
structure Domain (D I : Type) [TopologicalSpace D] where
  q : D → Vec I
  homeo : IsLocalHomeomorph q

namespace Domain
variable (A : Domain D I)
def Models (f : D → ℂ) (x : D) (g : Vec I → ℂ) := AnalyticAt ℂ g (A.q x) ∧ f =ᶠ[𝓝 x] g ∘ A.q

def holomorphic : Subalgebra ℂ (D → ℂ) where
  carrier := {f | ∀ x, ∃ g, A.Models f x g}
  add_mem' hf hk x := by
    obtain ⟨f,hf,hf'⟩ := hf x; obtain ⟨k,hk,hk'⟩ := hk x
    exact ⟨f+k,hf.add hk,hf'.add hk'⟩
  mul_mem' hf hk x := by
    obtain ⟨f,hf,hf'⟩ := hf x; obtain ⟨k,hk,hk'⟩ := hk x
    exact ⟨f*k,hf.mul hk,hf'.mul hk'⟩
  algebraMap_mem' b _ := ⟨fun _ => b,analyticAt_const,EventuallyEq.rfl⟩
  zero_mem' _ := ⟨0,analyticAt_const,EventuallyEq.rfl⟩
  one_mem' _ := ⟨1,analyticAt_const,EventuallyEq.rfl⟩

abbrev Scalar := ↥A.holomorphic
def atPoint (x : D) : A.Scalar →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : D => ℂ) x).comp A.holomorphic.val
def xCoord (i : I) : A.Scalar := ⟨fun x => A.q x i,fun _ =>
  ⟨fun v => v i,(contDiff_apply ℂ _ i).contDiffAt.analyticAt,EventuallyEq.rfl⟩⟩

variable {A} {x : D} {f : D → ℂ} {g h : Vec I → ℂ}
theorem Models.unique (p : A.Models f x g) (q : A.Models f x h) : g =ᶠ[𝓝 (A.q x)] h :=
  A.homeo.isOpenMap.nhds_le x (p.2.symm.trans q.2)

theorem Models.value (p : A.Models f x g) : f x = g (A.q x) := p.2.self_of_nhds
theorem Models.near (p : A.Models f x g) : ∀ᶠ y in 𝓝 x, A.Models f y g :=
  (A.homeo.continuous.continuousAt.tendsto.eventually p.1.eventually_analyticAt).and (eventually_eventually_nhds.mpr p.2)

variable (A)
def model (f : A.Scalar) (x : D) : Vec I → ℂ := (f.property x).choose
theorem models (f : A.Scalar) (x : D) : A.Models f.val x (A.model f x) := (f.property x).choose_spec
theorem continuous (f : A.Scalar) : Continuous f.val := continuous_iff_continuousAt.mpr fun x =>
  ((A.models f x).1.continuousAt.comp A.homeo.continuous.continuousAt).congr_of_eventuallyEq (A.models f x).2

def deriv (i : I) (f : A.Scalar) (x : D) := fderiv ℂ (A.model f x) (A.q x) (Pi.single i 1)
theorem deriv_eq {f : A.Scalar} (p : A.Models f.val x g) (i : I) :
    A.deriv i f x = fderiv ℂ g (A.q x) (Pi.single i 1) := by rw [deriv,((A.models _ _).unique p).fderiv_eq]

theorem derived {f : A.Scalar} (p : A.Models f.val x g) (i : I) :
    A.Models (A.deriv i f) x (fun v => fderiv ℂ g v (Pi.single i 1)) :=
  ⟨((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : Vec I)).analyticAt _).comp p.1.fderiv,
    p.near.mono (fun _ h => A.deriv_eq h i)⟩

def partial' (i : I) (f : A.Scalar) : A.Scalar := ⟨A.deriv i f,fun x => ⟨_,A.derived (A.models f x) i⟩⟩
theorem partial_eq {f : A.Scalar} (p : A.Models f.val x g) (i : I) :
    (A.partial' i f).val x = fderiv ℂ g (A.q x) (Pi.single i 1) := A.deriv_eq p i

end Domain

end SharpPeriods.AlgebraicBundleSheet


end

/-! ## The commuting analytic coframe -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheet

open Filter Function AlgebraicBundleLine
open scoped Topology AffineRings
variable {I D : Type} [Fintype I] [TopologicalSpace D]
namespace Domain
variable (A : Domain D I) (i : I)
theorem base (a : ℂ) : A.partial' i (algebraMap ℂ A.Scalar a) = 0 := by
  apply Subtype.ext
  funext x
  have h : A.Models (algebraMap ℂ A.Scalar a).val x (fun _ => a) := ⟨analyticAt_const,EventuallyEq.rfl⟩
  rw [A.partial_eq h]
  simp

theorem dual (j : I) : A.partial' i (A.xCoord j) = if i=j then 1 else 0 := by
  apply Subtype.ext
  funext x
  have h : A.Models (A.xCoord j).val x (fun v => v j) :=
    ⟨(contDiff_apply ℂ _ j).contDiffAt.analyticAt,EventuallyEq.rfl⟩
  rw [A.partial_eq h,(hasFDerivAt_apply (𝕜 := ℂ) j _).fderiv]
  by_cases e : i=j <;> simp [e,eq_comm]

def field : SharpPeriods.Lattice.RingDerivative A.Scalar where
  op := {
    toFun := A.partial' i
    map_zero' := by simpa using A.base i 0
    map_add' f g := by
      apply Subtype.ext
      funext x
      have hf := A.models f x
      have hg := A.models g x
      have h : A.Models (f+g).val x (A.model f x + A.model g x) := ⟨hf.1.add hg.1,hf.2.add hg.2⟩
      rw [A.partial_eq h,fderiv_add hf.1.differentiableAt hg.1.differentiableAt]
      rfl }
  product f g := by
    apply Subtype.ext
    funext x
    have hf := A.models f x
    have hg := A.models g x
    have h : A.Models (f*g).val x (A.model f x * A.model g x) := ⟨hf.1.mul hg.1,hf.2.mul hg.2⟩
    change (A.partial' i (f*g)).val x = A.deriv i f x * g.val x + f.val x * A.deriv i g x
    rw [A.partial_eq h,fderiv_mul hf.1.differentiableAt hg.1.differentiableAt,hf.value,hg.value]
    simp only [deriv,add_apply,smul_apply,smul_eq_mul]
    ring

theorem second (j : I) (f : A.Scalar) (x : D) :
    ((A.field i).op ((A.field j).op f)).val x =
    fderiv ℂ (fderiv ℂ (A.model f x)) (A.q x) (Pi.single i 1) (Pi.single j 1) := by
  let g := A.model f x
  let c := ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1 : Vec I)
  have h : A.Models (A.partial' j f).val x (c ∘ fderiv ℂ g) := A.derived (A.models f x) j
  change (A.partial' i (A.partial' j f)).val x = _
  rw [A.partial_eq h,fderiv_comp _ c.differentiableAt (A.models f x).1.fderiv.differentiableAt,c.fderiv]
  rfl

theorem commute : Cartan.commute A.field := by
  intro i j f
  apply Subtype.ext
  funext x
  rw [second,second]
  exact ((A.models f x).1.contDiffAt.isSymmSndFDerivAt le_top) _ _

def d : Module.End ℂ (AlgebraicBundleForms.Alt.Space I A.Scalar) := Forms.delta A.field A.base
def complex : AlgebraicBundleLine.Complex ℂ 0 := unmarked (K := ℂ) (E := AlgebraicBundleForms.Alt.Space I A.Scalar) A.d (by
  intro v
  exact Subtype.ext (Cartan.square A.commute v.val))
end Domain

end SharpPeriods.AlgebraicBundleSheet


end

/-! ## Analytification of the coordinate algebra on every open set -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheet

open Filter Function AlgebraicBundleLine
open scoped Topology AffineRings
variable {I D : Type} [Fintype I] [TopologicalSpace D]
variable {R : Type} [CommRing R] [Algebra ℂ R]
    (X : Sheet ℂ R I) {U : Set (Pt R)} (ho : IsOpen U)
def region : Domain U I := ⟨fun z => coords X z.val,(local_homeo X).comp ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph⟩

def algebraic : R →ₐ[ℂ] (region X ho).Scalar :=
  (AlgHom.pi (fun z : U => z.val)).codRestrict _ (by
    intro a x
    obtain ⟨T⟩ := inverse X x.val
    refine ⟨fun v => T.f v a,T.analytic a,?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually T.left] with y hy
    exact congrArg (fun φ : Pt R => φ a) hy.symm)

theorem coord (i) : algebraic X ho (X.frame.x i) = (region X ho).xCoord i := rfl

theorem derivative (i) (a : R) :
    ((region X ho).field i).op (algebraic X ho a) = algebraic X ho ((X.frame.frame i).op a) := by
  let f := algebraic X ho
  let A := region X ho
  let V := Spread.Cross.fromTarget f.toRingHom (A.field i)
  have hb (b : ℂ) : V.op (algebraMap ℂ R b) = 0 := by
    change (A.field _).op (f _) = 0
    rw [AlgHom.commutes]; exact A.base i b
  have he (j) : V.op (X.frame.x j) = if i=j then 1 else 0 := A.dual _ _
  have eq := X.frame.chain V hb a
  simp only [he,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte] at eq
  exact eq

def analytic : Map (Forms.total X.frame) (region X ho).complex :=
  ⟨Forms.lift (I := I) (algebraic X ho).toLinearMap, Forms.chain _ _ _ (derivative X ho)⟩

end SharpPeriods.AlgebraicBundleSheet
