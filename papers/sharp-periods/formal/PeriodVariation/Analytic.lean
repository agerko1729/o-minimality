module

public import PeriodVariation.Reading
public import PeriodVariation.Coordinates
public import PeriodVariation.Equation
public import PeriodGeometry.Directions

@[expose] public section

/-! # Reading points and tangents over the preimage of a slice -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Sheet

local instance (priority := high) {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ} (A : Covering m K)
    (i : Cech.Index m) : Algebra ℂ ((absolute A).ring i) := (absolute A).alg i

variable {K : Type} [CommRing K] [Algebra ℂ K] {m k : ℕ} {A : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    (E : Layout A.cochains) (U : Set E.base.Ambient) {κ : Type}
    (w : E.base.Ambient → κ → ℂ) (hw : Smooth E U w)
    (i : (shape m).Node) {q n : ℕ}
    (f : Intrinsic.Test (range ((coords E U).place 0 i)) q) (v : Fin n → RealSpace q)

def probe := (realization E U w hw).sample (mem_univ (0:E.base.Ambient)) f v

def track := param E i ∘ f.map

theorem stays : ∀ᶠ y in 𝓝 f.point, track E U i f y ∈ U := by
  exact f.enters.mono fun _ hx => ((range_place E U i 0).subset hx).2

theorem start : track E U i f f.point ∈ U := (stays E U i f).self_of_nhds

theorem differentiable_track : DifferentiableAt ℝ (track E U i f) f.point :=
  ((E.base.pre_smooth _ _).contDiffAt.comp f.point (f.smooth.of_le le_top)).differentiableAt (by simp)

variable (b : (varied A κ).ring i) (a : E.base.Ambient → ℂ)
    (h : ∀ x (hx : x ∈ locus E U i), point E U w i x hx b = a (param E i x))

include h in
theorem comparison :
    (probe E U w hw i f v).point b = a (track E U i f f.point) ∧
    ∀ j, (probe E U w hw i f v).tangent b j = fderiv ℝ (a ∘ track E U i f) f.point (v j) := by
  have he : slice (value E U w i) 0 b ∘ f.map =ᶠ[𝓝 f.point] a ∘ track E U i f := by
    filter_upwards [f.enters] with y hy
    have hl := (range_place E U i 0).subset hy
    exact (at_point E U w i hl _ _).trans (h _ hl)
  refine ⟨?_,fun j => ?_⟩
  · exact ((reads E U w hw i 0).point_apply f v b).trans he.self_of_nhds
  · exact congrArg (fun D : RealSpace q →L[ℝ] ℂ => D (v j)) he.fderiv_eq

def inclusion (A : Covering m K) (i : Index m) : K →ₐ[ℂ] (absolute A).ring i :=
  { algebraMap K (A.ring i) with commutes' := fun _ => rfl }

def onBase := (restrictSample (absolute A) i (probe E U w hw i f v)).comp (inclusion A i)

theorem on_base (c : K) :
    (onBase E U w hw i f v).point c = E.base.value c (track E U i f f.point) ∧
    ∀ j, (onBase E U w hw i f v).tangent c j = fderiv ℝ (E.base.value c ∘ track E U i f) f.point (v j) := by
  refine comparison E U w hw i f v (MvPolynomial.C (coefficient A c i)) _ fun x hx => ?_
  exact (point_C E U w i hx _).trans (E.base.base_value _ _ _ _ (at_param E U i hx) c)

theorem on_weight (l : κ) :
    (probe E U w hw i f v).point (MvPolynomial.X l) = w (track E U i f f.point) l ∧
    ∀ j, (probe E U w hw i f v).tangent (MvPolynomial.X l) j =
      fderiv ℝ ((fun z => w z l) ∘ track E U i f) f.point (v j) :=
  comparison E U w hw i f v (MvPolynomial.X l) (fun z => w z l) (fun _ hx => point_X E U w i hx l)

end SharpPeriods.Variation.Sheet


end

/-! # The tangent of an arbitrary test germ on a coordinate slice -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Sheet

local instance (priority := high) {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ} (A : Covering m K)
    (i : Cech.Index m) : Algebra ℂ ((absolute A).ring i) := (absolute A).alg i

variable {K : Type} [CommRing K] [Algebra ℂ K] {m l : ℕ} {A : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    (E : Layout A.cochains) (U : Set E.base.Ambient) {κ : Type}
    (w : E.base.Ambient → κ → ℂ) (hw : Smooth E U w)
    (i : (shape m).Node) {q n : ℕ}
    (f : Intrinsic.Test (range ((coords E U).place 0 i)) q) (v : Fin (n+1) → RealSpace q)
    {t : Fin l → K} {d : Fin l → Derivation ℂ K K} (a : Fin l)

variable (hc : column E.base U t a)

include hc in
theorem stops (j : Fin l) (hj : j ≠ a) : (onBase E U w hw i f v).tangent (t j) = 0 := by
  funext b
  have he : E.base.value (t j) ∘ track E U i f =ᶠ[𝓝 f.point]
      fun _ => E.base.value (t j) (track E U i f f.point) :=
    (stays E U i f).mono fun y hy => hc j hj _ hy _ (start E U i f)
  rw [(on_base E U w hw i f v _).2 b,he.fderiv_eq,fderiv_const_apply]
  rfl

include hc in
theorem follows (hr : Coordinates t d) (hl : U ⊆ E.base.locus ⊥) :
    Follows (d:=d a) (t a) i (restrictSample (absolute A) i (probe E U w hw i f v)) := by
  let S := onBase E U w hw i f v
  let p := E.base.point (hl (start E U i f))
  have hp (c) : S.point c = p c :=
    (on_base E U w hw i f v c).1.trans (E.base.point_value _ _).symm
  intro c
  funext b
  change S.tangent c b = S.point (d a c) * S.tangent (t a) b
  rw [hp]
  refine hr.tangent p (fun x => S.tangent x b) (fun x => congrFun (S.base x) b)
    (fun x y => congrFun (S.add x y) b) ?_ a (fun j hj => congrFun (stops E U w hw i f v a hc j hj) b) c
  intro x y
  rw [← hp,← hp]
  exact congrFun (S.mul x y) b

end SharpPeriods.Variation.Sheet


end

/-! # Holomorphic coordinate functions tested on real smooth germs -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Sheet

local instance (priority := high) {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ} (A : Covering m K)
    (i : Cech.Index m) : Algebra ℂ ((absolute A).ring i) := (absolute A).alg i

variable {K : Type} [CommRing K] [Algebra ℂ K] {l : ℕ} (B : Affine K) (t : Fin l → K)

variable {m : ℕ} {A : Covering m K} [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    (E : Layout A.cochains) (U : Set E.base.Ambient) {κ : Type}
    (W : Space l → κ → ℂ) (hW : ∀ y ∈ U, ∀ j, AnalyticAt ℂ (fun z => W z j) (position E.base t y))

abbrev weight := W ∘ position E.base t

omit [∀ i, IsScalarTower ℂ K (A.ring i)] in
include hW in
theorem smooth_weight : Smooth E U (weight t E W) := fun y hy j =>
  ((hW y hy j).restrictScalars (𝕜:=ℝ)).contDiffAt.comp y (smooth_position E.base t).contDiffAt

variable (w : E.base.Ambient → κ → ℂ) (hw : Smooth E U w)
    (i : (shape m).Node) {q n : ℕ}
    (f : Intrinsic.Test (range ((coords E U).place 0 i)) q) (v : Fin (n+1) → RealSpace q)
    (a : Fin l) (hc : column E.base U t a)

abbrev course := position E.base t ∘ track E U i f

theorem differentiable_course : DifferentiableAt ℝ (course t E U i f) f.point :=
  ((smooth_position E.base t).contDiffAt.differentiableAt (by simp)).comp f.point (differentiable_track E U i f)

include hc in
theorem velocity (b : Fin (n+1)) :
    fderiv ℝ (course t E U i f) f.point (v b) =
      (onBase E U w hw i f v).tangent (t a) b • (Pi.single a 1 : Space l) := by
  funext j
  have he := (ContinuousLinearMap.proj j : Space l →L[ℝ] ℂ).hasFDerivAt.comp f.point
    (differentiable_course t E U i f).hasFDerivAt
  have h : fderiv ℝ (course t E U i f) f.point (v b) j = (onBase E U w hw i f v).tangent (t j) b := by
    rw [(on_base E U w hw i f v _).2 b]
    exact congrArg (fun D : RealSpace q →L[ℝ] ℂ => D (v b)) he.fderiv.symm
  rw [h,Pi.smul_apply]
  by_cases e : j = a
  · simp [e]
  · simp [e,stops E U w hw i f v a hc j e]

variable (h : Smooth E U (weight t E W))

include hc hW in
theorem weight_rate (j : κ) :
    (probe E U (weight t E W) h i f v).tangent (MvPolynomial.X j) =
      Horizontal.direction a (fun x => W x j) (course t E U i f f.point) •
        (onBase E U (weight t E W) h i f v).tangent (t a) := by
  funext b
  rw [(on_weight E U _ h i f v j).2 b]
  have he := ((hW _ (start E U i f) j).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp f.point
    (differentiable_course t E U i f).hasFDerivAt
  change fderiv ℝ ((fun x => W x j) ∘ course t E U i f) f.point (v b) = _
  rw [he.fderiv,ContinuousLinearMap.comp_apply,velocity t E U _ h i f v a hc b]
  change fderiv ℂ (fun x => W x j) _ (_ • _) = _
  rw [map_smul]
  exact mul_comm _ _

end SharpPeriods.Variation.Sheet


end

/-! # A dual horizontal section annihilates the absolute coboundary -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Sheet

local instance (priority := high) {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ} (A : Covering m K)
    (i : Cech.Index m) : Algebra ℂ ((absolute A).ring i) := (absolute A).alg i

variable {K : Type} [CommRing K] [Algebra ℂ K] {m l : ℕ} {A : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    (E : Layout A.cochains) (U : Set E.base.Ambient) {κ : Type} [Fintype κ]
    {t : Fin l → K} {d : Fin l → Derivation ℂ K K} (hr : Coordinates t d)
    (a : Fin l) (hc : column E.base U t a) (hl : U ⊆ E.base.locus ⊥)
    (M : κ → κ → K) (W : Space l → κ → ℂ)

def Adjoint (t : Fin l → K) := ∀ s ∈ U, ∀ j,
    Horizontal.direction a (fun x => W x j) (position E.base t s) =
      -∑ b,W (position E.base t s) b * E.base.value (M b j) s

variable (hW : ∀ y ∈ U, ∀ j, AnalyticAt ℂ (fun z => W z j) (position E.base t y))
    (he : Adjoint E U a M W t) (h : Smooth E U (weight t E W))

include hr hc hl hW he in
theorem evolves (i : (shape m).Node) {q n : ℕ}
    (f : Intrinsic.Test (range ((coords E U).place 0 i)) q) (v : Fin (n+1) → RealSpace q) :
    evolution i (probe E U (weight t E W) h i f v) (d a) (t a) M := by
  let p := track E U i f f.point
  refine ⟨follows E U _ h i f v a hc hr hl,fun j => ?_⟩
  refine (weight_rate t E U W hW i f v a hc h j).trans ?_
  change Horizontal.direction a (fun x => W x j) (position E.base t p) • _ = _
  rw [he p (start E U i f) j]
  refine congrArg (fun c : ℂ => -c • (onBase E U _ h i f v).tangent (t a)) ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  exact congrArg₂ (· * ·) (on_weight E U _ h i f v b).1.symm (on_base E U _ h i f v (M b j)).1.symm

end SharpPeriods.Variation.Sheet
