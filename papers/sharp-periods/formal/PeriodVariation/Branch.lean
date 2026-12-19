module

public import PeriodVariation.Along
public import PeriodVariation.Analytic
public import PeriodVariation.Chart
public import PeriodVariation.Axes

@[expose] public section

/-! # Constancy on ordinary transported classes -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation

open Horizontal
open scoped Matrix
variable {K : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K] {m k l r : ℕ} {A : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    {E : Layout A.cochains} {t : Fin l → K} {d : Fin l → Derivation ℂ K K}
    {X : Type} [TopologicalSpace X] {B : Cycles.Transport.Bundle E.base.Ambient X}
    {V : Set E.base.Ambient} {C : Family B V m} (H : A.Atlas E C)
    (hc : Coordinates t d) (Q : Chart E.base t) (hV : Q.region ⊆ V)
    {F : ∀ i, Vector (d i) A} {M : Fin l → Fin r → Fin r → K} {z : Fin r → A.cochains.Cohomology k}
    (P : LiftsSystem F M z)

variable (i : Fin l) (a : Space l) (W : Space l → Fin r → ℂ)
    (hw : HolVec W Q.domain) (he : Horizontal.Equation Q.domain i (dual (Q.coefficients M) i) W)

omit [∀ i, IsScalarTower ℂ K (A.ring i)] [Nontrivial K] in
include he in
theorem reads_adjoint : Sheet.Adjoint E (Q.cut a i) i (M i) W t := by
  intro s hs j
  let x := Sheet.position E.base t s
  have h := congrFun (he x (Q.onto hs.1)) j
  change direction i (fun z => W z j) x = ∑ b, -(E.base.value (M i b j) (Q.point x)) * W x b at h
  rw [show Q.point x = s from Q.right _ hs.1] at h
  exact h.trans (by simp only [neg_mul,Finset.sum_neg_distrib,mul_comm];rfl)

include P hc hV hw he in
theorem horizontal_slice {s u : E.base.Ambient} {γ : Path s u} (hγ : ∀ b, γ b ∈ Q.cut a i)
    {x : (Cycles.Transport.singular k).obj (B.fiber s)} {y : (Cycles.Transport.singular k).obj (B.fiber u)}
    (h : B.Travels γ (Cycles.Transport.singular k) x y) :
    ∑ j,W (Sheet.position E.base t s) j * (H.pairing (z j)).value s x =
      ∑ j,W (Sheet.position E.base t u) j * (H.pairing (z j)).value u y := by
  let U := Q.cut a i
  have hl := (Q.cut_subset a i).trans Q.locus
  have ha (s) (hs : s ∈ U) j := hw j _ (Q.onto hs.1)
  have hs := Sheet.smooth_weight t E U W ha
  have hv := reads_adjoint Q i a W he
  have h' := Sheet.evolves E U hc i (Q.cut_column a i) hl (M i) W ha hv hs
  exact Sheet.invariant E U P _ H hs i (t i) (fun n j f => h' j f (Cycles.frame (n+1)))
    (Q.cut_described a i) hl ((Q.cut_subset a i).trans hV) hγ h

end SharpPeriods.Variation


end

/-! # Pairing a transported Betti class with a Gauss–Manin section -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation

open Horizontal Matrix Cycles

variable {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y] (B : Transport.Bundle T Y) (k : ℕ)

abbrev Classes := ∀ s : T, (Transport.singular k).obj (B.fiber s)

def Parallel (U : Set T) (β : Classes B k) :=
  ∀ ⦃a b : T⦄ (γ : Path a b), (∀ u, γ u ∈ U) → B.Travels γ (Transport.singular k) (β a) (β b)

section Evaluation

variable {K : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K] {m l r : ℕ} {A : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    {E : Layout A.cochains} {t : Fin l → K} {d : Fin l → Derivation ℂ K K}
    {X : Type} [TopologicalSpace X] {B' : Cycles.Transport.Bundle E.base.Ambient X}
    {V : Set E.base.Ambient} {C : Family B' V m} (H : A.Atlas E C)
    (hc : Coordinates t d) (Q : Chart E.base t) (hV : Q.region ⊆ V)
    {F : ∀ i, Vector (d i) A} {M : Fin l → Fin r → Fin r → K} {z : Fin r → A.cochains.Cohomology k}
    (P : LiftsSystem F M z)

variable (β : Classes B' k) (hβ : Parallel B' k Q.region β)

def periods (z : Fin r → A.cochains.Cohomology k) (x : Space l) (j : Fin r) :=
  (H.pairing (z j)).value (Q.point x) (β (Q.point x))

include P hc hV hβ in
theorem axis {W : Space l → Fin r → ℂ} (hw : HolVec W Q.domain) (i : Fin l)
    (he : Horizontal.Equation Q.domain i (dual (Q.coefficients M) i) W) (x : Space l) (hx : x ∈ Q.domain) :
    W x ⬝ᵥ periods k H Q β z x =
      W (ray i x 0) ⬝ᵥ periods k H Q β z (ray i x 0) := by
  have h := horizontal_slice H hc Q hV P i x W hw he (Q.path_mem i hx)
    (hβ (Q.path i hx) fun s => (Q.path_mem i hx s).1)
  have h₀ : ray i x 0 ∈ Q.domain := by simpa using Q.stable i x hx 0 ⟨le_rfl,zero_le_one⟩
  rw [Q.left _ h₀,Q.left _ hx] at h
  exact h.symm

include P hc hV hβ in
theorem constant {W : Space l → Fin r → ℂ} (hw : Horizontal.Section Q.domain (dual (Q.coefficients M)) W) :
    ∀ x ∈ Q.domain, W x ⬝ᵥ periods k H Q β z x = W 0 ⬝ᵥ periods k H Q β z 0 := by
  refine origin_induction Q.stable rfl fun x hx i hi => ?_
  exact (axis k H hc Q hV P β hβ hw.1 i (hw.2 i) x hx).trans hi

include P hc hV hβ in
theorem represent (hm : curvature d M) {S : Space l → Exponential.Mat r}
    (hS : Fundamental Q.domain (Q.coefficients M) S) :
    ∀ x ∈ Q.domain, periods k H Q β z x = S x *ᵥ periods k H Q β z 0 := by
  have h := Q.connected hc M hm
  obtain ⟨D,hD⟩ := h.dual.fundamental
  intro x hx
  have h' : (D x)ᵀ *ᵥ periods k H Q β z x = (D 0)ᵀ *ᵥ periods k H Q β z 0 := by
    funext j
    have hj : Horizontal.Section Q.domain (dual (Q.coefficients M)) (fun x => (D x).col j) :=
      ⟨fun i => hD.1 i j,fun i x hx => congrArg (fun a : Exponential.Mat r => a.col j) (hD.2.1 x hx i)⟩
    exact constant k H hc Q hV P β hβ hj x hx
  rw [hD.2.2,transpose_one,one_mulVec] at h'
  have he := congrArg (fun v => S x *ᵥ v) h'
  rw [mulVec_mulVec,mul_eq_one_comm.mp (h.leftInverse hS hD x hx),one_mulVec] at he
  exact he

end Evaluation

end SharpPeriods.Variation


end

/-! # Horizontality without linear independence -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation

open Horizontal
variable {K : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K] {m k l r : ℕ} {A : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    {E : Layout A.cochains} {t : Fin l → K} {d : Fin l → Derivation ℂ K K}
    {X : Type} [TopologicalSpace X] {B : Cycles.Transport.Bundle E.base.Ambient X}
    {V : Set E.base.Ambient} {C : Family B V m} (H : A.Atlas E C)
    (hc : Coordinates t d) (Q : Chart E.base t) (hV : Q.region ⊆ V)
    {F : ∀ i, Vector (d i) A} {M : Fin l → Fin r → Fin r → K} {z : Fin r → A.cochains.Cohomology k}
    (P : LiftsSystem F M z)

variable (β : Classes B k) (hβ : Parallel B k Q.region β)

include P hc hV hβ in
theorem section_of_system : Horizontal.Section Q.domain (Q.coefficients M) (periods k H Q β z) := by
  refine by_axes Q.isOpen Q.stable (fun i a b => Q.analytic (M i a b)) fun i W hw he x hx => ?_
  exact axis k H hc Q hV P β hβ hw i he x hx

end SharpPeriods.Variation
