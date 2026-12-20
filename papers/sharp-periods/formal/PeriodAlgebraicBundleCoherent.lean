module

public import PeriodAlgebraicBundleCoherent.Derivative

@[expose] public section

/-! # Vanishing of dense differential quotients on smooth coordinate rings -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCoherent
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleOrigin
open AlgebraicBundleBase AlgebraicBundleApproach
open AlgebraicGeometry CategoryTheory
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {k r : ℕ}
open AlgebraicBundle

open RationalEtale RationalSections
variable [Algebra.Smooth ℂ K] {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
def DenseSupport (I : Ideal K) := ∀a : K,a ≠ 0 → ∃b∈I,a*b ≠ 0
def Stable (I : Ideal K) := ∀i a,a∈I → D.component i a ∈ I
theorem simple (I : Ideal K) (h : DenseSupport I) (hs : Stable D I) : I=⊤ := by
  let f := read D.x
  let _ := f.toRingHom.toAlgebra
  have hc := AffineArithmetic.coordinates D
  have : Algebra.Etale (MvPolynomial (Fin n) ℂ) K := RingHom.etale_algebraMap.mp (SpecializationModules.etale hc)
  obtain ⟨q,hq,hf⟩ := AlgebraicBundleExtension.principal (A := MvPolynomial (Fin n) ℂ) I h
  let J := I.comap f.toRingHom
  have hn : J ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨q,hf,hq⟩
  have hd (i p) (hp : p∈J) : MvPolynomial.pderiv i p ∈ J := by
    change read D.x _ ∈ I
    rw [← read_deriv hc]
    exact hs i _ hp
  have ha := (Ideal.eq_top_iff_one J).mp (RationalSections.simple J hn hd)
  change f 1 ∈ I at ha
  exact (Ideal.eq_top_iff_one I).mpr (by rwa [map_one] at ha)
namespace Model
variable {S} (V : Model S k) (D : Coframe.Coordinates ℂ K (Fin n))
def space : Submodule K (Fin V.size → K) where
  carrier := (V.map D).range
  add_mem' := (V.map D).range.add_mem
  zero_mem' := (V.map D).range.zero_mem
  smul_mem' a _ h := by
    obtain ⟨w,rfl⟩ := h
    exact ⟨_,V.scale_apply D a w⟩
def conductor : Ideal K where
  carrier := {a | ∀w,a • w ∈ V.space D}
  add_mem' ha hb x := by rw [add_smul]; exact (V.space D).add_mem (ha x) (hb x)
  zero_mem' x := by simp
  smul_mem' a b hb x := by rw [smul_eq_mul,mul_smul]; exact (V.space D).smul_mem a (hb x)
theorem of_basis {a : K} (ha : ∀i,a • FreeConnection.standard K V.size i ∈ V.space D) :
    a∈V.conductor D := by
  intro w
  rw [← (FreeConnection.standard K V.size).sum_repr w,Finset.smul_sum]
  refine (V.space D).sum_mem fun i _ => ?_
  rw [smul_comm]
  exact (V.space D).smul_mem _ (ha i)
variable [∀i,Algebra.Smooth K (S.R i)]
theorem stable : Stable D (V.conductor D) := by
  intro i a ha w
  obtain ⟨u,hu⟩ := ha w
  have h : V.flat.apply (D.component i) (a • w) ∈ V.space D :=
    ⟨_,(V.derivative D i u).symm.trans (congrArg _ hu)⟩
  rw [V.flat.leibniz] at h
  exact ((V.space D).add_mem_iff_left (ha _)).mp h
theorem of_dense (h : DenseSupport (V.conductor D)) : Surjective (V.map D) := by
  intro w
  have ha := (Ideal.eq_top_iff_one _).mp (simple D _ h (V.stable D))
  have hb := ha w
  rw [one_smul] at hb
  exact hb
end Model
end SharpPeriods.AlgebraicBundleCoherent


end

/-! ## Global surjectivity on every relatively smooth diagram -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCoherent
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleOrigin
open AlgebraicBundleBase AlgebraicBundleApproach
open AlgebraicGeometry CategoryTheory
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {k r : ℕ}
open AlgebraicBundle
variable [Algebra.Smooth ℂ K]
namespace Model
variable {S} (V : Model S k) {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
open AlgebraicBundleCut
open AlgebraicBundleRealization.Coordinates (old)
open Schemes (Away localize)
attribute [local instance] smooth_away AlgebraicBundleBase.smooth
variable [∀i,Algebra.Smooth K (S.R i)]
omit [Algebra.Smooth ℂ K] in
theorem clear {m : ℕ} (a : K) (u v : Fin m → K)
    (h : localize a ∘ u = localize a ∘ v) : ∃ d : ℕ, a^d • u = a^d • v := by
  choose j hj using fun i => IsLocalization.Away.exists_of_eq a
    (show algebraMap K (Away a) (u i) = algebraMap K (Away a) (v i) from congrFun h i)
  obtain ⟨d,hd⟩ := Finite.exists_le j
  refine ⟨d,funext fun i => ?_⟩
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (hd i)
  change a^d*u i=a^d*v i
  rw [hl,add_comm (j i),pow_add,mul_assoc,mul_assoc,hj i]

theorem power (a : K) (h : Surjective ((V.tensor (Away a)).map (old D a))) :
    ∃d : ℕ,a^d ∈ V.conductor D := by
  let W := V.tensor (Away a)
  let B := old D a
  let p := localize a
  have e (u : Fin V.size → K) : ∃d : ℕ,a^d • u ∈ V.space D := by
    obtain ⟨w,hw⟩ := h (p ∘ u)
    obtain ⟨l,v,hv⟩ := (Open.degree (Away a) S a k).lift w
    have hc : p ∘ V.map D v = p ∘ (a^l • u) := by
      change (algebraMap K (Away a)) ∘ V.map D v=_
      rw [← V.change D (Away a) B,hv,scale_apply,hw]
      exact funext fun i => (map_mul p _ _).symm
    obtain ⟨j,hj⟩ := clear a _ _ hc
    exact ⟨j+l,by rw [pow_add,mul_smul,← hj];exact (V.space D).smul_mem _ ⟨v,rfl⟩⟩
  choose j hj using fun i => e (FreeConnection.standard K V.size i)
  obtain ⟨d,hd⟩ := Finite.exists_le j
  refine ⟨d,V.of_basis D fun i => ?_⟩
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (hd i)
  rw [hl,add_comm (j i),pow_add,mul_smul]
  exact (V.space D).smul_mem _ (hj i)
theorem domain_onto [IsDomain K] : Surjective (V.map D) := by
  obtain ⟨a,ha,h,_⟩ := V.generic D
  obtain ⟨d,hd⟩ := V.power D a h.2
  exact V.of_dense D fun _ hb => ⟨_,hd,mul_ne_zero hb (pow_ne_zero d ha)⟩
omit [Algebra.Smooth ℂ K] in
theorem persists {a b : K} (h : localize b a ≠ 0) (d : ℕ) : a*b^d ≠ 0 := by
  intro e
  have eq := congrArg (localize b) e
  rw [map_mul,map_pow,map_zero] at eq
  exact h (((IsLocalization.Away.algebraMap_isUnit (S := Away b) b).pow d).mul_left_eq_zero.mp eq)
theorem surjective : Surjective (V.map D) := by
  apply V.of_dense D
  intro a ha
  obtain ⟨b,hb,h⟩ := principal_domain D ha
  have := hb
  obtain ⟨d,hd⟩ := V.power D b ((V.tensor (Away b)).domain_onto (old D b))
  exact ⟨_,hd,persists h d⟩
end Model
end SharpPeriods.AlgebraicBundleCoherent


end

/-! ## Gauss–Manin equivariance and extension of every regular section -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCoherent
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleOrigin
open AlgebraicBundleBase AlgebraicBundleApproach
open AlgebraicGeometry CategoryTheory
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {k r : ℕ}
open AlgebraicBundle

def Claims : Prop :=
  ∀(K : Type) [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K]
    (G : Diagram.Shape) (S : Rings K G) [∀i,Algebra.Smooth K (S.R i)]
    (n k : ℕ) (D : Coframe.Coordinates ℂ K (Fin n)) (V : Model S k),
    Surjective (V.map D) ∧
    (∀w, Represents S V.E V.H.row w (V.map D w)) ∧
    ∀ i w,V.flat.apply (D.component i) (V.map D w)=V.map D (rate S D k i w)
theorem verified : Claims := fun _ _ _ _ _ _ _ _ _ D V =>
  ⟨V.surjective D,V.represents D,V.derivative D⟩
end SharpPeriods.AlgebraicBundleCoherent
