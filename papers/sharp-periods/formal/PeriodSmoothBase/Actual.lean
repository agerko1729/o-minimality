module

public import PeriodSchemes.Betti
public import PeriodSchemes.Continuous
public import PeriodSmoothBase.Local
public import PeriodSmoothBase.Equations
public import PeriodVariation.Integral
public import PeriodSchemePeriods.Continuation
public import PeriodSchemePeriods.Pullback

@[expose] public section

/-! # Viewing a coordinate chart in the actual complex base -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Concrete

open Schemes
open scoped AffineRings

variable {K : Type} [CommRing K] [Algebra ℂ K] (B : AffineRings.Affine K)

abbrev base (K : Type) [CommRing K] [Algebra ℂ K] := Schemes.Point (Schemes.affine K)

def point (x : B.locus ⊥) : base K := affineHomeo K (B.point x.property)

def slot (s : base K) : B.locus ⊥ := ⟨atSlot s B,B.store_mem bot_le⟩

theorem slot_eq (x : B.locus ⊥) : slot B (point B x) = x := by
  apply Subtype.ext
  change B.store ((affineHomeo K).symm (affineHomeo K (B.point x.2))) = x.val
  rw [Homeomorph.symm_apply_apply,B.store_point]

theorem point_eq (s : base K) : point B (slot B s) = s := by
  apply (affineHomeo K).symm.injective
  apply B.injective
  exact congrArg Subtype.val (slot_eq B (slot B s))

def homeo : B.locus ⊥ ≃ₜ base K where
  toFun := point B
  invFun := slot B
  left_inv := slot_eq B
  right_inv := point_eq B
  continuous_toFun := (affineHomeo K).continuous.comp (B.continuous_point ⊥)
  continuous_invFun := (B.continuous_store.comp (affineHomeo K).symm.continuous).subtype_mk _

def raw (U : Set (base K)) := {x : B.Ambient | ∃ s ∈ U, atSlot s B = x}

theorem raw_mem {U : Set (base K)} {s : base K} : atSlot s B ∈ raw B U ↔ s ∈ U := by
  refine ⟨fun ⟨z,hz,he⟩ => ?_,fun h => ⟨_,h,rfl⟩⟩
  have hh := (homeo B).symm.injective (show slot B z = slot B s from Subtype.ext he)
  exact hh ▸ hz

theorem raw_nhds {U : Set (base K)} {s : base K} (h : U ∈ 𝓝 s) :
    raw B U ∈ 𝓝[B.locus ⊥] (atSlot s B) := by
  let w := slot B s
  have he : ∀ᶠ y in 𝓝 w, point B y ∈ U :=
    (homeo B).continuous.continuousAt (by change U ∈ 𝓝 (point B w);rw [point_eq];exact h)
  rw [show atSlot s B = w.val from rfl,← map_nhds_subtype_val]
  exact he.mono fun y hy => ⟨point B y,hy,congrArg Subtype.val (slot_eq B y)⟩

variable {B} {n : ℕ} {t : Fin n → K} (Q : Variation.Chart B t)

def place := (fun s => atSlot s B) ⁻¹' Q.region

def read (_Q : Variation.Chart B t) (s : base K) := Sheet.position B t (atSlot s B)

theorem read_eq (s : base K) : read Q s = algebraMapOf s ∘ t :=
  SmoothBase.Equations.position_store t _ _

theorem place_nhds {s : base K} (h : Q.region ∈ 𝓝[B.locus ⊥] (atSlot s B)) :
    place Q ∈ 𝓝 s := by
  rw [show atSlot s B = (slot B s).val from rfl,← map_nhds_subtype_val] at h
  exact (homeo B).symm.continuous.continuousAt h

def source (x : ↥Q.domain) : B.locus ⊥ := ⟨Q.point x.val,Q.locus (Q.into x.2)⟩

theorem source_mem (x : ↥Q.domain) : point B (source Q x) ∈ place Q := by
  change (slot B (point B (source Q x))).val ∈ Q.region
  rw [slot_eq]
  exact Q.into x.2

def parameter : place Q ≃ₜ Q.domain where
  toFun s := ⟨read Q s.val,Q.onto s.2⟩
  invFun x := ⟨point B (source Q x),source_mem Q x⟩
  left_inv s := by
    apply Subtype.ext
    apply (homeo B).symm.injective
    change slot B (point B (source Q ⟨read Q s.val,Q.onto s.2⟩)) = slot B s.val
    rw [slot_eq]
    exact Subtype.ext (Q.right _ s.2)
  right_inv x := by
    apply Subtype.ext
    change Sheet.position B t (slot B (point B (source Q x))).val = x.val
    rw [slot_eq]
    exact Q.left _ x.2
  continuous_toFun :=
    ((Sheet.smooth_position B t).continuous.comp
      (continuous_subtype_val.comp ((homeo B).symm.continuous.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := ((homeo B).continuous.comp (Q.continuous.domRestrict.subtype_mk _)).subtype_mk _

end SharpPeriods.Variation.Concrete


end

/-! # Covariance under all base vector fields -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation

variable {K : Type} [CommRing K] [Algebra ℂ K] {l : ℕ}
    {t : Fin l → K} {d : Fin l → Derivation ℂ K K}

theorem Coordinates.expansion (h : Coordinates t d) (τ : Derivation ℂ K K) :
    τ = ∑ i,τ (t i) • d i := by
  refine h.separates fun j => ?_
  simp [h.dual,smul_eq_mul]

theorem direction_full {f : Space l → ℂ} (x v : Space l) :
    fderiv ℂ f x v = ∑ i,v i * Horizontal.direction i f x := by
  have he : v = ∑ i,v i • (Pi.single i 1 : Space l) := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  conv_lhs => rw [he]
  simp only [map_sum,map_smul,smul_eq_mul,Horizontal.direction]

variable [Nontrivial K] [Algebra.FiniteType ℂ K] {m k r : ℕ} {A : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    [∀ i, Algebra.FiniteType K (A.ring i)]
    {E : Layout A.cochains}
    {X : Type} [TopologicalSpace X] {B : Cycles.Transport.Bundle E.base.Ambient X}
    {V : Set E.base.Ambient} {C : Family B V m} (H : A.Atlas E C)
    (hc : Coordinates t d) (Q : Chart E.base t) (hV : Q.region ⊆ V)
    (β : Classes B k) (hβ : Parallel B k Q.region β)
    {M : Fin l → Fin r → Fin r → K} {z : Fin r → Homotopy.Cohomology A k}

include hc hV in
theorem Differentiates.field {c : Homotopy.Cohomology A k} (h : Differentiates H Q β d c)
    {x : Space l} (hx : x ∈ Q.domain) (τ : Derivation ℂ K K) :
    fderiv ℂ (integral H Q β c) x (fun i => Q.val (τ (t i)) x) =
      integral H Q β ((gauss A k).apply τ c) x := by
  rw [direction_full]
  simp only [h.2 x hx]
  have he : (gauss A k).apply τ c = ∑ i,τ (t i) • (gauss A k).apply (d i) c := by
    conv_lhs => rw [hc.expansion τ]
    simp
  rw [he]
  exact (evaluate_sum (z:=fun i => (gauss A k).apply (d i) c) ((Embeddings.generators A).atlas H)
    (Q.point x) (Q.locus (Q.into hx)) (hV (Q.into hx)) (β (Q.point x)) (fun i => τ (t i))).symm

end SharpPeriods.Variation


end

/-! # Parallel Betti classes on actual scheme fibers -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Concrete

open Schemes CategoryTheory

variable {X Y Z : Schemes.Space} (p : X ⟶ Z) (f : Y ⟶ X) (k : ℕ)

abbrev Betti := ∀ s : Schemes.Point Z, betti p f s k

def TravelsOn [∀ s : Schemes.Point Z, AlgebraicGeometry.IsClosedImmersion s.left] (U : Set (Schemes.Point Z)) (β : Betti p f k) :=
  ∀ ⦃s t⦄ (γ : Path s t), (∀ i, γ i ∈ U) → Schemes.Travels p f k γ (β s) (β t)

variable {K : Type} [CommRing K] [Algebra ℂ K] (q : X ⟶ Schemes.affine K)
    (B : AffineRings.Affine K) {k} (β : Betti q f k)

def onSlot (x : B.locus ⊥) : (Cycles.Transport.singular k).obj ((Schemes.bundle q B f).fiber x.val) :=
  sendClass B q f k (point B x) (congrArg Subtype.val (slot_eq B x)) (β (point B x))

def inSlots : Classes (Schemes.bundle q B f) k :=
  fun s => if h : s ∈ B.locus ⊥ then onSlot f q B β ⟨s,h⟩ else 0

theorem send_eq {s t : base K} (h : s = t) {x : B.Ambient} (hs : atSlot s B = x) (ht : atSlot t B = x) :
    sendClass B q f k s hs (β s) = sendClass B q f k t ht (β t) := by subst t;rfl

theorem inSlots_eq {s : base K} {x : B.Ambient} (h : atSlot s B = x) :
    inSlots f q B β x = sendClass B q f k s h (β s) := by
  subst x
  rw [inSlots,dite_eq_left (show atSlot s B ∈ B.locus ⊥ from (slot B s).property)]
  change onSlot f q B β (slot B s) = _
  exact send_eq f q B β (point_eq B s) _ _

variable {n : ℕ} {t : Fin n → K} (C : Variation.Chart B t)

theorem travel (h : TravelsOn q f k (place C) β) :
    Parallel (Schemes.bundle q B f) k C.region (inSlots f q B β) := by
  intro s t γ hγ
  have hs : s ∈ C.region := γ.source ▸ hγ 0
  have ht : t ∈ C.region := γ.target ▸ hγ 1
  let a : B.locus ⊥ := ⟨s,C.locus hs⟩
  let b : B.locus ⊥ := ⟨t,C.locus ht⟩
  let δ : Path a b := {
    toFun i := ⟨γ i,C.locus (hγ i)⟩
    continuous_toFun := γ.continuous.subtype_mk _
    source' := Subtype.ext γ.source
    target' := Subtype.ext γ.target }
  let θ := δ.map (homeo B).continuous
  have ha : atSlot (point B a) B = s := congrArg Subtype.val (slot_eq B a)
  have hb : atSlot (point B b) B = t := congrArg Subtype.val (slot_eq B b)
  have he (i) : atSlot (θ i) B = γ i := congrArg Subtype.val (slot_eq B (δ i))
  have h' : ∀ i, θ i ∈ place C := fun i => show atSlot _ _ ∈ C.region from (he i).symm ▸ hγ i
  rw [inSlots_eq _ _ _ _ ha,inSlots_eq _ _ _ _ hb]
  exact (send_travels B q f k ha hb θ γ he _ _).mp (h θ h')

end SharpPeriods.Variation.Concrete


end

/-! # Analytic variation of the true scheme period -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Concrete

open Schemes CategoryTheory

variable {X Y : Schemes.Space} {m : ℕ} {D : Cover X m} {f : Y ⟶ X} (A : Regions D f)
    {K : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K] [Algebra.FiniteType ℂ K]
    (p : X ⟶ Schemes.affine K) (E : Layout (A.covering p).cochains)
    {k n : ℕ} {t : Fin n → K} {d : Fin n → Derivation ℂ K K}
    (C : Variation.Chart E.base t) (hc : Coordinates t d) (β : Betti p f k)
    (hβ : TravelsOn p f k (place C) β)

def value (z : A.Cohomology p k) (s : base K) := A.period p E z s (β s)

def localValue (z : A.Cohomology p k) := integral (A.atlas p E univ) C (inSlots f p E.base β) z

theorem agrees (z : A.Cohomology p k) {s : base K} (hs : s ∈ place C) :
    localValue A p E C β z (read C s) = value A p E β z s := by
  have h : C.point (read C s) = atSlot s E.base := C.right _ hs
  change (A.pairing p E z).value (C.point (read C s)) (inSlots f p E.base β (C.point (read C s))) = _
  rw [inSlots_eq _ _ _ _ h.symm]
  exact A.send_value p E z h.symm (β s)

set_option maxHeartbeats 800000 in
include hc hβ in
theorem horizontal {z : A.Cohomology p k} (hz : FiniteClass (gauss (A.covering p) k) d z) :
    AnalyticOnNhd ℂ (localValue A p E C β z) C.domain ∧ ∀ s ∈ place C,
      localValue A p E C β z (read C s) = value A p E β z s ∧
      ∀ τ : Derivation ℂ K K, fderiv ℂ (localValue A p E C β z) (read C s)
        (fun i => algebraMapOf s (τ (t i))) = value A p E β ((gauss (A.covering p) k).apply τ z) s := by
  have h := finite_horizontal (A.atlas p E univ) hc C (subset_univ _) (inSlots f p E.base β)
    (travel f p E.base β C hβ) hz
  refine ⟨h.1,fun s hs => ⟨agrees A p E C β z hs,fun τ => ?_⟩⟩
  have he (a : K) : C.val a (read C s) = algebraMapOf s a :=
    (congrArg (E.base.value a) (C.right _ hs)).trans (E.base.value_store _ _)
  have hf := Differentiates.field _ hc C (subset_univ _) _ h (C.onto hs) τ
  change fderiv ℂ (localValue A p E C β z) (read C s) (fun i => C.val (τ (t i)) (read C s)) =
    localValue A p E C β _ (read C s) at hf
  simp only [he,agrees A p E C β _ hs] at hf
  exact hf

include hc hβ in
theorem system {r : ℕ} {M : Fin n → Fin r → Fin r → K} {z : Fin r → A.Cohomology p k}
    (h : System (gauss (A.covering p) k) d M z) :
    ∃ Y, Horizontal.Section C.domain (C.coefficients M) Y ∧
      ∀ s ∈ place C, ∀ j, Y (read C s) j = value A p E β (z j) s := by
  exact ⟨_,Variation.horizontal (A.atlas p E univ) hc C (subset_univ _) _ (travel f p E.base β C hβ) h,
    fun s hs j => agrees A p E C β (z j) hs⟩

end SharpPeriods.Variation.Concrete


end

/-! # Transport of Betti sections by a map of bases -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Concrete

open Schemes CategoryTheory AlgebraicGeometry

variable {X Y S T : Schemes.Space} [∀ s : Schemes.Point S, IsClosedImmersion s.left]
    [∀ s : Schemes.Point T, IsClosedImmersion s.left] (p : X ⟶ S) (f : Y ⟶ X) (u : T ⟶ S)
    {k : ℕ} (β : Betti p f k)

def pullBetti : Betti (pr₂ p u) (pullMap p u f) k := fun s => (rebase p f k u s).symm (β (along u s))

theorem pull_travel {U : Set (Schemes.Point S)} {V : Set (Schemes.Point T)}
    (h : TravelsOn p f k U β) (he : MapsTo (along u) V U) :
    TravelsOn (pr₂ p u) (pullMap p u f) k V (pullBetti p f u β) := by
  intro a b γ hγ
  rw [base_travels,pullBetti,pullBetti,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact h (γ.map (continuous_along u)) (fun i => he (hγ i))

end SharpPeriods.Variation.Concrete
