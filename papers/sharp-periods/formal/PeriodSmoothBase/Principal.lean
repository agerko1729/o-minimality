module

public import PeriodSmoothBase.Actual
public import PeriodSmoothBase.Smooth
public import PeriodSmoothBase.Localization

@[expose] public section

/-! # Existence and uniqueness of a parallel Betti section in a trivialization -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Concrete

open Schemes CategoryTheory AlgebraicGeometry

variable {X Y S : Schemes.Space} [∀ s : Schemes.Point S, IsClosedImmersion s.left]
    (p : X ⟶ S) (f : Y ⟶ X) {k : ℕ} (W : Set (Schemes.Point S)) (T : Cycles.Transport.Product (points p f) W)

theorem through (hT : T.Joint) {s : Schemes.Point S} (hs : s ∈ W) (a : betti p f s k) :
    ∃ β : Betti p f k, β s = a ∧ TravelsOn p f k W β ∧
      ∀ t (γ : Path s t), (∀ u, γ u ∈ W) → ∀ c, Schemes.Travels p f k γ a c ↔ c = β t := by
  obtain ⟨b,hb,he⟩ := parallel_at T hT hs (identify p f s k a)
  let β (t) := (identify p f t k).symm (b t)
  have h (t) : identify p f t k (β t) = b t := Equiv.apply_symm_apply _ _
  have ha : β s = a := (identify p f s k).injective ((h s).trans he)
  have hβ : TravelsOn p f k W β := by
    intro z w γ hγ
    rw [Schemes.Travels,h,h]
    exact hb γ hγ
  refine ⟨β,ha,hβ,fun t γ hγ c => ⟨fun hc => ?_,fun hh => ?_⟩⟩
  · apply (identify p f t k).injective
    rw [h]
    rw [Schemes.Travels,← he] at hc
    exact arrives T Subset.rfl hb γ hγ hc
  rw [← ha,hh]
  exact hβ γ hγ

end SharpPeriods.Variation.Concrete


end

/-! # Open charts inside the principal smooth locus -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Concrete

open Schemes CategoryTheory AlgebraicGeometry

variable {K : Type} [CommRing K] [Algebra ℂ K]
    (s : base K)

abbrev kernel := RingHom.ker (algebraMapOf s).toRingHom

instance : (kernel s).IsPrime := RingHom.ker_isPrime _

def SmoothAt := Algebra.IsSmoothAt ℂ (kernel s)

theorem standard_open [Algebra.FiniteType ℂ K] (h : SmoothAt s) :
    ∃ f : K, algebraMapOf s f ≠ 0 ∧ Algebra.IsStandardSmooth ℂ (Away f) := by
  let _ := Algebra.FinitePresentation.of_finiteType.mp (inferInstance : Algebra.FiniteType ℂ K)
  let _ : Algebra.IsSmoothAt ℂ (kernel s) := h
  exact Algebra.IsSmoothAt.exists_notMem_isStandardSmooth ℂ (kernel s)

theorem here {f : K} (hf : algebraMapOf s f ≠ 0) :
    ∃ p : base (Away f), along (principal f) p = s := by
  let a : window f := ⟨algebraMapOf s,hf⟩
  exact ⟨specMap (extend f a),(principal_fac f a).trans (spec_recover s)⟩

variable {s} (f : K) {n : ℕ} {B : AffineRings.Affine (Away f)} {t : Fin n → Away f}
    (C : Variation.Chart B t)

def image := along (principal f) '' place C

def coordinates : image f C ≃ₜ C.domain :=
  ((along_embedding (principal f)).isEmbedding.homeomorphImage (place C)).symm.trans (parameter C)

theorem coordinates_eq (x : ↥(place C)) :
    coordinates f C ⟨along (principal f) x.val,mem_image_of_mem _ x.2⟩ = parameter C x := by
  let e := (along_embedding (principal f)).isEmbedding.homeomorphImage (place C)
  change parameter C (e.symm (e x)) = parameter C x
  rw [Homeomorph.symm_apply_apply]

theorem image_open (h : ∀ y ∈ C.region, C.region ∈ 𝓝[B.locus ⊥] y) : IsOpen (image f C) := by
  apply along_open (principal f)
  exact isOpen_iff_mem_nhds.mpr fun _ hv => place_nhds C (h _ hv)

end SharpPeriods.Variation.Concrete


end

/-! # The chart velocity of every base vector field -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Concrete

open Schemes CategoryTheory AlgebraicGeometry

variable {K : Type} [CommRing K] [Algebra ℂ K] {n : ℕ} {B : AffineRings.Affine K}
    {t : Fin n → K} {d : Fin n → Derivation ℂ K K} (C : Variation.Chart B t) (hc : Coordinates t d)

theorem val_read {s : base K} (hs : s ∈ place C) (x : K) : C.val x (read C s) = algebraMapOf s x :=
  (congrArg (B.value x) (C.right _ hs)).trans (B.value_store _ _)

include hc in
theorem regular {s : base K} (hs : s ∈ place C) (x : K) (τ : Derivation ℂ K K) :
    fderiv ℂ (C.val x) (read C s) (fun i => algebraMapOf s (τ (t i))) = algebraMapOf s (τ x) := by
  rw [direction_full]
  have hx : read C s ∈ C.domain := C.onto hs
  simp only [C.differential hc hx,val_read C hs]
  have h : τ x = ∑ i,τ (t i) * d i x := by
    conv_lhs => rw [hc.expansion τ]
    simp [smul_eq_mul]
  rw [h,map_sum]
  simp only [map_mul]

variable (q : K) {D : AffineRings.Affine (Away q)} {u : Fin n → Away q} (P : Variation.Chart D u)

def velocity (_P : Variation.Chart D u) (s : base (Away q)) (τ : Derivation ℂ K K) : SharpLN.LN.Space n :=
  fun i => algebraMapOf s (Localization.prolong K (Away q) τ (u i))

def Realizes (v : base K → ℂ) (dv : Derivation ℂ K K → base K → ℂ) :=
  ∃ Y : SharpLN.LN.Space n → ℂ, AnalyticOnNhd ℂ Y P.domain ∧ ∀ s ∈ place P,
    Y (read P s) = v (along (principal q) s) ∧ ∀ τ,
      fderiv ℂ Y (read P s) (velocity q P s τ) = dv τ (along (principal q) s)

theorem regular_realizes {e : Fin n → Derivation ℂ (Away q) (Away q)} (h : Coordinates u e) (x : K) :
    Realizes q P (fun s => algebraMapOf s x) (fun τ s => algebraMapOf s (τ x)) := by
  have he (s : base (Away q)) : algebraMapOf (along (principal q) s) = (algebraMapOf s).comp (localize q) :=
    CoverMap.target_char s
  refine ⟨P.val (localize q x),P.analytic _,fun s hs => ⟨?_,fun τ => ?_⟩⟩
  · exact (val_read P hs _).trans (DFunLike.congr_fun (he s) x).symm
  refine (regular P h hs _ _).trans ?_
  exact (congrArg (algebraMapOf s) (Localization.related K (Away q) τ x)).trans
    (DFunLike.congr_fun (he s) (τ x)).symm

end SharpPeriods.Variation.Concrete


end

/-! # The pulled connection differentiates the original period -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Concrete

open Schemes CategoryTheory AlgebraicGeometry

variable {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X} (A : Regions C f)
    {K : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K] [Algebra.FiniteType ℂ K]
    (p : X ⟶ Schemes.affine K) (E : Layout (A.covering p).cochains) {k : ℕ}
    (q : K) [Nontrivial (Away q)] (B : Regions (Pulled.cover p C (localize q)) (pullMap p (specMap (localize q)) f))
    (F : Layout (B.covering (pr₂ p (specMap (localize q)))).cochains)
    {n : ℕ} {u : Fin n → Away q} {d : Fin n → Derivation ℂ (Away q) (Away q)}
    (P : Variation.Chart F.base u) (hc : Coordinates u d) (β : Betti p f k)

abbrev change := (Pulled.morphism p f C (localize q)).change A B (k:=k)

theorem pull_value (z : A.Cohomology p k) (s : base (Away q)) :
    value B (pr₂ p (specMap (localize q))) F (pullBetti p f (specMap (localize q)) β) (change A p q B z) s =
      value A p E β z (along (specMap (localize q)) s) := by
  have h := Pulled.period p f (localize q) A B E F z s ((rebase p f k (specMap (localize q)) s).symm (β _))
  exact h.trans (congrArg _ (Equiv.apply_symm_apply _ _))

omit [Nontrivial K] [Algebra.FiniteType ℂ K] [Nontrivial (Away q)] in
theorem pull_derivative (z : A.Cohomology p k) (τ : Derivation ℂ K K) :
    (gauss (B.covering (pr₂ p (specMap (localize q)))) k).apply (Localization.prolong K (Away q) τ) (change A p q B z) =
      change A p q B ((gauss (A.covering p) k).apply τ z) :=
  base_change ((Pulled.morphism p f C (localize q)).algebraic A B)
    (Embeddings.generators _) (Embeddings.generators _) (Localization.related K (Away q) τ) z

omit [Nontrivial K] [Nontrivial (Away q)] in
theorem pull_finite {z : A.Cohomology p k} (hz : Localization.FiniteOrbit (gauss (A.covering p) k) z) :
    Localization.FiniteOrbit (gauss (B.covering (pr₂ p (specMap (localize q)))) k) (change A p q B z) := by
  let _ := Algebra.FiniteType.isNoetherianRing ℂ K
  let _ := Module.finitePresentation_of_finite K (KaehlerDifferential ℂ K)
  exact Localization.pulled (Submonoid.powers q) ((Pulled.morphism p f C (localize q)).algebraic A B) hz

include B F hc in
theorem on_principal (hβ : TravelsOn p f k (image q P) β) {z : A.Cohomology p k}
    (hz : Localization.FiniteOrbit (gauss (A.covering p) k) z) :
    Realizes q P (value A p E β z) (fun τ => value A p E β ((gauss (A.covering p) k).apply τ z)) := by
  have h := pull_travel p f (specMap (localize q)) β hβ (mapsTo_image _ (place P))
  have hv := (pull_finite A p q B hz).choose d
  obtain ⟨ha,he⟩ := horizontal B _ F P hc _ h hv
  refine ⟨_,ha,fun s hs => ⟨((he s hs).1).trans (pull_value A p E q B F β z s),fun τ => ?_⟩⟩
  refine ((he s hs).2 (Localization.prolong K (Away q) τ)).trans ?_
  rw [pull_derivative]
  exact pull_value A p E q B F β _ s

end SharpPeriods.Variation.Concrete


end

/-! # Intrinsic analytic charts about a smooth scheme point -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Concrete

open Schemes CategoryTheory AlgebraicGeometry

variable {K : Type} [CommRing K] [Algebra ℂ K] (s : base K) (W : Set (base K))

structure Neighborhood where
  q : K
  B : AffineRings.Affine (Away q)
  n : ℕ
  t : Fin n → Away q
  d : Fin n → Derivation ℂ (Away q) (Away q)
  dual : Coordinates t d
  patch : Variation.Chart B t
  center : base (Away q)
  original : along (principal q) center = s
  zero : patch.point 0 = atSlot center B
  inside : image q patch ⊆ W
  open_image : IsOpen (image q patch)

namespace Neighborhood

variable {s W} (N : Neighborhood s W)

abbrev region := image N.q N.patch

def index : N.region ≃ₜ N.patch.domain := coordinates N.q N.patch

theorem center_mem : N.center ∈ place N.patch := by
  change atSlot _ _ ∈ N.patch.region
  rw [← N.zero]
  exact N.patch.into N.patch.origin

theorem center_read : read N.patch N.center = 0 := by
  unfold read
  rw [← N.zero]
  exact N.patch.left _ N.patch.origin

theorem mem : s ∈ N.region := ⟨_,N.center_mem,N.original⟩

theorem origin : (N.index ⟨s,N.mem⟩).val = 0 := by
  have h : (⟨s,N.mem⟩ : ↥N.region) = ⟨along (principal N.q) N.center,mem_image_of_mem _ N.center_mem⟩ :=
    Subtype.ext N.original.symm
  exact (congrArg (fun a => (N.index a).val) h).trans
    ((congrArg Subtype.val (coordinates_eq N.q N.patch ⟨_,N.center_mem⟩)).trans N.center_read)

abbrev Fits (v : base K → ℂ) (dv : Derivation ℂ K K → base K → ℂ) :=
  Realizes N.q N.patch v dv

theorem regular (a : K) : N.Fits (fun x => algebraMapOf x a) (fun τ x => algebraMapOf x (τ a)) :=
  regular_realizes N.q N.patch N.dual a

end Neighborhood

variable {s W} {q : K} [Nontrivial (Away q)] [Algebra.IsStandardSmooth ℂ (Away q)]
    (x : base (Away q)) (hx : along (principal q) x = s) (B : AffineRings.Affine (Away q))

include hx in
theorem shrink (hW : W ∈ 𝓝 s) :
    ∃ (n : ℕ) (t : Fin n → Away q) (d : Fin n → Derivation ℂ (Away q) (Away q))
      (P : Variation.Chart B t), Coordinates t d ∧ P.point 0 = atSlot x B ∧ image q P ⊆ W ∧
        IsOpen (image q P) := by
  let U := along (principal q) ⁻¹' W
  have hU : U ∈ 𝓝 x := (continuous_along (principal q)).continuousAt (hx.symm ▸ hW)
  obtain ⟨n,t,d,P,hP,h₀,h₁,h₂⟩ := SmoothBase.standard_chart B (algebraMapOf x) (raw_nhds B hU)
  refine ⟨n,t,d,P,hP,h₀,?_,image_open q P h₂⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (raw_mem B).mp (h₁ hy)

end SharpPeriods.Variation.Concrete


end

/-! # Simultaneous differentiation of Gauss–Manin periods in an open neighborhood -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Concrete

open Schemes CategoryTheory AlgebraicGeometry

variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {s : base K} {W : Set (base K)}

theorem local_chart (hs : SmoothAt s) (hW : W ∈ 𝓝 s) : Nonempty (Neighborhood s W) := by
  obtain ⟨q,hq,h⟩ := standard_open s hs
  let _ := h
  obtain ⟨x,hx⟩ := here s hq
  let _ := (algebraMapOf x).toRingHom.domain_nontrivial
  let B := AffineRings.affine (Away q)
  obtain ⟨n,t,d,P,hP,h₀,h₁,h₂⟩ := shrink x hx B hW
  exact ⟨⟨q,B,n,t,d,hP,P,x,hx,h₀,h₁,h₂⟩⟩

variable (N : Neighborhood s W) {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
    (A : Regions C f) [Nontrivial K] (p : X ⟶ Schemes.affine K) (E : Layout (A.covering p).cochains)
    [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
    {k : ℕ} (β : Betti p f k)

def Computes (z : A.Cohomology p k) :=
  N.Fits (value A p E β z) (fun τ => value A p E β ((gauss (A.covering p) k).apply τ z))

theorem computes (hβ : TravelsOn p f k N.region β) {z : A.Cohomology p k}
    (hz : Localization.FiniteOrbit (gauss (A.covering p) k) z) : Computes N A p E β z := by
  let _ := (algebraMapOf N.center).toRingHom.domain_nontrivial
  let B := Pulled.regions p f C (localize N.q)
  let v := pr₂ p (specMap (localize N.q))
  let F : Layout (B.covering v).cochains := ⟨N.B,(B.layout v).space⟩
  exact on_principal A p E N.q B F N.patch N.dual β hβ hz

theorem computes_all [Module.Finite K (A.Cohomology p k)] (hβ : TravelsOn p f k W β)
    (z : A.Cohomology p k) : Computes N A p E β z :=
  computes N A p E β (fun _ _ γ hγ => hβ γ fun i => N.inside (hγ i))
    (Localization.finite _ z)

end SharpPeriods.Variation.Concrete
