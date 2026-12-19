module

public import PeriodCovariant.Duality
public import PeriodCovariant.Scalar

@[expose] public section

/-! # Basis-free propagation of the intrinsic period pairing -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant.Subsystem

open Concrete Schemes CategoryTheory AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
    {A : Regions C f} {p : X ⟶ Schemes.affine K}
    {k : ℕ} (T : Subsystem A p k) (E : Layout (A.covering p).cochains)
    {u v : Concrete.base K} (γ : Path u v) (V : unitInterval → T.carrier → ℂ)

omit [Algebra.FiniteType ℂ K] [Nontrivial K] in
theorem leibniz : Leibniz T.action where
  add τ x y := Subtype.ext (((FormalConnection.gauss (A.covering p) k).apply τ).map_add x.val y.val)
  scale τ a z := Subtype.ext ((FormalConnection.gauss (A.covering p) k).leibniz τ a z.val)

variable [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]

theorem on_patch {s : Concrete.base K} {W : Set (Concrete.base K)} (N : Neighborhood s W)
    (P : Cycles.Transport.Product (points p f) W) (hP : P.Joint)
    (hu : u ∈ N.region) (hv : v ∈ N.region) (hγ : ∀ i, γ i ∈ W) :
    ∃ H : T.At u ≃ₗ[ℂ] T.At v, ∀ c d, Schemes.Travels p f k γ c d →
      H (T.restrict E u c) = T.restrict E v d := by
  obtain ⟨H,hH⟩ := duality N T.action T.leibniz hu hv
  refine ⟨H,fun c d hc => ?_⟩
  obtain ⟨β,h₀,hβ,he⟩ := through p f W P hP (N.inside hu) c
  rw [← h₀,(he _ γ hγ d).mp hc]
  exact hH _ (T.solves E N β (fun _ _ δ hδ => hβ δ fun i => N.inside (hδ i)))

variable (h : Paths.Regular p f γ)

def Reached (i : unitInterval) {z : Concrete.base K} (hi : γ i = z) :=
  ∃ H : T.At u ≃ₗ[ℂ] T.At z, ∀ c,
    H (T.restrict E u c) = T.restrict E z (Paths.lift p f k γ (Paths.products p f γ h) i hi c)

omit [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left] in
theorem reached_at (i : unitInterval) {z : Concrete.base K} (hi : γ i = z) :
    T.Reached E γ h i rfl ↔ T.Reached E γ h i hi := by
  subst z
  rfl

/-- Comparison commutes with isomorphisms on both sides on
every path covered by smooth local product charts. -/
theorem conjugate : ∃ H : T.At u ≃ₗ[ℂ] T.At v, ∀ c,
    H (T.restrict E u c) = T.restrict E v (Paths.bettiMove p γ h c) := by
  apply (T.reached_at E γ h 1 γ.target).mp
  refine Paths.propagate (fun i => T.Reached E γ h i rfl) ?_
    ((T.reached_at E γ h 0 γ.source).mpr ⟨LinearEquiv.refl _ _,fun c => by rw [Paths.lift_zero]; rfl⟩)
  intro i
  obtain ⟨W,P,hP,⟨N⟩⟩ := h i
  refine ⟨γ ⁻¹' N.region,γ.continuous.continuousAt (N.open_image.mem_nhds N.mem),?_⟩
  intro x y hxy ⟨F,hF⟩
  let δ := hxy.somePath
  obtain ⟨H,hH⟩ := T.on_patch E (δ.map γ.continuous) N P hP hxy.source_mem hxy.target_mem
    (fun i => N.inside (hxy.somePath_mem i))
  refine ⟨F.trans H,fun c => ?_⟩
  rw [LinearEquiv.trans_apply,hF]
  exact hH _ _ (Paths.lift_segment p f k γ (Paths.products p f γ h) x y δ c)


end SharpPeriods.Variation.Covariant.Subsystem


end

/-! ## Injectivity and surjectivity of comparison propagate separately -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant.Subsystem

open Concrete Schemes CategoryTheory AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
    {A : Regions C f} {p : X ⟶ Schemes.affine K}
    {k : ℕ} (T : Subsystem A p k) (E : Layout (A.covering p).cochains)
    {u v : Concrete.base K} (γ : Path u v) (V : unitInterval → T.carrier → ℂ)

variable [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]

theorem comparison_iff (h : Paths.Regular p f γ) :
    (Injective (T.restrict E u) ↔ Injective (T.restrict E v)) ∧
    (Surjective (T.restrict E u) ↔ Surjective (T.restrict E v)) := by
  obtain ⟨b,hb⟩ := T.conjugate E γ h
  let a := Paths.bettiMove (k:=k) p γ h
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro hf x y he
    obtain ⟨x,rfl⟩ := a.surjective x
    obtain ⟨y,rfl⟩ := a.surjective y
    exact congrArg a (hf (b.injective ((hb x).trans (he.trans (hb y).symm))))
  · exact fun hg x y he => a.injective (hg ((hb x).symm.trans ((congrArg b he).trans (hb y))))
  · intro hf y
    obtain ⟨y,rfl⟩ := b.surjective y
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨a x,(hb x).symm⟩
  · intro hg y
    obtain ⟨x,hx⟩ := hg (b y)
    obtain ⟨x,rfl⟩ := a.surjective x
    exact ⟨x,b.injective ((hb x).trans hx)⟩

theorem perfect_iff (h : Paths.Regular p f γ) :
    Bijective (T.restrict E u) ↔ Bijective (T.restrict E v) :=
  and_congr (T.comparison_iff E γ h).1 (T.comparison_iff E γ h).2

theorem arbitrary_initial (h : Paths.Regular p f γ) (hu : Surjective (T.restrict E u))
    (F : T.At u) : ∃! V, T.Along γ V ∧ V 0 = ⇑F := by
  obtain ⟨c,rfl⟩ := hu F
  exact T.continuation E γ h c

theorem travels_iff (h : Paths.Regular p f γ) (hu : Injective (T.restrict E u))
    (c : betti p f u k) (d : betti p f v k) :
    Schemes.Travels p f k γ c d ↔
      ∃ V, T.Along γ V ∧ V 0 = ⇑(T.restrict E u c) ∧ V 1 = ⇑(T.restrict E v d) := by
  refine ⟨fun hd => ⟨_,T.observation_along E γ h c,T.start E γ h c,
    T.stop E γ h c hd⟩,fun ⟨V,hV,h₀,h₁⟩ => ?_⟩
  obtain ⟨b,hb,_⟩ := Paths.travels p f k γ (Paths.products p f γ h) c
  have hh := T.endpoint_value E γ V c hV h₀ hb
  have he : b = d := (T.comparison_iff E γ h).1.mp hu (DFunLike.coe_injective (hh.symm.trans h₁))
  exact he ▸ hb


end SharpPeriods.Variation.Covariant.Subsystem


end

/-! ## Pricing horizontal sections with a one-fiber comparison theorem -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant.Subsystem

open Concrete Schemes CategoryTheory AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
    {A : Regions C f} {p : X ⟶ Schemes.affine K}
    {k : ℕ} (T : Subsystem A p k) (E : Layout (A.covering p).cochains)
    [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
    (z : T.carrier) {b : ℕ} {U : Set (RealSpace (b + E.base.dim))} (h : Used E.base U)
    {L : Type} (l : RealSpace (b + E.base.dim) → L) (v : RealSpace (b + E.base.dim) → ℂ)

open SharpLN.SmoothSA

def HorizontalInitial :=
  ∀ y : ↥U, ∃ x, Paths.Scalar.Connected A p E l x y ∧ ∃ F : T.At (h.point x), T.From E z h l v x F

def Full := ∀ y : ↥U, ∃ x, Paths.Scalar.Connected A p E l x y ∧ Surjective (T.restrict E (h.point x))

theorem realize (hv : T.HorizontalInitial E z h l v) (hf : T.Full E h l) :
    T.Initial E z h l v := by
  have hr : Paths.Scalar.SmoothProducts A p E h := by
    intro y
    obtain ⟨x,⟨γ,hγ⟩,w,hw⟩ := hv y
    obtain ⟨V,hV,_⟩ := hw y γ hγ
    have ht := T.regular _ V hV 1
    rwa [(γ.map h.continuous).target] at ht
  intro y
  obtain ⟨x,hx,w,hw⟩ := hv y
  obtain ⟨u,⟨γ,_⟩,hu⟩ := hf x
  have hs := (T.comparison_iff E (γ.map h.continuous) (fun i => hr (γ i))).2.mp hu
  obtain ⟨c,rfl⟩ := hs w
  exact ⟨x,hx,c,hw⟩

theorem horizontal_iff (hf : T.Full E h l) :
    T.HorizontalInitial E z h l v ↔ Paths.Scalar.SmoothProducts A p E h ∧ A.Continued p E z.val h l v := by
  rw [← T.initial_iff E z h l v]
  refine ⟨fun hv => T.realize E z h l v hv hf,fun hi y => ?_⟩
  obtain ⟨x,hx,c,hc⟩ := hi y
  exact ⟨x,hx,_,hc⟩

variable {y j : ℕ} (out : Fin y → ℂ →L[ℝ] ℝ) (hy : y ≤ 2)
    (s : Finset (Pol (b+E.base.dim+j))) (hs : CutDomain s U l)

include hs hy in
theorem arbitrary (hf : T.Full E h l) (hi : T.HorizontalInitial E z h l v) :
    Paths.Scalar.Estimate A p E z.val (U:=U) v out s :=
  T.estimate E z h l v out hy s hs (T.realize E z h l v hi hf)


end SharpPeriods.Variation.Covariant.Subsystem
