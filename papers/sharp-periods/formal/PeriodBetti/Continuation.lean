module

public import PeriodBetti.Motion
public import PeriodSmoothBase.System

@[expose] public section

/-! # The regular parameter locus of a family of closed pairs -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Paths


open Concrete Schemes CategoryTheory AlgebraicGeometry

variable {K : Type} [CommRing K] [Algebra ℂ K]
    {X Y : Schemes.Space} (p : X ⟶ Schemes.affine K) (f : Y ⟶ X)
    {u v : Concrete.base K} (γ : Path u v)

def Suitable (s : Concrete.base K) :=
  ∃ (W : Set (Concrete.base K)) (T : Cycles.Transport.Product (points p f) W),
    T.Joint ∧ Nonempty (Neighborhood s W)

theorem of_smooth [Algebra.FiniteType ℂ K] {s : Concrete.base K}
    (hs : SmoothAt s) {W : Set (Concrete.base K)} (hw : W ∈ 𝓝 s)
    (T : Cycles.Transport.Product (points p f) W) (hT : T.Joint) : Suitable p f s :=
  ⟨W,T,hT,local_chart hs hw⟩

def Regular := ∀ i, Suitable p f (γ i)

theorem products (h : Regular p f γ) : Products p f γ := by
  intro i
  obtain ⟨W,T,hT,⟨N⟩⟩ := h i
  exact ⟨W,T,hT,γ.continuous.continuousAt (mem_of_superset (N.open_image.mem_nhds N.mem) N.inside)⟩

theorem nearby {D : Set unitInterval} {i : unitInterval} (h : D ∈ 𝓝 i) :
    ∀ᶠ j in 𝓝 i, JoinedIn D i j := by
  let _ : LocallyPathConnectedSpace unitInterval := Convex.locallyPathConnectedSpace ℝ (convex_Icc _ _)
  obtain ⟨U,hu,ho,hi⟩ := mem_nhds_iff.mp h
  filter_upwards [(ho.pathComponentIn i).mem_nhds (JoinedIn.refl hi)] with j hj
  exact (show JoinedIn U i j from hj).mono hu


end SharpPeriods.Variation.Paths


end

/-! ## Continuing a Gauss–Manin solution along any path -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Paths

open Concrete

open Schemes CategoryTheory AlgebraicGeometry Matrix

variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {s : Concrete.base K} {W : Set (Concrete.base K)} (N : Neighborhood s W)
    {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
    (A : Regions C f) (p : X ⟶ Schemes.affine K)
    (E : Layout (A.covering p).cochains) [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
    {k r : ℕ} (e : Module.Basis (Fin r) K (A.Cohomology p k))
    {u v : Concrete.base K} (γ : Path u v) (V : unitInterval → Horizontal.Vector r)

def Germ (i : unitInterval) :=
  ∃ J, Horizontal.Section N.patch.domain (operator N A p e) J ∧
    ∀ᶠ t in 𝓝 i, ∃ h : γ t ∈ N.region, J (N.index ⟨γ t,h⟩).val = V t

/-- Local solutions along the path, with no requirement of
single-valued continuation of the vector on the whole domain. -/
def Along := ∀ i, ∃ (W : Set (Concrete.base K)) (T : Cycles.Transport.Product (points p f) W)
    (N : Neighborhood (γ i) W), T.Joint ∧ Germ N A p e γ V i

theorem uniqueness {n r : ℕ} {U : Set (SharpLN.LN.Space n)}
    {D : Fin n → SharpLN.LN.Space n → Exponential.Mat r} (hD : Horizontal.Connection D U)
    {G J : SharpLN.LN.Space n → Horizontal.Vector r} (hG : Horizontal.Section U D G)
    (hJ : Horizontal.Section U D J) {x : SharpLN.LN.Space n} (hx : x ∈ U) (he : G x = J x) :
    EqOn G J U := by
  obtain ⟨F,hF⟩ := hD.fundamental
  rw [hD.represent hF hG _ hx,hD.represent hF hJ _ hx] at he
  exact hD.unique hG hJ ((Matrix.mulVec_injective_iff_isUnit.mpr (hD.invertible hF x hx)) he)

def realized (i : unitInterval) (s : Concrete.base K) (c : betti p f s k) := vector A p E e s c = V i

theorem follows (h : Along A p e γ V) : Follows p f k γ (realized A p E e V) := by
  intro i
  obtain ⟨W,T,N,hT,J,hJ,h⟩ := h i
  refine ⟨_,h,fun a b δ hδ c hc => ?_⟩
  have ha := δ.source ▸ hδ 0
  have hb := δ.target ▸ hδ 1
  obtain ⟨ha,he₁⟩ := ha
  obtain ⟨hb,he₂⟩ := hb
  obtain ⟨β,h₀,hβ,_⟩ := through p f W T hT (N.inside ha) c
  obtain ⟨G,hG,hg⟩ := trajectory N A p E e β (fun _ _ δ hδ => hβ δ fun i => N.inside (hδ i))
  let x : N.region := ⟨γ a,ha⟩
  let y : N.region := ⟨γ b,hb⟩
  have he : G (N.index x).val = J (N.index x).val :=
    (hg x).trans ((congrArg (vector A p E e (γ a)) h₀).trans (hc.trans he₁.symm))
  have hm := uniqueness (connection N A p e) hG hJ (N.index x).property he
  refine ⟨β (γ b),?_,(hg y).symm.trans ((hm (N.index y).property).trans he₂)⟩
  rw [← h₀]
  exact hβ _ fun t => N.inside (hδ t).choose

theorem path (h : Along A p e γ V) (a : betti p f u k) (ha : vector A p E e u a = V 0) :
    ∃ b, Schemes.Travels p f k γ a b ∧ ∀ z, A.period p E z v b = functional A p e v (V 1) z := by
  obtain ⟨b,hb,hv⟩ := continue_path p f k γ _ a (follows A p E e γ V h) ha
  exact ⟨b,hb,(agrees_iff A p E e v b (V 1)).mp hv⟩

end SharpPeriods.Variation.Paths


end

/-! ## Period observations along the unique Betti lift -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Paths


open Concrete

open Schemes CategoryTheory AlgebraicGeometry Matrix

variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {s : Concrete.base K} {W : Set (Concrete.base K)} (N : Neighborhood s W)
    {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
    (A : Regions C f) (p : X ⟶ Schemes.affine K)
    (E : Layout (A.covering p).cochains) [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
    {k r : ℕ} (e : Module.Basis (Fin r) K (A.Cohomology p k))
    {u v : Concrete.base K} (γ : Path u v) (V : unitInterval → Horizontal.Vector r)


omit [Nontrivial K] [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left] in
theorem regular (h : Along A p e γ V) : Regular p f γ :=
  fun i => let ⟨W,T,N,hT,_⟩ := h i; ⟨W,T,hT,⟨N⟩⟩

variable (h : Regular p f γ) (a : betti p f u k)

/-- The period vector of the initial cycle moved along this path. -/
def observation (i : unitInterval) : Horizontal.Vector r :=
  vector A p E e (γ i) (lift p f k γ (products p f γ h) i rfl a)

omit [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left] in
theorem observation_at (i : unitInterval) {z : Concrete.base K} (hi : γ i = z) :
    observation A p E e γ h a i = vector A p E e z (lift p f k γ (products p f γ h) i hi a) := by
  subst z
  rfl

omit [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left] in
theorem observation_zero : observation A p E e γ h a 0 = vector A p E e u a := by
  rw [observation_at A p E e γ h a 0 γ.source,lift_zero]

omit [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left] in
theorem observation_one {b : betti p f v k} (hb : Schemes.Travels p f k γ a b) :
    observation A p E e γ h a 1 = vector A p E e v b := by
  rw [observation_at A p E e γ h a 1 γ.target]
  exact congrArg _ ((move_iff p f k γ _ 0 1 γ.source γ.target a b).mpr hb).symm

theorem observe (i : unitInterval) {W : Set (Concrete.base K)}
    (N : Neighborhood (γ i) W) (T : Cycles.Transport.Product (points p f) W) (hT : T.Joint) :
    Germ N A p e γ (observation A p E e γ h a) i := by
  let b := lift p f k γ (products p f γ h) i rfl a
  obtain ⟨β,_,hβ,hβ'⟩ := through p f W T hT (N.inside N.mem) b
  obtain ⟨G,hG,hg⟩ := trajectory N A p E e β (fun _ _ δ hδ => hβ δ fun i => N.inside (hδ i))
  refine ⟨G,hG,?_⟩
  have hN : γ ⁻¹' N.region ∈ 𝓝 i := γ.continuous.continuousAt (N.open_image.mem_nhds N.mem)
  filter_upwards [nearby hN] with j hj
  let δ := hj.somePath
  have he := (hβ' _ (δ.map γ.continuous) (fun s => N.inside (hj.somePath_mem s)) _).mp
    (lift_segment p f k γ (products p f γ h) i j δ a)
  exact ⟨hj.target_mem,(hg _).trans (congrArg (vector A p E e (γ j)) he.symm)⟩

theorem observation_along : Along A p e γ (observation A p E e γ h a) := by
  intro i
  obtain ⟨W,T,hT,⟨N⟩⟩ := h i
  exact ⟨W,T,N,hT,observe A p E e γ h a i N T hT⟩


end SharpPeriods.Variation.Paths


end

/-! ## Gauss–Manin continuation is ordinary Betti transport -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Paths


open Concrete

open Schemes CategoryTheory AlgebraicGeometry Matrix

variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {s : Concrete.base K} {W : Set (Concrete.base K)} (N : Neighborhood s W)
    {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
    (A : Regions C f) (p : X ⟶ Schemes.affine K)
    (E : Layout (A.covering p).cochains) [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
    {k r : ℕ} (e : Module.Basis (Fin r) K (A.Cohomology p k))
    {u v : Concrete.base K} (γ : Path u v) (V : unitInterval → Horizontal.Vector r)


variable (h : Regular p f γ) (a : betti p f u k)

/-- Uniqueness against a realization allows independently
chosen coordinate charts along the path. -/
theorem corresponds : Along A p e γ V ∧ V 0 = vector A p E e u a ↔
    V = observation A p E e γ h a := by
  refine ⟨fun ⟨hh,h₀⟩ => ?_,fun he => he.symm ▸
    ⟨observation_along A p E e γ h a,observation_zero A p E e γ h a⟩⟩
  let G := observation A p E e γ h a
  have he : IsLocallyConstant (fun t => V t = G t) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun i => ?_
    obtain ⟨W,T,N,hT,J,hJ,hj⟩ := hh i
    obtain ⟨L,hL,hl⟩ := observe A p E e γ h a i N T hT
    have key : ∀ᶠ j in 𝓝 i, (V j = G j) = EqOn J L N.patch.domain := by
      filter_upwards [hj,hl] with j hj hl
      obtain ⟨hj,hj'⟩ := hj
      obtain ⟨_,hl'⟩ := hl
      have hx := (N.index ⟨γ j,hj⟩).property
      exact propext ⟨fun he => uniqueness (connection N A p e) hJ hL hx (hj'.trans (he.trans hl'.symm)),
        fun he => hj'.symm.trans ((he hx).trans hl')⟩
    exact key.mono (fun j hj => hj.trans key.self_of_nhds.symm)
  have h₀' : V 0 = G 0 := h₀.trans (observation_zero A p E e γ h a).symm
  exact funext (fun i => (congrFun (he.eq_const 0) i).mpr h₀')

include h in
theorem continuation : ∃! V, Along A p e γ V ∧ V 0 = vector A p E e u a :=
  ⟨_,(corresponds A p E e γ _ h a).mpr rfl,fun G hG => (corresponds A p E e γ G h a).mp hG⟩

theorem every_class (hv : Along A p e γ V) (h₀ : V 0 = vector A p E e u a)
    (i : unitInterval) {s : Concrete.base K} (hs : γ i = s) (z : A.Cohomology p k) :
    functional A p e s (V i) z = A.period p E z s (lift p f k γ (products p f γ h) i hs a) := by
  rw [(corresponds A p E e γ V h a).mp ⟨hv,h₀⟩,observation_at A p E e γ h a i hs]
  exact ((agrees_iff A p E e s _ _).mp rfl z).symm

theorem endpoint_value (hv : Along A p e γ V) (h₀ : V 0 = vector A p E e u a)
    {b : betti p f v k} (hb : Schemes.Travels p f k γ a b) :
    ∀ z, A.period p E z v b = functional A p e v (V 1) z := by
  have he := (corresponds A p E e γ V (regular A p e γ V hv) a).mp ⟨hv,h₀⟩
  rw [he,observation_one A p E e γ _ a hb]
  exact (agrees_iff A p E e v b _).mp rfl


end SharpPeriods.Variation.Paths
