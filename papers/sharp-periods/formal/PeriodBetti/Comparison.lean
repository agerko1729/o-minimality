module

public import PeriodBetti.Continuation

@[expose] public section

/-! # An invertible operator for simultaneous period transport -/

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


abbrev Automorphism (r : ℕ) := (Horizontal.Vector r) ≃ₗ[ℂ] (Horizontal.Vector r)

def asOperator {r : ℕ} (R : Exponential.Mat r) (hR : IsUnit R) : Automorphism r :=
  LinearEquiv.ofBijective R.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hR, Matrix.mulVec_surjective_iff_isUnit.mpr hR⟩

theorem on_patch (T : Cycles.Transport.Product (points p f) W) (hT : T.Joint)
    (hu : u ∈ N.region) (hv : v ∈ N.region) (hγ : ∀ i, γ i ∈ W) :
    ∃ H : Automorphism r, ∀ c d, Schemes.Travels p f k γ c d →
      H (vector A p E e u c) = vector A p E e v d := by
  have hD := connection N A p e
  obtain ⟨R,hR⟩ := hD.fundamental
  let x := N.index ⟨u,hu⟩
  let y := N.index ⟨v,hv⟩
  let F := asOperator (R x.val) (hD.invertible hR _ x.property)
  let G := asOperator (R y.val) (hD.invertible hR _ y.property)
  refine ⟨F.symm.trans G,fun c d hc => ?_⟩
  obtain ⟨β,h₀,hβ,he⟩ := through p f W T hT (N.inside hu) c
  obtain ⟨J,hJ,hj⟩ := trajectory N A p E e β (fun _ _ δ hδ => hβ δ fun i => N.inside (hδ i))
  have hx : vector A p E e u c = F (J 0) := by
    rw [← h₀]
    exact (hj ⟨u,hu⟩).symm.trans (hD.represent hR hJ _ x.property)
  have hy : vector A p E e v d = G (J 0) := by
    rw [(he _ γ hγ d).mp hc]
    exact (hj ⟨v,hv⟩).symm.trans (hD.represent hR hJ _ y.property)
  rw [hx,hy,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem simultaneous (h : Regular p f γ) :
    ∃ H : Automorphism r, ∀ c d, Schemes.Travels p f k γ c d →
      H (vector A p E e u c) = vector A p E e v d := by
  let R (i : unitInterval) := ∃ H : Automorphism r, ∀ c,
    H (vector A p E e u c) = observation A p E e γ h c i
  have he : R 1 := by
    apply propagate R _ ⟨LinearEquiv.refl _ _,fun c => (observation_zero A p E e γ h c).symm⟩
    intro i
    obtain ⟨W,T,hT,⟨N⟩⟩ := h i
    refine ⟨γ ⁻¹' N.region,γ.continuous.continuousAt (N.open_image.mem_nhds N.mem),?_⟩
    intro x y hxy ⟨F,hF⟩
    let δ := hxy.somePath
    obtain ⟨H,hH⟩ := on_patch N A p E e (δ.map γ.continuous) T hT hxy.source_mem hxy.target_mem
      (fun i => N.inside (hxy.somePath_mem i))
    refine ⟨F.trans H,fun c => ?_⟩
    rw [LinearEquiv.trans_apply,hF]
    exact hH _ _ (lift_segment p f k γ (products p f γ h) x y δ c)
  obtain ⟨H,hH⟩ := he
  exact ⟨H,fun c d hc => (hH c).trans (observation_one A p E e γ h c hc)⟩


end SharpPeriods.Variation.Paths


end

/-! ## The comparison map at a fiber and its conjugacy along a path -/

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


def evaluation (s : Concrete.base K) : betti p f s k →ₗ[ℂ] Horizontal.Vector r :=
  LinearMap.pi (fun i => A.period p E (e i) s)

abbrev Dual (k : ℕ) (s : Concrete.base K) := A.Cohomology p k →ₛₗ[(algebraMapOf s).toRingHom] ℂ

def inBasis (s : Concrete.base K) : Dual A p k s ≃ₗ[ℂ] Horizontal.Vector r where
  toFun F := fun i => F (e i)
  invFun := functional A p e s
  left_inv _ := e.ext (functional_basis A p e s _)
  right_inv x := funext (functional_basis A p e s x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The full semilinear period functional on the original
cohomology, viewed as a linear map out of Betti homology. -/
def comparison (s : Concrete.base K) : betti p f s k →ₗ[ℂ] Dual A p k s :=
  (inBasis A p e s).symm.toLinearMap.comp (evaluation A p E e s)

omit [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left] in
theorem comparison_apply (s : Concrete.base K) (c : betti p f s k) (z : A.Cohomology p k) :
    comparison A p E e s c z = A.period p E z s c :=
  (ordinary A p E e s c z).symm

omit [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left] in
theorem comparison_eq {l : ℕ} (d : Module.Basis (Fin l) K (A.Cohomology p k)) (s : Concrete.base K) :
    comparison A p E e s = comparison A p E d s := by
  ext c z
  rw [comparison_apply,comparison_apply]

variable (h : Regular p f γ)

def bettiMove := moving p f k γ (products p f γ h) 0 1 γ.source γ.target

include h in
theorem conjugate : ∃ F : Dual A p k u ≃ₗ[ℂ] Dual A p k v,
    ∀ c, F (comparison A p E e u c) = comparison A p E e v (bettiMove p γ h c) := by
  obtain ⟨H,hH⟩ := simultaneous A p E e γ h
  refine ⟨((inBasis A p e u).trans H).trans (inBasis A p e v).symm,fun c => ?_⟩
  change (inBasis A p e v).symm (H ((inBasis A p e u) ((inBasis A p e u).symm (vector A p E e u c)))) =
    (inBasis A p e v).symm (vector A p E e v _)
  rw [LinearEquiv.apply_symm_apply]
  exact congrArg _ (hH _ _ (lift_travels p f k γ (products p f γ h) c))


end SharpPeriods.Variation.Paths


end

/-! ## Propagation of a one-fiber comparison -/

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


private theorem properties {X Y U V : Type} (f : X → Y) (g : U → V)
    (a : X ≃ U) (b : Y ≃ V) (h : ∀ x, b (f x) = g (a x)) :
    (Injective f ↔ Injective g) ∧ (Surjective f ↔ Surjective g) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro hf x y he
    obtain ⟨x,rfl⟩ := a.surjective x
    obtain ⟨y,rfl⟩ := a.surjective y
    exact congrArg a (hf (b.injective ((h x).trans (he.trans (h y).symm))))
  · exact fun hg x y he => a.injective (hg ((h x).symm.trans ((congrArg b he).trans (h y))))
  · intro hf y
    obtain ⟨y,rfl⟩ := b.surjective y
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨a x,(h x).symm⟩
  · intro hg y
    obtain ⟨x,hx⟩ := hg (b y)
    obtain ⟨x,rfl⟩ := a.surjective x
    exact ⟨x,b.injective ((h x).trans hx)⟩

theorem comparison_iff (h : Regular p f γ) :
    (Injective (comparison A p E e u) ↔ Injective (comparison A p E e v)) ∧
    (Surjective (comparison A p E e u) ↔ Surjective (comparison A p E e v)) := by
  obtain ⟨F,hF⟩ := conjugate A p E e γ h
  exact properties _ _ (bettiMove p γ h).toEquiv F.toEquiv hF

theorem perfect_iff (h : Regular p f γ) :
    Bijective (comparison A p E e u) ↔ Bijective (comparison A p E e v) :=
  and_congr (comparison_iff A p E e γ h).1 (comparison_iff A p E e γ h).2

omit [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left] in
theorem period_initial (h : Surjective (comparison A p E e u)) (a : Horizontal.Vector r) :
    ∃ c, vector A p E e u c = a := by
  obtain ⟨c,hc⟩ := h (functional A p e u a)
  exact ⟨c,(inBasis A p e u).symm.injective hc⟩

theorem arbitrary (h : Regular p f γ) (hu : Surjective (comparison A p E e u))
    (a : Horizontal.Vector r) : ∃! V, Along A p e γ V ∧ V 0 = a := by
  obtain ⟨c,rfl⟩ := period_initial A p E e hu a
  exact continuation A p E e γ h c

/-- A test for transport by all actual periods. Injectivity at
the source suffices, even when comparison is not onto. -/
theorem travels_iff (h : Regular p f γ) (hu : Injective (comparison A p E e u))
    (c : betti p f u k) (d : betti p f v k) :
    Schemes.Travels p f k γ c d ↔ ∃ V, Along A p e γ V ∧ V 0 = vector A p E e u c ∧
      V 1 = vector A p E e v d := by
  refine ⟨fun hd => ⟨_,observation_along A p E e γ h c,observation_zero A p E e γ h c,
    observation_one A p E e γ h c hd⟩,fun ⟨V,hV,h₀,h₁⟩ => ?_⟩
  obtain ⟨b,hb,_⟩ := travels p f k γ (products p f γ h) c
  have hh := endpoint_value A p E e γ V c hV h₀ hb
  have he : b = d := by
    apply (comparison_iff A p E e γ h).1.mp hu
    ext z
    rw [comparison_apply,comparison_apply,hh,h₁,← Concrete.ordinary]
  exact he ▸ hb


end SharpPeriods.Variation.Paths
