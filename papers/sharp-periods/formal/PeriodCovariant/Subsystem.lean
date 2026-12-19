module

public import PeriodCovariant.Module
public import PeriodBetti.Comparison

@[expose] public section

/-! # The comparison map for arbitrary intrinsic cohomology -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant

open Concrete Schemes CategoryTheory AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
    (A : Regions C f) (p : X ⟶ Schemes.affine K)
    (E : Layout (A.covering p).cochains) (k : ℕ)
variable (s : Concrete.base K) (c : betti p f s k)

theorem evaluates {r : ℕ} (z : Fin r → A.Cohomology p k) (w : Fin r → K) :
    A.period p E (∑ j,w j • z j) s c = ∑ j,algebraMapOf s (w j) * A.period p E (z j) s c := by
  let H := (Embeddings.generators (A.covering p)).atlas (A.atlas p E univ)
  let x := bettiEquiv p s f E.base k c
  have h := evaluate_sum (z:=z) H (atSlot s E.base) (E.base.store_mem bot_le) (mem_univ _) x w
  exact h.trans (Finset.sum_congr rfl fun i _ =>
    congrArg (· * A.period p E (z i) s c) (E.base.value_store _ (algebraMapOf s)))

def integral : Dual K (A.Cohomology p k) s where
  toFun z := A.period p E z s c
  map_add' a b := by
    simpa using evaluates A p E k s c ![a,b] (fun _ => 1)
  map_smul' a z := by
    simpa using evaluates A p E k s c (fun _ : Fin 1 => z) (fun _ => a)

/-- Intrinsic comparison, linear in the cycle and semilinear
in the class. -/
def comparison : betti p f s k →ₗ[ℂ] Dual K (A.Cohomology p k) s where
  toFun := integral A p E k s
  map_add' a b := LinearMap.ext (fun z => (A.period p E z s).map_add a b)
  map_smul' a b := LinearMap.ext (fun z => (A.period p E z s).map_smul a b)

theorem comparison_apply (z : A.Cohomology p k) : comparison A p E k s c z = A.period p E z s c := rfl

theorem comparison_basis {r : ℕ} (e : Module.Basis (Fin r) K (A.Cohomology p k)) :
    comparison A p E k s = Paths.comparison A p E e s := by
  ext a z
  exact (Paths.comparison_apply A p E e s a z).symm


end SharpPeriods.Variation.Covariant


end

/-! ## Periods on finite stable submodules of relative cohomology -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant

open Concrete Schemes CategoryTheory AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
    (A : Regions C f) (p : X ⟶ Schemes.affine K)
    (E : Layout (A.covering p).cochains) (k : ℕ)

/-- A finite subsystem of classes stable under all base
derivations. Neither a basis nor a presentation is needed. -/
structure Subsystem where
  carrier : Submodule K (A.Cohomology p k)
  finite : carrier.FG
  stable : ∀ τ : Derivation ℂ K K, MapsTo ((FormalConnection.gauss (A.covering p) k).apply τ) carrier carrier

def whole [Module.Finite K (A.Cohomology p k)] : Subsystem A p k :=
  ⟨⊤,Module.Finite.fg_top,fun _ _ _ => Submodule.mem_top⟩

omit [Algebra.FiniteType ℂ K] [Nontrivial K] in
theorem contains (z : A.Cohomology p k) :
    (∃ T : Subsystem A p k, z ∈ T.carrier) ↔
      Localization.FiniteOrbit (FormalConnection.gauss (A.covering p) k) z := by
  refine ⟨fun ⟨T,hz⟩ => ⟨T.carrier,T.finite,hz,T.stable⟩,?_⟩
  exact fun ⟨S,hS,hz,hs⟩ => ⟨⟨S,hS,hs⟩,hz⟩

namespace Subsystem

variable {A p k} (T : Subsystem A p k)

instance : Module.Finite K T.carrier := Module.Finite.of_fg T.finite

def action (τ : Derivation ℂ K K) (z : T.carrier) : T.carrier :=
  ⟨(FormalConnection.gauss (A.covering p) k).apply τ z,T.stable τ z.property⟩

abbrev At (s : Concrete.base K) := Dual K T.carrier s

def restrict (s : Concrete.base K) : betti p f s k →ₗ[ℂ] T.At s where
  toFun c := (comparison A p E k s c).domRestrict T.carrier
  map_add' a b := LinearMap.ext fun z => (A.period p E z.val s).map_add a b
  map_smul' a b := LinearMap.ext fun z => (A.period p E z.val s).map_smul a b

theorem computes (s : Concrete.base K) (c : betti p f s k) (z : T.carrier) :
    T.restrict E s c z = A.period p E z.val s c := rfl

variable [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]

theorem solves {s : Concrete.base K} {W : Set (Concrete.base K)}
    (N : Neighborhood s W) (β : Betti p f k) (hβ : TravelsOn p f k N.region β) :
    Solves N T.action (fun x => T.restrict E x (β x)) :=
  fun z => Concrete.computes N A p E β hβ ((contains A p k z.val).mp ⟨T,z.property⟩)

end Subsystem

end SharpPeriods.Variation.Covariant


end

/-! ## Continuing a dual functional in intrinsic coordinates -/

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

def Germ (i : unitInterval) {W : Set (Concrete.base K)} (N : Neighborhood (γ i) W) :=
  ∃ F : Family K T.carrier, Solves N T.action F ∧
    ∀ᶠ t in 𝓝 i, γ t ∈ N.region ∧ ⇑(F (γ t)) = V t

def Along := ∀ i, ∃ (W : Set (Concrete.base K)) (P : Cycles.Transport.Product (points p f) W)
    (N : Neighborhood (γ i) W), P.Joint ∧ T.Germ γ V i N

omit [Algebra.FiniteType ℂ K] [Nontrivial K] in
theorem regular (h : T.Along γ V) : Paths.Regular p f γ :=
  fun i => let ⟨W,P,N,hP,_⟩ := h i; ⟨W,P,hP,⟨N⟩⟩

variable (h : Paths.Regular p f γ) (a : betti p f u k)

def observation (i : unitInterval) : T.carrier → ℂ :=
  T.restrict E (γ i) (Paths.lift p f k γ (Paths.products p f γ h) i rfl a)

theorem at_time (i : unitInterval) {s : Concrete.base K} (hi : γ i = s) :
    T.observation E γ h a i = ⇑(T.restrict E s (Paths.lift p f k γ (Paths.products p f γ h) i hi a)) := by
  subst s
  rfl

theorem start : T.observation E γ h a 0 = ⇑(T.restrict E u a) := by
  rw [at_time T E γ h a 0 γ.source,Paths.lift_zero]

theorem stop {b : betti p f v k} (hb : Schemes.Travels p f k γ a b) :
    T.observation E γ h a 1 = ⇑(T.restrict E v b) := by
  rw [at_time T E γ h a 1 γ.target]
  have he : b = Paths.lift p f k γ (Paths.products p f γ h) 1 γ.target a :=
    (Paths.move_iff p f k γ _ 0 1 γ.source γ.target a b).mpr hb
  rw [he]

variable [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]

theorem observe (i : unitInterval) {W : Set (Concrete.base K)}
    (N : Neighborhood (γ i) W) (P : Cycles.Transport.Product (points p f) W) (hP : P.Joint) :
    T.Germ γ (T.observation E γ h a) i N := by
  let b := Paths.lift p f k γ (Paths.products p f γ h) i rfl a
  obtain ⟨β,_,hβ,hβ'⟩ := through p f W P hP (N.inside N.mem) b
  refine ⟨_,T.solves E N β (fun _ _ δ hδ => hβ δ fun i => N.inside (hδ i)),?_⟩
  have hN : γ ⁻¹' N.region ∈ 𝓝 i := γ.continuous.continuousAt (N.open_image.mem_nhds N.mem)
  filter_upwards [Paths.nearby hN] with j hj
  let δ := hj.somePath
  have he := (hβ' _ (δ.map γ.continuous) (fun s => N.inside (hj.somePath_mem s)) _).mp
    (Paths.lift_segment p f k γ (Paths.products p f γ h) i j δ a)
  exact ⟨hj.target_mem,congrArg (fun d => ⇑(T.restrict E (γ j) d)) he.symm⟩

theorem observation_along : T.Along γ (T.observation E γ h a) := by
  intro i
  obtain ⟨W,P,hP,⟨N⟩⟩ := h i
  exact ⟨W,P,N,hP,T.observe E γ h a i N P hP⟩


end SharpPeriods.Variation.Covariant.Subsystem


end

/-! ## Period comparison for individual classes of finite orbit -/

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
    (h : Paths.Regular p f γ) (a : betti p f u k)

theorem corresponds : T.Along γ V ∧ V 0 = ⇑(T.restrict E u a) ↔
    V = T.observation E γ h a := by
  refine ⟨fun ⟨hh,h₀⟩ => ?_,fun he => he.symm ▸ ⟨T.observation_along E γ h a,T.start E γ h a⟩⟩
  let G := T.observation E γ h a
  have he : IsLocallyConstant (fun t => V t = G t) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun i => ?_
    obtain ⟨W,P,N,hP,J,hJ,hj⟩ := hh i
    obtain ⟨L,hL,hl⟩ := T.observe E γ h a i N P hP
    have key : ∀ᶠ j in 𝓝 i, (V j = G j) = (∀ x ∈ N.region, J x = L x) := by
      filter_upwards [hj,hl] with j hj hl
      refine propext ⟨fun hh => unique N T.action J hJ hL hj.1 ?_,fun he => ?_⟩
      · exact DFunLike.coe_injective (hj.2.trans (hh.trans hl.2.symm))
      exact hj.2.symm.trans ((congrArg DFunLike.coe (he (γ j) hj.1)).trans hl.2)
    exact key.mono (fun j hj => hj.trans key.self_of_nhds.symm)
  have h₀' : V 0 = G 0 := h₀.trans (T.start E γ h a).symm
  exact funext (fun i => (congrFun (he.eq_const 0) i).mpr h₀')

include h in
theorem continuation : ∃! V, T.Along γ V ∧ V 0 = ⇑(T.restrict E u a) :=
  ⟨_,(T.corresponds E γ _ h a).mpr rfl,fun G hG => (T.corresponds E γ G h a).mp hG⟩

theorem every_class (hv : T.Along γ V) (h₀ : V 0 = ⇑(T.restrict E u a))
    (i : unitInterval) {s : Concrete.base K} (hs : γ i = s) (z : T.carrier) :
    V i z = A.period p E z.val s (Paths.lift p f k γ (Paths.products p f γ h) i hs a) := by
  rw [(T.corresponds E γ V h a).mp ⟨hv,h₀⟩,T.at_time E γ h a i hs]
  rfl

theorem endpoint_value (hv : T.Along γ V) (h₀ : V 0 = ⇑(T.restrict E u a))
    {b : betti p f v k} (hb : Schemes.Travels p f k γ a b) :
    V 1 = ⇑(T.restrict E v b) := by
  rw [(T.corresponds E γ V (T.regular γ V hv) a).mp ⟨hv,h₀⟩,T.stop E γ _ a hb]


end SharpPeriods.Variation.Covariant.Subsystem
