module

public import PeriodCovariant.Monodromy
public import PeriodCovariant.Cover

@[expose] public section

/-! # Intrinsic period functions as horizontal dual sections -/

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
variable [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]

/-- Analytic continuation on a finite connection-stable
submodule of the formal relative de Rham cohomology. -/
structure Transport (T : Subsystem A p k) : Prop where
  local_eq : ∀ {s W} (N : Neighborhood s W) (β : Betti p f k),
    TravelsOn p f k N.region β → Solves N T.action (fun x => T.restrict E x (β x))
  unique : ∀ {u v} (γ : Path u v), Paths.Regular p f γ → ∀ c : betti p f u k,
    (∃! b, Schemes.Travels p f k γ c b) ∧ (∃! V, T.Along γ V ∧ V 0 = ⇑(T.restrict E u c))
  computes : ∀ {u v} (γ : Path u v) (g : Paths.Regular p f γ) (a : betti p f u k)
    (V : unitInterval → T.carrier → ℂ), T.Along γ V → V 0 = ⇑(T.restrict E u a) →
      ∀ (i : unitInterval) (s : Concrete.base K) (hs : γ i = s) (z : T.carrier),
        V i z = A.period p E z.val s (Paths.lift p f k γ (Paths.products p f γ g) i hs a)
  conjugate : ∀ {u v} (γ : Path u v) (g : Paths.Regular p f γ),
    ∃ J : T.At u ≃ₗ[ℂ] T.At v, ∀ c, J (T.restrict E u c) = T.restrict E v (Paths.bettiMove p γ g c)
  propagation : ∀ {u v} (γ : Path u v), Paths.Regular p f γ →
    (Injective (T.restrict E u) ↔ Injective (T.restrict E v)) ∧
    (Surjective (T.restrict E u) ↔ Surjective (T.restrict E v))
  germs : ∀ z : T.carrier, ∃ U, ∀ x, Paths.Suitable p f x → ∀ a b,
    SameGerm A p E k z.val x a b ↔ T.test E z U x a b

theorem transport_verified (T : Subsystem A p k) : Transport A p E k T where
  local_eq := T.solves E
  unique γ h c := ⟨Paths.travels p f k γ (Paths.products p f γ h) c,T.continuation E γ h c⟩
  computes γ g a V hV h₀ i _ hs z := T.every_class E γ V g a hV h₀ i hs z
  conjugate γ g := T.conjugate E γ g
  propagation γ g := T.comparison_iff E γ g
  germs z := T.finite_germ E z


end SharpPeriods.Variation.Covariant


end

/-! ## Period branches on quantified semialgebraic parameter domains -/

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
open SharpLN.SmoothSA
variable [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
    (T : Subsystem A p k) (z : T.carrier)
    {b d j : ℕ} {U : Set (RealSpace (b + E.base.dim))} (h : Used E.base U)
    {L : Type} (l : RealSpace (b + E.base.dim) → L)
    (out : Fin d → ℂ →L[ℝ] ℝ) (P : Finset (Pol (b+E.base.dim+j)))

structure Branches : Prop where
  comparison : ∀ v, T.Initial E z h l v ↔ Paths.Scalar.SmoothProducts A p E h ∧ A.Continued p E z.val h l v
  estimate : ∀ v, T.Initial E z h l v → Paths.Scalar.Estimate A p E z.val (U:=U) v out P
  arbitrary : T.Full E h l → ∀ v, T.HorizontalInitial E z h l v → Paths.Scalar.Estimate A p E z.val (U:=U) v out P
  loops : Paths.Scalar.SmoothProducts A p E h → ∀ (x : U) (a : betti p f (h.point x) k),
    T.Invariant E z h l x a ↔ T.Independent E z h l x a
  construct : ∀ {I : Type} (q : I → U) (a : ∀ i, betti p f (h.point (q i)) k),
    Paths.Scalar.SmoothProducts A p E h →
    (∀ y : U, ∃! i, Paths.Scalar.Connected A p E l (q i) y) →
    (∀ i, T.Invariant E z h l (q i) (a i)) →
    ∃ v, (∀ x w, T.Arrival E z h l q a x w ↔ w = v x.val) ∧ T.Initial E z h l v ∧
      Paths.Scalar.Estimate A p E z.val (U:=U) v out P

theorem branches_verified (hd : d ≤ 2) (hp : CutDomain P U l) : Branches A p E k T z h l out P where
  comparison v := T.initial_iff E z h l v
  estimate v := T.estimate E z h l v out hd P hp
  arbitrary hf v := T.arbitrary E z h l v out hd P hp hf
  loops hr x a := T.monodromy E z h l hr x a
  construct q a hr hq ha := T.price_from_loops E z h l q a hr hq ha out hd P hp


end SharpPeriods.Variation.Covariant


end

/-! ## Intrinsic Gauss–Manin periods of closed scheme pairs -/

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
open SharpLN.SmoothSA
variable [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]

structure PairClaims : Prop where
  covariant : ∀ T : Subsystem A p k, Transport A p E k T
  matrix : ∀ {r : ℕ} (e : Module.Basis (Fin r) K (A.Cohomology p k))
    {u v} (γ : Path u v) (h : Paths.Regular p f γ) (a : betti p f u k),
      (∃! J, Paths.Along A p e γ J ∧ J 0 = vector A p E e u a) ∧
      (∀ J, Paths.Along A p e γ J → J 0 = vector A p E e u a →
        ∀ (i : unitInterval) (s : Concrete.base K) (hs : γ i = s) (z : A.Cohomology p k),
          functional A p e s (J i) z = A.period p E z s (Paths.lift p f k γ (Paths.products p f γ h) i hs a))
  covers : ∀ {n : ℕ} {D : Cover X n} (B : Regions D f) (F : Layout (B.covering p).cochains),
    ∃ g : Isomorphism A p E k B F, ∀ (T : Subsystem A p k)
      {u v : Concrete.base K} (γ : Path u v) (V : unitInterval → (g.image T).carrier → ℂ),
        (g.image T).Along γ V ↔ T.Along γ (g.pull T V)
  prices : ∀ (T : Subsystem A p k) (z : T.carrier)
    {b d j : ℕ} {U : Set (RealSpace (b + E.base.dim))} (h : Used E.base U)
    {L : Type} (l : RealSpace (b + E.base.dim) → L)
    (out : Fin d → ℂ →L[ℝ] ℝ) (P : Finset (Pol (b+E.base.dim+j))),
      d ≤ 2 → CutDomain P U l → Branches A p E k T z h l out P

theorem pair_verified : PairClaims A p E k where
  covariant := transport_verified A p E k
  matrix e _ _ γ h a := ⟨Paths.continuation A p E e γ h a,
    fun J hJ hj i _ hs z => Paths.every_class A p E e γ J h a hJ hj i hs z⟩
  covers B F := ⟨canonical A p E k B F,fun T _ _ γ V =>
    (canonical A p E k B F).continuation_iff T γ V⟩
  prices T z _ _ _ _ h _ l out P := branches_verified A p E k T z h l out P

/-- The instances and the geometric hypotheses all appear
inside the statement. -/
structure Claims : Prop where
  smooth : ∀ {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {s : Concrete.base K} {W : Set (Concrete.base K)},
    SmoothAt s → W ∈ 𝓝 s → Nonempty (Neighborhood s W)
  betti : ∀ {S X Y : Schemes.Space} (p : X ⟶ S) (f : Y ⟶ X)
    [∀ s : Schemes.Point S, IsClosedImmersion s.left] (k : ℕ)
    {u v : Schemes.Point S} (γ : Path u v), Paths.Products p f γ →
      ∀ c : betti p f u k, ∃! d, Schemes.Travels p f k γ c d
  homotopy : ∀ {S X Y : Schemes.Space} (p : X ⟶ S) (f : Y ⟶ X)
    [∀ s : Schemes.Point S, IsClosedImmersion s.left] (k : ℕ)
    {M : Type} [TopologicalSpace M] (g : C(M,Schemes.Point S)) (h : Square.TrivialOn p f g)
    {u v : M} {γ δ : Path u v}, γ.Homotopic δ → Square.transport p f k g h γ = Square.transport p f k g h δ
  periods : ∀ {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
    (A : Regions C f) (p : X ⟶ Schemes.affine K)
    (E : Layout (A.covering p).cochains) (k : ℕ)
    [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left], PairClaims A p E k

theorem verified : Claims := ⟨@local_chart,@Paths.travels,@Square.transport_eq,@pair_verified⟩


end SharpPeriods.Variation.Covariant
