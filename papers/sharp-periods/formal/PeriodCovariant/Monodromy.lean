module

public import PeriodCovariant.Germ
public import PeriodCovariant.Homotopy

@[expose] public section

/-! # Transport preserves equality of scalar period germs -/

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
    (z : T.carrier)

theorem propagate_germ (h : Paths.Regular p f γ) {a b : betti p f u k} {c d : betti p f v k}
    (ha : Schemes.Travels p f k γ a c) (hb : Schemes.Travels p f k γ b d) :
    SameGerm A p E k z.val u a b ↔ SameGerm A p E k z.val v c d := by
  have hu : Paths.Suitable p f u := γ.source ▸ h 0
  have hv : Paths.Suitable p f v := γ.target ▸ h 1
  rw [T.same_iff E u a b z hu,T.same_iff E v c d z hv]
  obtain ⟨F,hF⟩ := (T.cyclic z).conjugate E γ h
  have hc : c = Paths.bettiMove p γ h a :=
    (Paths.move_iff p f k γ (Paths.products p f γ h) 0 1 γ.source γ.target _ _).mpr ha
  have hd : d = Paths.bettiMove p γ h b :=
    (Paths.move_iff p f k γ (Paths.products p f γ h) 0 1 γ.source γ.target _ _).mpr hb
  rw [hc,hd,← hF,← hF,F.injective.eq_iff]

omit [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left] in
theorem same_value {a b : betti p f u k} (h : SameGerm A p E k z.val u a b) :
    A.period p E z.val u a = A.period p E z.val u b := by
  obtain ⟨W,N,β,η,_,_,ha,hb,hg⟩ := h
  exact ha ▸ hb ▸ hg.self_of_nhds


end SharpPeriods.Variation.Covariant.Subsystem


end

/-! ## Scalar monodromy on a labeled path component -/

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

variable (hr : Paths.Scalar.SmoothProducts A p E h) (x : ↥U) (a : betti p f (h.point x) k)

def Invariant :=
  ∀ γ : Path x x, (∀ i, l (γ i).val = l x.val) →
    ∀ d, Schemes.Travels p f k (γ.map h.continuous) a d →
      SameGerm A p E k z.val (h.point x) a d

def Independent :=
  ∀ (y : ↥U) (γ δ : Path x y), (∀ i, l (γ i).val = l x.val) → (∀ i, l (δ i).val = l x.val) →
    ∀ c d, Schemes.Travels p f k (γ.map h.continuous) a c →
      Schemes.Travels p f k (δ.map h.continuous) a d → SameGerm A p E k z.val (h.point y) c d

omit [Algebra.FiniteType ℂ K] [Nontrivial K] [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left] in
include hr in
theorem parameter_products : Square.TrivialOn p f h.point := by
  intro y
  obtain ⟨W,P,hP,⟨N⟩⟩ := hr y
  exact ⟨W,P,hP,h.continuous.continuousAt (mem_of_superset (N.open_image.mem_nhds N.mem) N.inside)⟩

include hr in
theorem monodromy : T.Invariant E z h l x a ↔ T.Independent E z h l x a := by
  let g : C(U,Concrete.base K) := ⟨h.point,h.continuous⟩
  have hP : Square.TrivialOn p f g := parameter_products E h hr
  constructor
  · intro hl y γ δ hγ hδ c d hc hd
    have hs : ∀ i, l (γ.symm i).val = l y.val := by
      have he : l y.val = l x.val := γ.target ▸ hγ 1
      exact fun i => (hγ (unitInterval.symm i)).trans he.symm
    let e := Square.transport p f k g hP γ.symm d
    have he := (Square.transport_iff p f k g hP γ.symm d e).mpr rfl
    have he' : Schemes.Travels p f k ((δ.trans γ.symm).map h.continuous) a e := by
      rw [Path.map_trans]
      exact Paths.compose p f k _ _ hd he
    have hloop := hl _ (Paths.fixed δ γ.symm (fun t => l t.val) hδ hs) e he'
    have ht : Schemes.Travels p f k (γ.map h.continuous) e d := by
      have := Paths.reverse p f k (γ.map h.continuous).symm he
      rwa [Path.symm_symm] at this
    exact (T.propagate_germ E (γ.map h.continuous) z (fun i => hr (γ i)) hc ht).mp hloop
  intro hi γ hγ d hd
  have he : Schemes.Travels p f k ((Path.refl x).map h.continuous) a a := by
    apply (Square.transport_iff p f k g hP (Path.refl x) a a).mpr
    rw [Square.transport_refl]
    rfl
  exact hi x (Path.refl x) γ (fun _ => rfl) hγ a d he hd

include hr in
theorem nullhomotopic (hn : ∀ γ : Path x x, (∀ i, l (γ i).val = l x.val) → γ.Homotopic (Path.refl x)) :
    T.Invariant E z h l x a := by
  let g : C(U,Concrete.base K) := ⟨h.point,h.continuous⟩
  have hP : Square.TrivialOn p f g := parameter_products E h hr
  intro γ hγ d hd
  have hh := (Square.transport_iff p f k g hP γ a d).mp hd
  rw [Square.transport_eq p f k g hP (hn γ hγ),Square.transport_refl] at hh
  have he : d = a := hh
  rw [he,T.same_iff E _ a a z (hr x)]


end SharpPeriods.Variation.Covariant.Subsystem


end

/-! ## Constructing and pricing the scalar from initial germs -/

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

variable {I : Type} (q : I → ↥U) (a : ∀ i, betti p f (h.point (q i)) k)

/-- The scalar value by some path from one of the
prescribed starting points. -/
def Arrival (y : ↥U) (w : ℂ) :=
  ∃ (i : I) (γ : Path (q i) y), (∀ j, l (γ j).val = l (q i).val) ∧
    ∃ d, Schemes.Travels p f k (γ.map h.continuous) (a i) d ∧ A.period p E z.val (h.point y) d = w

variable (hr : Paths.Scalar.SmoothProducts A p E h)
    (hq : ∀ y : ↥U, ∃! i, Paths.Scalar.Connected A p E l (q i) y)
    (ha : ∀ i, T.Invariant E z h l (q i) (a i))

include hr hq ha in
theorem arrival (y : ↥U) : ∃! w, T.Arrival E z h l q a y w := by
  obtain ⟨i,⟨γ,hγ⟩,hi⟩ := hq y
  obtain ⟨d,hd,_⟩ := Paths.travels p f k (γ.map h.continuous) (Paths.products _ _ _ (fun i => hr (γ i))) (a i)
  refine ⟨_,⟨i,γ,hγ,d,hd,rfl⟩,?_⟩
  rintro w ⟨j,δ,hδ,c,hc,rfl⟩
  have he := hi j ⟨δ,hδ⟩
  subst j
  exact T.same_value E z ((T.monodromy E z h l hr (q i) (a i)).mp (ha i) _ δ γ hδ hγ c d hc hd)

def branchValue (u : RealSpace (b+E.base.dim)) :=
  if hu : u ∈ U then (T.arrival E z h l q a hr hq ha ⟨u,hu⟩).choose else 0

theorem value_iff (y : ↥U) (w : ℂ) :
    T.Arrival E z h l q a y w ↔ w = T.branchValue E z h l q a hr hq ha y.val := by
  unfold branchValue
  rw [dite_eq_left y.property]
  exact ⟨(T.arrival E z h l q a hr hq ha y).choose_spec.2 w,
    fun he => he.symm ▸ (T.arrival E z h l q a hr hq ha y).choose_spec.1⟩

theorem branch_initial : T.Initial E z h l (T.branchValue E z h l q a hr hq ha) := by
  intro y
  obtain ⟨i,hi,_⟩ := hq y
  refine ⟨q i,hi,a i,fun x γ hγ => ?_⟩
  have hh : Paths.Regular p f (γ.map h.continuous) := fun t => hr (γ t)
  obtain ⟨d,hd,_⟩ := Paths.travels p f k _ (Paths.products p f _ hh) (a i)
  obtain ⟨V,⟨hv,h₀⟩,_⟩ := T.continuation E _ hh (a i)
  refine ⟨V,hv,h₀,(congrFun (T.endpoint_value E _ V (a i) hv h₀ hd) z).trans ?_⟩
  exact (T.value_iff E z h l q a hr hq ha _ _).mp ⟨i,γ,hγ,d,hd,rfl⟩

include hr hq ha in
/-- No graph of a value function is part of the input. Equality
of the scalar germs after based loops suffices. -/
theorem price_from_loops {y j : ℕ} (out : Fin y → ℂ →L[ℝ] ℝ) (hy : y ≤ 2)
    (P : Finset (Pol (b+E.base.dim+j))) (hs : CutDomain P U l) :
    ∃ v, (∀ x w, T.Arrival E z h l q a x w ↔ w = v x.val) ∧ T.Initial E z h l v ∧
      Paths.Scalar.Estimate A p E z.val (U:=U) v out P := by
  have hi := T.branch_initial E z h l q a hr hq ha
  exact ⟨_,T.value_iff E z h l q a hr hq ha,hi,T.estimate E z h l _ out hy P hs hi⟩


end SharpPeriods.Variation.Covariant.Subsystem
