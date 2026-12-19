module

public import PeriodBetti.Comparison
public import PeriodBetti.Composition
public import PeriodSchemePeriods.TruePaths
public import PeriodSchemePeriods.Atoms

@[expose] public section

/-! # Scalar monodromy for initial classes on the parameter components -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Paths.Scalar


open Concrete

open Schemes CategoryTheory AlgebraicGeometry Matrix

variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {s : Concrete.base K} {W : Set (Concrete.base K)} (N : Neighborhood s W)
    {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
    (A : Regions C f) (p : X ⟶ Schemes.affine K)
    (E : Layout (A.covering p).cochains) [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
    {k r : ℕ} (e : Module.Basis (Fin r) K (A.Cohomology p k))

    (z : A.Cohomology p k) {b : ℕ} {U : Set (RealSpace (b + E.base.dim))} (h : Used E.base U)
    {L : Type} (l : RealSpace (b + E.base.dim) → L) (v : RealSpace (b + E.base.dim) → ℂ)

def Connected (x y : ↥U) := ∃ γ : Path x y, ∀ i, l (γ i).val = l x.val

/-- Only the scalar obtained by evaluating the designated class
is required to be single-valued. -/
def From (x : ↥U) (w : Horizontal.Vector r) :=
  ∀ (y : ↥U) (γ : Path x y), (∀ i, l (γ i).val = l x.val) →
    ∃ V, Along A p e (γ.map h.continuous) V ∧ V 0 = w ∧ functional A p e (h.point y) (V 1) z = v y.val

/-- An initial cycle anywhere in each labeled path component. -/
def Initial :=
  ∀ y : ↥U, ∃ x, Connected A p E l x y ∧
    ∃ c : betti p f (h.point x) k, From A p E e z h l v x (vector A p E e (h.point x) c)

def SmoothProducts := ∀ y : ↥U, Suitable p f (h.point y)

omit [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left] in
theorem suitable (hi : Initial A p E e z h l v) : SmoothProducts A p E h := by
  intro y
  obtain ⟨x,⟨γ,hγ⟩,c,hc⟩ := hi y
  obtain ⟨V,hV,_⟩ := hc y γ hγ
  have ht := regular A p e _ V hV 1
  rwa [(γ.map h.continuous).target] at ht

theorem continued (hi : Initial A p E e z h l v) : A.Continued p E z h l v := by
  have hr := suitable A p E e z h l v hi
  intro y
  obtain ⟨x,⟨γ,hγ⟩,c,hc⟩ := hi y
  obtain ⟨d,hd,_⟩ := travels p f k (γ.map h.continuous) (products _ _ _ (fun i => hr (γ i))) c
  refine ⟨d,fun u δ hδ => ?_⟩
  obtain ⟨a,ha,_⟩ := travels p f k (δ.map h.continuous) (products _ _ _ (fun i => hr (δ i))) d
  have h' : Schemes.Travels p f k ((γ.trans δ).map h.continuous) c a := by
    rw [Path.map_trans]
    exact compose p f k _ _ hd ha
  obtain ⟨V,hV,h₀,hv⟩ := hc u (γ.trans δ) (fixed γ δ (fun t => l t.val) hγ hδ)
  exact ⟨a,ha,(endpoint_value A p E e _ V c hV h₀ h' z).trans hv⟩

theorem initial_iff : Initial A p E e z h l v ↔ SmoothProducts A p E h ∧ A.Continued p E z h l v := by
  refine ⟨fun hi => ⟨suitable A p E e z h l v hi,continued A p E e z h l v hi⟩,
    fun ⟨hr,hi⟩ y => ?_⟩
  obtain ⟨c,hc⟩ := hi y
  refine ⟨y,⟨Path.refl _,fun _ => rfl⟩,c,fun x γ hγ => ?_⟩
  obtain ⟨d,hd,hv⟩ := hc x γ hγ
  obtain ⟨V,⟨hV,h₀⟩,_⟩ := continuation A p E e (γ.map h.continuous) (fun i => hr (γ i)) c
  exact ⟨V,hV,h₀,(endpoint_value A p E e _ V c hV h₀ hd z).symm.trans hv⟩


end SharpPeriods.Variation.Paths.Scalar


end

/-! ## Exact sharp price of scalar Gauss–Manin branches -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Paths.Scalar


open Concrete

open Schemes CategoryTheory AlgebraicGeometry Matrix

variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {s : Concrete.base K} {W : Set (Concrete.base K)} (N : Neighborhood s W)
    {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
    (A : Regions C f) (p : X ⟶ Schemes.affine K)
    (E : Layout (A.covering p).cochains) [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
    {k r : ℕ} (e : Module.Basis (Fin r) K (A.Cohomology p k))

    (z : A.Cohomology p k) {b : ℕ} {U : Set (RealSpace (b + E.base.dim))} (h : Used E.base U)
    {L : Type} (l : RealSpace (b + E.base.dim) → L) (v : RealSpace (b + E.base.dim) → ℂ)

open SharpLN.SmoothSA

/-- Arbitrary initial horizontal functionals. -/
def HorizontalInitial :=
  ∀ y : ↥U, ∃ x, Connected A p E l x y ∧ ∃ w, From A p E e z h l v x w

/-- Surjectivity at a single point of each labeled component
is sufficient to allow arbitrary initial functionals. -/
def Full :=
  ∀ y : ↥U, ∃ x, Connected A p E l x y ∧ Surjective (comparison A p E e (h.point x))

theorem realize (hv : HorizontalInitial A p E e z h l v) (hf : Full A p E e h l) :
    Initial A p E e z h l v := by
  have hr : SmoothProducts A p E h := by
    intro y
    obtain ⟨x,⟨γ,hγ⟩,w,hw⟩ := hv y
    obtain ⟨V,hV,_⟩ := hw y γ hγ
    have ht := regular A p e _ V hV 1
    rwa [(γ.map h.continuous).target] at ht
  intro y
  obtain ⟨x,hx,w,hw⟩ := hv y
  obtain ⟨u,⟨γ,_⟩,hu⟩ := hf x
  have hs := (comparison_iff A p E e (γ.map h.continuous) (fun i => hr (γ i))).2.mp hu
  obtain ⟨c,rfl⟩ := period_initial A p E e hs w
  exact ⟨x,hx,c,hw⟩

theorem horizontal_iff (hf : Full A p E e h l) :
    HorizontalInitial A p E e z h l v ↔ SmoothProducts A p E h ∧ A.Continued p E z h l v := by
  rw [← initial_iff A p E e z h l v]
  refine ⟨fun hv => realize A p E e z h l v hv hf,fun hi y => ?_⟩
  obtain ⟨x,hx,c,hc⟩ := hi y
  exact ⟨x,hx,_,hc⟩

variable {y j : ℕ} (out : Fin y → ℂ →L[ℝ] ℝ) (hy : y ≤ 2)
    (s : Finset (Pol (b+E.base.dim+j))) (hs : CutDomain s U l)

def parameterized (hi : Initial A p E e z h l v) : Parameterized p A E z b y j :=
  ⟨L,l,U,s,hs,h,out,hy,v,(A.continued_iff p E z h l v).mp (continued A p E e z h l v hi)⟩

attribute [local irreducible] Counts.upper

/-- The charge uses intrinsic class and slot data. No size
parameter for the solutions, initial classes or chart changes
appears. -/
def Estimate :=
  let T := Counts.upper 582 (max (b+E.base.dim+2) (A.size p E z))
  let G := AlgebraicPairs.graph U v out
  Psi (b+y) G T ((T+3)*(testBudget s+T+2)^cadExponent (b+E.base.dim+j)) ∧
    ∀ M, Converse.Integrals M → Converse.Def M G

include hs hy in
theorem estimate (hi : Initial A p E e z h l v) : Estimate A p E z (U:=U) v out s :=
  (parameterized A p E e z h l v out hy s hs hi).estimate

include hs hy in
theorem arbitrary (hf : Full A p E e h l) (hi : HorizontalInitial A p E e z h l v) :
    Estimate A p E z (U:=U) v out s :=
  estimate A p E e z h l v out hy s hs (realize A p E e z h l v hi hf)


end SharpPeriods.Variation.Paths.Scalar
