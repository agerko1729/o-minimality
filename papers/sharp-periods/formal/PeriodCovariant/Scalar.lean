module

public import PeriodCovariant.Subsystem
public import PeriodBetti.Scalar

@[expose] public section

/-! # Sharp periods on a finite stable subsystem of classes -/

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

/-- Horizontal continuation from one functional. Only its value
on the designated class is prescribed at the other points. -/
def From (x : ↥U) (F : T.At (h.point x)) :=
  ∀ (y : ↥U) (γ : Path x y), (∀ i, l (γ i).val = l x.val) →
    ∃ V, T.Along (γ.map h.continuous) V ∧ V 0 = ⇑F ∧ V 1 z = v y.val

def Initial :=
  ∀ y : ↥U, ∃ x, Paths.Scalar.Connected A p E l x y ∧
    ∃ c : betti p f (h.point x) k, T.From E z h l v x (T.restrict E (h.point x) c)

omit [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left] in
theorem suitable (hi : T.Initial E z h l v) : Paths.Scalar.SmoothProducts A p E h := by
  intro y
  obtain ⟨x,⟨γ,hγ⟩,c,hc⟩ := hi y
  obtain ⟨V,hV,_⟩ := hc y γ hγ
  have ht := T.regular _ V hV 1
  rwa [(γ.map h.continuous).target] at ht

theorem continued (hi : T.Initial E z h l v) : A.Continued p E z.val h l v := by
  have hr := T.suitable E z h l v hi
  intro y
  obtain ⟨x,⟨γ,hγ⟩,c,hc⟩ := hi y
  obtain ⟨d,hd,_⟩ := Paths.travels p f k (γ.map h.continuous) (Paths.products _ _ _ (fun i => hr (γ i))) c
  refine ⟨d,fun u δ hδ => ?_⟩
  obtain ⟨a,ha,_⟩ := Paths.travels p f k (δ.map h.continuous) (Paths.products _ _ _ (fun i => hr (δ i))) d
  have h' : Schemes.Travels p f k ((γ.trans δ).map h.continuous) c a := by
    rw [Path.map_trans]
    exact Paths.compose p f k _ _ hd ha
  obtain ⟨V,hV,h₀,hv⟩ := hc u (γ.trans δ) (Paths.fixed γ δ (fun t => l t.val) hγ hδ)
  exact ⟨a,ha,(congrFun (T.endpoint_value E _ V c hV h₀ h') z).symm.trans hv⟩

theorem initial_iff : T.Initial E z h l v ↔ Paths.Scalar.SmoothProducts A p E h ∧ A.Continued p E z.val h l v := by
  refine ⟨fun hi => ⟨T.suitable E z h l v hi,T.continued E z h l v hi⟩,fun ⟨hr,hi⟩ y => ?_⟩
  obtain ⟨c,hc⟩ := hi y
  refine ⟨y,⟨Path.refl _,fun _ => rfl⟩,c,fun x γ hγ => ?_⟩
  obtain ⟨d,hd,hv⟩ := hc x γ hγ
  obtain ⟨V,⟨hV,h₀⟩,_⟩ := T.continuation E (γ.map h.continuous) (fun i => hr (γ i)) c
  exact ⟨V,hV,h₀,(congrFun (T.endpoint_value E _ V c hV h₀ hd) z).trans hv⟩

theorem basis_iff {r : ℕ} (e : Module.Basis (Fin r) K (A.Cohomology p k)) :
    T.Initial E z h l v ↔ Paths.Scalar.Initial A p E e z.val h l v :=
  (T.initial_iff E z h l v).trans (Paths.Scalar.initial_iff A p E e z.val h l v).symm

variable {y j : ℕ} (out : Fin y → ℂ →L[ℝ] ℝ) (hy : y ≤ 2)
    (s : Finset (Pol (b+E.base.dim+j))) (hs : CutDomain s U l)

def parameterized (hi : T.Initial E z h l v) : Parameterized p A E z.val b y j :=
  ⟨L,l,U,s,hs,h,out,hy,v,(A.continued_iff p E z.val h l v).mp (T.continued E z h l v hi)⟩

attribute [local irreducible] Counts.upper

include hs hy in
theorem estimate (hi : T.Initial E z h l v) : Paths.Scalar.Estimate A p E z.val (U:=U) v out s :=
  (T.parameterized E z h l v out hy s hs hi).estimate


end SharpPeriods.Variation.Covariant.Subsystem
