module

public import PeriodAlgebraicBundleCech.Homotopy
public import PeriodAlgebraicBundleCech.Display

@[expose] public section

/-! # A surjective endpoint map survives base change and augmentation -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCech
namespace Move
open CategoryTheory Filter Cycles.Transport Variation.Paths unitInterval
open scoped Topology
variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X]
    {a b : S} (B : Bundle S X) (γ : Path a b)
theorem square {A C D E : Type} (f : A→C) (g : D→E) (u : A≃D) (v : C≃E)
    (h : ∀ x,v (f x)=g (u x)) : Surjective f ↔ Surjective g := by
  constructor
  · intro hf y
    obtain ⟨x,rfl⟩ := v.surjective y
    obtain ⟨z,rfl⟩ := hf x
    exact ⟨u z,(h z).symm⟩
  intro hg y
  obtain ⟨x,hx⟩ := hg (v y)
  obtain ⟨z,rfl⟩ := u.surjective x
  exact ⟨z,v.injective ((h z).trans hx)⟩

theorem change {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y] {θ : S → T}
    {D : Bundle T Y} (L : Schemes.BaseChange B D θ) (k : ℕ) :
    Covers B γ k ↔ Covers D (γ.map L.base) k := by
  let H := singular k
  let e := ((forget (ModuleCat ℂ)).mapIso (H.mapIso (L.pathIso γ))).toEquiv
  apply square _ _ (L.equiv k (γ 0)) e
  intro v
  change (H.map (B.includeAt γ 0 rfl) ≫ H.map (L.pathIso γ).hom) v =
    (H.map (L.iso _).hom ≫ H.map (D.includeAt (γ.map L.base) 0 rfl)) v
  rw [← Functor.map_comp,← Functor.map_comp,L.endpoint]

theorem cech {m} {F : Cech.Family B univ m} {D : Diagram.Bundle (Cech.shape m) S}
    (P : F.Realization D) (k : ℕ) (h : D.Joint γ) :
    Surjective ((D.includeAt γ h 0 rfl).classes k) ↔ Covers B γ k := by
  have he : ∀ t,γ t∈univ := fun _ => mem_univ _
  apply square _ _ (P.equiv k (mem_univ (γ 0))) ((P.pull γ he h).equiv k)
  exact fun x => ((P.endpoint γ he h 0 rfl (mem_univ _)).natural x).symm

theorem classes {G : Diagram.Shape} {C D : Diagram.System G} (f : C.Morphism D) (k : ℕ) :
    Surjective (f.classes k) ↔ Surjective (f.betti k) :=
  square _ _ (C.identify k) (D.identify k) (fun v => (f.betti_apply k v).symm)
end Move
end SharpPeriods.AlgebraicBundleCech


end

/-! ## Ordinary stability implies the path hypothesis for the algebraic diagram -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCech
open AlgebraicBundleDiagram AlgebraicBundleSheet
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    {X Y : Schemes.Space} {C : Schemes.Cover X m} {f : Y ⟶ X}
    (B : Schemes.Regions C f) (p : X ⟶ Schemes.affine K)
    (E : AffineRings.Layout (B.covering p).cochains)
open AlgebraicBundleApproach
open Display
def Along {S X Y : Schemes.Space} (p : X ⟶ S) (f : Y ⟶ X) :=
  ∀ {x y} (γ : Path x y) k,Move.Covers (Schemes.points p f) γ k

theorem stable {S : Schemes.Space} [Smooth S.hom] (P : GeometricPeriods.Pair S) : Along P.p P.i :=
  fun γ k => Move.stable γ _ P.stable k

theorem Along.base {S T X Y : Schemes.Space} {p : X ⟶ S} {f : Y ⟶ X}
    (h : Along p f) (a : T ⟶ S) : Along (Schemes.pr₂ p a) (Schemes.pullMap p a f) :=
  fun γ k => (Move.change _ γ (Schemes.geometric p f a) k).mpr (h _ k)

include E in
theorem surjects (h : Along p f) : Surjects (diagram B p) := by
  intro u k
  let γ : Path (u 0) (u 1) := ⟨u,rfl,rfl⟩
  let A := B.covering p
  let δ := γ.map (GeometricDiagram.spec K).continuous
  let θ := γ.map (slot A E).continuous
  have t : Move.Covers (Schemes.bundle p E.base f) θ k :=
    (Move.change _ δ (Schemes.encoding p f E.base) k).mp (h δ k)
  have e := (Move.cech _ θ (B.realization p E univ) k (E.joint θ)).mpr t
  apply (Move.classes _ k).mp
  let r := Equiv.ofBijective _ ((invertible A (plain B p) E (u 0)).classes k)
  let s := Equiv.ofBijective _ ((families A (plain B p) E γ).classes k)
  exact (Move.square _ _ r s (commutes A (plain B p) E γ 0 rfl)).mpr e
end SharpPeriods.AlgebraicBundleCech
