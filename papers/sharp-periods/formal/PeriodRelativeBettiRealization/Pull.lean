module

public import PeriodRelativeBettiRealization.Canonical
public import PeriodGeometricStrata.Periods

@[expose] public section

/-!
# Base changes of algebraic pairings and scalar continuation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.PerversePeriods

open scoped BigOperators

open CategoryTheory AlgebraicGeometry GeometricPeriods AlgebraicBundle
open scoped Schemes AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard


open Set SharpLN.LN GeometricStrata
open scoped Classical RelativeBetti.Geometric

variable {S T : Schemes.Space} [Smooth S.hom] [Smooth T.hom]
  {P : Pair S} {Q : Pair T} {f : T ⟶ S} (C : GeometricComparison.Compatible P Q f)
  {k v : ℕ} {U : Locus.Domain S k} {a : Reading P k v} {g : RealSpace k → Hodge.Vec v}

def pull (a : Reading P k v) : Reading Q k v :=
  fun t x b => a t (Schemes.along f x) (C.toCycle x b)

theorem branch (h : Branch P U a g) : Branch Q (restrict U f) (pull C a) g := by
  intro x
  let q := param U f
  obtain ⟨b,hb⟩ := h (q x)
  change P.cycles (Schemes.along f x.val.2) at b
  refine ⟨(C.toCycle x.val.2).symm b,fun y γ c hc => ?_⟩
  have ht := C.along (γ.map (Locus.up (restrict U f)).continuous) hc
  erw [LinearEquiv.apply_symm_apply] at ht
  exact hb (q y) (γ.map q.continuous) (C.toCycle _ c) ht

theorem algebraic (D : Image P) (E : Image Q) [QuasiCompact f.left]
    (hD : RegularSingular D.F) (hE : Rational E.F) (h : D.Algebraic U a) :
    E.Algebraic (restrict U f) (pull C a) := by
  obtain ⟨I,rfl,hI⟩ := h
  refine ⟨I.image (pullTest f),?_,?_⟩
  · ext z
    simp only [GeometricStrata.restrict,mem_ofPred_eq,mem_iUnion,Finset.mem_image]
    constructor
    · rintro ⟨A,hA,hw⟩
      refine ⟨pullTest f A,⟨A,hA,rfl⟩,?_⟩
      rw [incidence]
      exact hw
    rintro ⟨_,⟨A,hA,rfl⟩,hw⟩
    rw [incidence] at hw
    exact ⟨A,hA,hw⟩
  intro B hB
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨s,hs⟩ := hI A hA
  choose w hw _ using fun i => AlgebraicBundleRestriction.periods C D E hE hD le_rfl (s i)
  refine ⟨w,fun t x hx => ?_⟩
  have hp : (t,x) ∈ Locus.incidence (pullTest f A) := hx
  rw [incidence] at hp
  apply funext fun b => funext fun i => ?_
  change a t _ _ _ = E.period _ _ _
  rw [hs t (Schemes.along f x) hp]
  exact (hw i x hx.1 b).symm

def compatibleOf (b : Schemes.Point T → Schemes.Point S) (hc : Continuous b)
    (e : b = Schemes.along f)
    (r : ∀ x, Q.cycles x ≃ₗ[ℂ] P.cycles (b x))
    (h : ∀ {x y : Schemes.Point T} (γ : Path x y) {z w}, Q.Travels γ z w →
      P.Travels (γ.map hc) (r x z) (r y w)) : GeometricComparison.Compatible P Q f := by
  subst b
  exact ⟨r,h⟩

variable {V : Schemes.Space} [LocallyOfFiniteType V.hom] (u : V ⟶ S)
  (L : RelativeBetti.Geometric.Piece V)
  (h : RelativeBetti.Geometric.Supports (Schemes.pr₂ P.p u) (Schemes.pullMap P.p u P.i) L.support)

def composite [CompactSpace V.left] : GeometricComparison.Compatible P
    (family (Schemes.pr₂ P.p u) (Schemes.pullMap P.p u P.i) P.degree L h) (L.enter ≫ u) := by
  let t := lin (Schemes.pr₂ P.p u) (Schemes.pullMap P.p u P.i) P.degree L.enter
  let r := lin P.p P.i P.degree u
  refine compatibleOf _ ((Schemes.continuous_along u).comp (Schemes.continuous_along L.enter))
    (Schemes.along_comp _ _).symm (fun x => (t x).trans (r (Schemes.along L.enter x))) ?_
  intro x y γ a b ht
  let δ := γ.map (Schemes.continuous_along L.enter)
  have hd : Schemes.Travels (Schemes.pr₂ P.p u) (Schemes.pullMap P.p u P.i) P.degree δ (t x a) (t y b) :=
    (Schemes.base_travels (Schemes.pr₂ P.p u) (Schemes.pullMap P.p u P.i) P.degree L.enter γ a b).mp ht
  exact (Schemes.base_travels P.p P.i P.degree u δ (t x a) (t y b)).mp hd

end SharpPeriods.PerversePeriods
