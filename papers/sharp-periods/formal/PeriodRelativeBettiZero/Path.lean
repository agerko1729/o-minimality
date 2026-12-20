module

public import PeriodRelativeBettiZero.Mapping
public import PeriodRelativeBettiZero.Images
public import PeriodRationalHodge.Fiber

@[expose] public section

/-!
# Ordinary path transport permutes the components surviving in relative homology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Zero

open scoped BigOperators

open CategoryTheory Set Function Module Cycles.Transport unitInterval
open scoped Classical

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X)
  (h : Local.Stable F) {s t : S} (γ : Path s t) (i : I) {x : S} (hx : γ i = x)

def entry : F.pair x ⟶ F.bundle.pull γ := (F.iso x).hom ≫ F.bundle.includeAt γ i hx

theorem entering : F.enter 0 γ i hx = ((singular 0).map (entry F γ i hx)).hom := by
  unfold entry
  rw [Functor.map_comp]
  rfl

include h in
theorem entry_preserves : Preserves (generators (F.pair x)) (generators (F.bundle.pull γ)) (F.enter 0 γ i hx) := by
  have a := Local.faithful F 0 γ h i hx
  rw [entering] at a ⊢
  exact send_basis (singularPairs.map (entry F γ i hx)) ℂ a

theorem permutation : ∃ g : indices (F.pair s) ≃ indices (F.pair x),
    RationalHodge.chain F 0 h γ i hx = (generators (F.pair s)).equiv (generators (F.pair x)) g :=
  permutes (generators (F.pair s)) (generators (F.pair x)) _
    (match_basis (generators (F.pair s)) (generators (F.pair x)) (generators (F.bundle.pull γ))
      (F.enter 0 γ 0 γ.source) (F.enter 0 γ i hx) _ (entry_preserves F h γ 0 γ.source)
      (entry_preserves F h γ i hx) (Local.faithful F 0 γ h i hx) (RationalHodge.enters F 0 h γ i hx))

/-- The same permutation acts on the values of all cohomology classes. -/
theorem permutes_values : ∃ g : indices (F.pair s) ≃ indices (F.pair x), ∀ (a : F.V 0 s) j,
    RationalHodge.along F 0 h γ i hx a (generators (F.pair x) (g j)) = a (generators (F.pair s) j) := by
  obtain ⟨g,hg⟩ := permutation F h γ i hx
  refine ⟨g,fun a j => ?_⟩
  have e := RationalHodge.evaluate F 0 h γ i hx (generators (F.pair s) j) a
  rw [hg,Basis.equiv_apply] at e
  exact e

variable (s t : S) [Finite (indices (F.pair s))]

theorem finite_between :
    (range (fun γ : Path s t => RationalHodge.along F 0 h γ 1 γ.target)).Finite := by
  let f (g : indices (F.pair s) ≃ indices (F.pair t)) :=
    ((generators (F.pair s)).equiv (generators (F.pair t)) g).symm.dualMap
  refine (finite_range f).subset ?_
  rintro _ ⟨γ,rfl⟩
  obtain ⟨g,e⟩ := permutation F h γ 1 γ.target
  exact ⟨g,congrArg (fun a : F.hom 0 s ≃ₗ[ℂ] F.hom 0 t => a.symm.dualMap) e.symm⟩

open AlgebraicGeometry GeometricPeriods
open scoped Schemes

variable {Q : Schemes.Space} [Smooth Q.hom] (P : Pair Q) (hd : P.degree = 0) (a b : Schemes.Point Q)

theorem finite_components : Finite (indices (P.space.pair a)) := by
  let _ := finite_fibers P.p P.i 0 a
  exact finite_indices _

include hd in
theorem between : (range (fun γ : Path a b => RationalHodge.fiber P γ 1 γ.target)).Finite := by
  let _ := finite_components P a
  unfold RationalHodge.fiber
  rw [hd]
  exact finite_between P.space P.stable a b

include hd in
theorem finite : (range (fun γ : Path a a => RationalHodge.fiber P γ 1 γ.target)).Finite :=
  between P hd a a

end SharpPeriods.RelativeBetti.Zero
