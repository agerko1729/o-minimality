module

public import PeriodGenericCover.Diagram
public import PeriodReducible.Independent

@[expose] public section

/-!
# Affine intersection diagrams on a projective ambient scheme
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GenericCover

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Reducible AlgebraicPairs Cech FormalComparison.Pair SmoothProj MvPolynomial

open scoped Classical

variable {K : Type} [Field K] {R ι : Type} [LinearOrder ι] [Fintype ι] [CommRing R] [Algebra K R]
  {𝒜 : ℕ → Submodule K R} [GradedRing 𝒜] {p : ι → R} (V : Member (AlgebraicGeometry.Proj 𝒜))
  (h : Proj.Standard K p 𝒜) (C : SmoothProj.Cover K p)

def charts : C.Dim → (AlgebraicGeometry.Proj 𝒜).Opens := fun t => AlgebraicGeometry.Proj.basicOpen 𝒜 (C.new t)

include h in
theorem affine : Affine (charts (𝒜 := 𝒜) C) := by
  intro t
  have e := C.intersections 𝒜 h (basic t)
  have hz : (C.spec 𝒜 h (basic t)).opensRange = charts C t := by
    rw [e]
    exact Finset.inf_singleton
  rw [← hz]
  exact isAffineOpen_opensRange _

theorem covers (u : ∀ i, p i ∈ 𝒜 1) (g : Function.Surjective (aeval p : MvPolynomial ι K →ₐ[K] R)) :
    Covers V (charts C) := fun x => TopologicalSpace.Opens.mem_iSup.mp
      ((C.covers_proj 𝒜 u g).ge (Set.mem_univ (V.f 0 x)))

def projective : Realizes (structureMap 𝒜) V (charts C) (V.diagram (Closed.atlas h C)) where
  chart i := {
    inc := V.into (Closed.atlas h C) i
    openImmersion := inferInstance
    support := by
      have e := V.opens (Closed.atlas h C) i
      change _ = _ ⁻¹ᵁ (C.spec 𝒜 h _).opensRange at e
      rw [C.intersections] at e
      exact congrArg (fun S : (V.Y (role i)).Opens => (S : Set (V.Y (role i)))) e
    overBase := ((Closed.atlas h C).cut _ _).base _ (C.spec_base 𝒜 h _) }
  zero _ := rfl
  maps {i j} e := by
    obtain ⟨b,hb⟩ := V.arrows (above e).1
    let D := Closed.atlas h C
    change spec ((V.diagram D).restrict _ _ e) ≫ V.into D i ≫ V.f (role i) = V.into D j ≫ V.f (role j)
    rw [← Category.assoc,show spec _ ≫ _ = _ from V.scheme_map D e b hb,Category.assoc,hb]

end SharpPeriods.GenericCover
