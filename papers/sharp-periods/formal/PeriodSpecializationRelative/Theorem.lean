module

public import PeriodSpecializationRelative.Flags

@[expose] public section

/-!
# An intrinsic graph filtration for coherent connections
-/

namespace SharpPeriods.SpecializationRelative

open Set Function AlgebraicBundleGrowth

set_option autoImplicit false

noncomputable section

structure Claims : Prop where
  graph : SpecializationLaurent.Claims
  exists_unique : ∀ {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
    [Algebra.Smooth ℂ R] [Module.Finite R M] {n : ℕ} (D : Coframe.Coordinates ℂ R (Fin n))
    (F : FormalConnection.Flat R M) (g : R), Uniform (canonical F D g) ∧
      ∀ A : KM F g, A.V = tensor M (structureSheaf D g)
  natural : ∀ {R M N : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Finite R N] {g : R}
    (U : KM (scalar R) g), Uniform U →
    ∀ {F : FormalConnection.Flat R M} {G : FormalConnection.Flat R N} (A : KM F g) (B : KM G g)
      (f : M →ₗ[R] N) (a : ℚ), (A.V a).map (jet f) ≤ B.V a ∧
      (Surjective f → (A.V a).map (jet f) = B.V a ∧ (above A a).map (jet f) = above B a)
  filtered : ∀ {R M : Type} [CommRing R] [Algebra ℂ R] [IsReduced R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] {g : R} (U : KM (scalar R) g), Uniform U →
    ∀ {F : FormalConnection.Flat R M} (A : KM F g), Saturated g (⊥ : Submodule R M) →
    ∀ L : ℕ → Submodule R M, Antitone L → (∀ j,Saturated g (L j)) →
      ∀ a : ℚ, 0 < a → BijOn (target M g) (↑(A.V a ⊓ flag L)) (↑(A.V (a+1) ⊓ flag L))

theorem verified : Claims where
  graph := SpecializationLaurent.verified
  exists_unique D F g := ⟨canonical_uniform F D g,fun A => formula A D⟩
  natural U h _ _ A B f a := by
    simp only [above,Submodule.map_iSup,from_scalar A U h,from_scalar B U h]
    exact ⟨map_tensor U f a,fun hf => ⟨onto_tensor U f hf a,iSup_congr fun _ => onto_tensor U f hf _⟩⟩
  filtered U h _ A hb L hl hs _ ha := division A U h hb L hl hs ha

end
end SharpPeriods.SpecializationRelative
