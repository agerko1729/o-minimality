module

public import PeriodRelativeBettiMonodromy.Endpoint

@[expose] public section

/-!
# Integral singular homology transport before removing torsion
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Monodromy

open scoped BigOperators

open CategoryTheory Function Module Cycles.Transport Variation.Paths unitInterval
open scoped Topology
variable (k : ℕ)

private theorem preserves (X : TopCat.{0}) : Descent.Preserves (forgetTime X).hom :=
  Descent.homotopy ⟨(forgetTime X).hom,(firstEnd X 0).hom,⟨contractTime X⟩,⟨.refl _⟩⟩

theorem endpoints (P : TopPair.{0}) (i j : I) :
    (integral k).map (Cycles.Transport.endpoint P i) = (integral k).map (Cycles.Transport.endpoint P j) := by
  let _ := Descent.pair (proj P) (preserves _) (preserves _) k
  exact (cancel_mono ((integral k).map (proj P))).mp (by simp only [← Functor.map_comp,endpoint_proj])

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X)
  (h : Local.Stable F) {s t : S} (γ : Path s t) (i : I) {x : S} (hx : γ i = x)

abbrev into := ((integral k).map (entry F γ i hx)).hom

include h in
theorem faithful : Injective (into k F γ i hx) := by
  subst x
  rcases h with h|h
  · obtain ⟨_,hF⟩ := Retraction.trivial _ _ (F.localProducts γ h)
    obtain ⟨e,he⟩ := Retraction.projection_comp _ _ hF i
    have hi : IsIso ((integral k).map (entry F γ i rfl ≫ Retraction.projection _ _ hF)) := by
      rw [entry,Category.assoc,he]
      infer_instance
    rw [Functor.map_comp] at hi
    exact fun a b hab => ((ConcreteCategory.isIso_iff_bijective _).mp hi).1
      (congrArg ((integral k).map (Retraction.projection _ _ hF)).hom hab)
  have _ := h.paths γ i k
  have hi : IsIso ((integral k).map (entry F γ i rfl)) := by
    rw [entry,Functor.map_comp]
    infer_instance
  exact ((ConcreteCategory.isIso_iff_bijective _).mp hi).1

private theorem range_comp {A B C : TopPair.{0}} (e : A ≅ B) (f : B ⟶ C) :
    ((integral k).map (e.hom ≫ f)).hom.range = ((integral k).map f).hom.range := by
  rw [Functor.map_comp]
  apply LinearMap.range_comp_of_range_eq_top
  exact LinearMap.range_eq_top.mpr ((integral k).mapIso e).toLinearEquiv.surjective

include h in
theorem same_range : (into k F γ 0 γ.source).range = (into k F γ 1 γ.target).range := by
  let L (u : I) := ((integral k).map (F.bundle.includeAt γ u rfl)).hom.range
  have he (u : I) (x : S) (hx : γ u = x) : (into k F γ u hx).range = L u := by
    subst x
    exact range_comp k (F.iso _) _
  rw [he,he]
  rcases h with h|h
  · apply propagate (fun i => L 0 = L i) _ rfl
    intro i
    obtain ⟨U,P,hP,hU⟩ := F.localProducts γ h i
    refine ⟨γ ⁻¹' U,hU,fun u v ⟨δ,hδ⟩ hu => hu.trans ?_⟩
    have h₀ : γ u ∈ U := by simpa using hδ 0
    have h₁ : γ v ∈ U := by simpa using hδ 1
    have hw (j : I) {y : I} (hy : δ j = y) (ht : γ y ∈ U) :
        L y = ((integral k).map (Cycles.Transport.endpoint P.model j) ≫
          (integral k).map (P.cylinderLift (δ.map γ.continuous) hδ hP ≫ reparam F.bundle γ δ)).hom.range := by
      rw [← Functor.map_comp,← Category.assoc,P.lift_endpoint (δ.map γ.continuous) hδ hP j (congrArg γ hy) ht,
        Category.assoc,Variation.Paths.endpoint F.bundle γ δ j hy,range_comp]
    rw [hw 0 δ.source h₀,hw 1 δ.target h₁,endpoints k _ 0 1]
  have hh (j : I) : L j = ⊤ := LinearMap.range_eq_top.mpr
    ((ConcreteCategory.isIso_iff_bijective _).mp (h.paths γ j k)).2
  rw [hh,hh]

def moveZ : HZ (F.pair s) k ≃ₗ[ℤ] HZ (F.pair t) k :=
  ((LinearEquiv.ofInjective _ (faithful k F h γ 0 γ.source)).trans
    (LinearEquiv.ofEq _ _ (same_range k F h γ))).trans
      (LinearEquiv.ofInjective _ (faithful k F h γ 1 γ.target)).symm

theorem entered (a : HZ (F.pair s) k) :
    into k F γ 1 γ.target (moveZ k F h γ a) = into k F γ 0 γ.source a :=
  congrArg Subtype.val ((LinearEquiv.ofInjective _ (faithful k F h γ 1 γ.target)).apply_symm_apply _)

theorem integer_iff (a : HZ (F.pair s) k) (b : HZ (F.pair t) k) :
    moveZ k F h γ a = b ↔ into k F γ 0 γ.source a = into k F γ 1 γ.target b := by
  rw [← entered k F h γ a,(faithful k F h γ 1 γ.target).eq_iff]

theorem integer_value (a : HZ (F.pair s) k) :
    inc _ k (moveZ k F h γ a) = RationalHodge.chain F k h γ 1 γ.target (inc _ k a) := by
  apply Local.faithful F k γ h 1 γ.target
  change _ = F.enter k γ 1 γ.target (RationalHodge.lift F k h γ 1 γ.target (inc _ k a))
  rw [RationalHodge.enters,entering,entering,← inc_natural,← inc_natural]
  exact congrArg (inc (F.bundle.pull γ) k) (entered k F h γ a)

end SharpPeriods.RelativeBetti.Monodromy
