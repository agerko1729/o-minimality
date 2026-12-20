module

public import PeriodRelativeBettiMonodromy.Bound
public import PeriodRelativeBettiCoefficients.Fiber

@[expose] public section

/-!
# Rational transport by restriction of singular cohomology along the actual path
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Monodromy

open scoped BigOperators

open CategoryTheory HomologicalComplex Function Module Cycles.Transport unitInterval

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X)
  (k : ℕ) (h : Local.Stable F) {s t : S} (γ : Path s t) (i : I) {x : S} (hx : γ i = x)

def entry : F.pair x ⟶ F.bundle.pull γ := (F.iso x).hom ≫ F.bundle.includeAt γ i hx

theorem entering : F.enter k γ i hx = ((singular k).map (entry F γ i hx)).hom := by
  unfold entry
  rw [Functor.map_comp]
  rfl

theorem pathwise (a : Cohomology (F.bundle.pull γ) k) :
    RationalHodge.along F k h γ i hx (pull k (entry F γ 0 γ.source) a) =
      pull k (entry F γ i hx) a := by
  apply LinearMap.ext
  intro b
  obtain ⟨v,rfl⟩ := (RationalHodge.chain F k h γ i hx).surjective b
  rw [RationalHodge.evaluate]
  have e := RationalHodge.enters F k h γ i hx v
  rw [entering,entering] at e
  exact congrArg a e.symm

abbrev restrictQ := homologyMap ((cochainFunctor ℚ).map (entry F γ i hx).op) k

include h in
theorem extendsQ : Surjective (restrictQ F k γ i hx) := by
  intro u
  let f := entry F γ i hx
  let T := F.bundle.pull γ
  let B := F.pair x
  have he : Injective ((singular k).map f).hom := by
    rw [← entering]
    exact Local.faithful F k γ h i hx
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr he)
  let a : Cohomology T k := (Scalar.includeQ B k u).comp g
  have ha : pull k f a = Scalar.includeQ B k u :=
    LinearMap.ext fun v => congrArg (Scalar.includeQ B k u) (LinearMap.congr_fun hg v)
  refine ⟨(Scalar.identify ℚ T k).symm (Scalar.retraction T k a),?_⟩
  apply (Scalar.identify ℚ B k).injective
  have hp : Scalar.retraction B k (pull k f a) = Scalar.pull ℚ k f (Scalar.retraction T k a) :=
    Scalar.post_natural B k Scalar.projectQ.toAddMonoidHom f a
  rw [Scalar.identify_natural,LinearEquiv.apply_symm_apply,← hp,ha]
  exact Scalar.left B k _

theorem travelsQ (u : cohom ℚ (F.pair s) k) (v : cohom ℚ (F.pair x) k) :
    RationalHodge.along F k h γ i hx (Scalar.includeQ _ k u) = Scalar.includeQ _ k v ↔
      ∃ a : cohom ℚ (F.bundle.pull γ) k, restrictQ F k γ 0 γ.source a = u ∧ restrictQ F k γ i hx a = v := by
  have he (a : cohom ℚ (F.bundle.pull γ) k) :
      RationalHodge.along F k h γ i hx (Scalar.includeQ _ k (restrictQ F k γ 0 γ.source a)) =
        Scalar.includeQ _ k (restrictQ F k γ i hx a) := by
    rw [Scalar.include_natural,Scalar.include_natural,pathwise]
  constructor
  · intro ht
    obtain ⟨a,rfl⟩ := extendsQ F k h γ 0 γ.source u
    refine ⟨a,rfl,?_⟩
    exact (Scalar.identify ℚ _ _).injective (Scalar.injective _ _ ((he a).symm.trans ht))
  rintro ⟨a,rfl,rfl⟩
  exact he a

end SharpPeriods.RelativeBetti.Monodromy
