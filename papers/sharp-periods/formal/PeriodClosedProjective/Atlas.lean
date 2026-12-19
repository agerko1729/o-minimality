module

public import PeriodClosedProjective.Pullback
public import PeriodSmoothProjective.Intersections

@[expose] public section

/-!
# Localization and normalized homogeneous coordinates on closed subschemes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj.Closed

open scoped BigOperators

open MvPolynomial Koszul AlgebraicGeometry CategoryTheory

variable {K ι : Type} [Field K] [LinearOrder ι] {R : Face ι → Type}
  [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)] {X Y Z : Scheme}

/-- Compatible maps from the spectra of normalized coordinate rings. -/
structure Atlas (T : Sheaves.Space K R) (X : Scheme) where
  inc : ∀ i, Spec (.of (R i)) ⟶ X
  immersion : ∀ i, IsOpenImmersion (inc i)
  natural : ∀ {i j} (g : i ≤ j), Spec.map (CommRingCat.ofHom (T.res g).toRingHom) ≫ inc i = inc j

attribute [instance] Atlas.immersion

namespace Atlas

variable {T : Sheaves.Space K R} (D : Atlas T X) (f : Y ⟶ X) [IsClosedImmersion f]

def cut (i : Face ι) := chart f (D.inc i)
abbrev Rings (i : Face ι) := (D.cut f i).ring

def proj (i : Face ι) : R i →ₐ[K] D.Rings f i := (D.cut f i).proj

theorem onto (i : Face ι) : Function.Surjective (D.proj f i) := Ideal.Quotient.mk_surjective

def res {i j : Face ι} (g : i ≤ j) : D.Rings f i →ₐ[K] D.Rings f j :=
  (D.cut f i).res (D.cut f j) (T.res g) (D.natural g)

theorem res_proj {i j : Face ι} (g : i ≤ j) (x : R i) :
    D.res f g (D.proj f i x) = D.proj f j (T.res g x) :=
  (D.cut f i).res_proj (D.cut f j) (T.res g) (D.natural g) x

def space : Sheaves.Space K (D.Rings f) where
  x i a := D.proj f i (T.x i a)
  res := D.res f
  id i y := by
    obtain ⟨x,rfl⟩ := D.onto f i y
    rw [D.res_proj,T.id]
  comp h g y := by
    obtain ⟨x,rfl⟩ := D.onto f _ y
    rw [D.res_proj,D.res_proj,D.res_proj,T.comp]
  ratio h b := by rw [D.res_proj,← map_mul,← T.ratio]
  anchor i := by rw [T.anchor,map_one]
  invert i a h := (T.invert i a h).map (D.proj f i)

def pullback : Atlas (D.space f) Y where
  inc i := (D.cut f i).inc
  immersion _ := inferInstance
  natural g := (D.cut f _).res_inc (D.cut f _) (T.res g) (D.natural g)

theorem opens (i : Face ι) : ((D.pullback f).inc i).opensRange = f ⁻¹ᵁ (D.inc i).opensRange :=
  (D.cut f i).opens

theorem factor (i j : Face ι) : D.proj f i (T.factor i j) = (D.space f).factor i j := map_prod _ _ _

theorem eval (i : Face ι) (w : MvPolynomial ι K) :
    D.proj f i (T.eval i w) = (D.space f).eval i w := by
  have h : (D.proj f i).comp (T.eval i) = (D.space f).eval i := by
    ext a : 1
    rw [AlgHom.comp_apply,T.eval_X,(D.space f).eval_X]
    rfl
  exact AlgHom.congr_fun h w

theorem quotient (h : T.Quotient) : (D.space f).Quotient := by
  intro i x
  obtain ⟨y,rfl⟩ := D.onto f i x
  obtain ⟨k,w,he⟩ := h i y
  exact ⟨k,w,by rw [← D.factor,← D.eval,← map_pow,← map_mul,he]⟩

theorem localized (h : T.Localized) : (D.space f).Localized := by
  intro i j
  let g := Sheaves.left i j
  have H : Proper.Localized (D.res f g).toRingHom (D.proj f i (T.factor i j)) :=
    (D.cut f i).localizes (D.cut f _) (T.res g) (D.natural g) (Proper.localizes_join h i j _ rfl g)
  rw [factor] at H
  exact ⟨H.lift,H.kill⟩

variable (g : Z ⟶ X) [IsClosedImmersion g] (u : Z ⟶ Y) (hu : u ≫ f = g) (i : Face ι)

def map : D.Rings f i →ₐ[K] D.Rings g i :=
  (D.cut f i).lift (D.cut g i) (AlgHom.id _ _) (by
    change Spec.map (𝟙 (CommRingCat.of (R i))) ≫ D.inc i = D.inc i
    rw [Spec.map_id,Category.id_comp]) u hu

theorem coordinates (a : ι) : D.map f g u hu i ((D.space f).x i a) = (D.space g).x i a :=
  (D.cut f i).lift_proj (D.cut g i) (AlgHom.id _ _) _ u hu (T.x i a)

theorem natural_map :
    Spec.map (CommRingCat.ofHom (D.map f g u hu i).toRingHom) ≫ (D.pullback f).inc i = (D.pullback g).inc i ≫ u :=
  (D.cut f i).lift_inc (D.cut g i) (AlgHom.id _ _) _ u hu

end Atlas

end SharpPeriods.SmoothProj.Closed
