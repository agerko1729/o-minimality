module

public import PeriodDeligneRational.Augment
public import PeriodRelativeBetti.Finite

@[expose] public section

/-! # Rationality and conjugation on the Betti cohomology of the original pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRational
open Deligne DeligneComplex DeligneDiagram DeligneColumns AlgebraicBundleDiagram
open RelativeBetti RationalHodge Module
open CategoryTheory Kronecker
open Cycles.Chains Cycles.Transport
variable {G : Diagram.Shape} {D : Diagram.System G} (h : D.Cancel) {X : TopCat.{0}}
  (A : Set X) (q : ∀i,C(D.X i,X)) (k : ℕ)

variable {A q k} (u : Hyperdescent.Pair.Resolves D A q k) (P : Defined G)
abbrev Realization := (AlgebraicBundleDiagram.full D).split h
abbrev operator := (starRingEnd ℂ).toAddMonoidHom

theorem real_on (v : (Evaluation.P D h).H k) :
    comparison h u ((starSite (AlgebraicBundleDiagram.full D) h P.real k).bar v) =
    Scalar.post (pair A) k operator (comparison h u v) := by
  have ec := (Evaluation.P D h).fixes k v
  obtain ⟨x,ex⟩ := (Evaluation.complex D h).onto v.val
  rw [← ex] at ec
  rw [← ec]
  let J := DeligneDiagram.conjugation (coefficients (AlgebraicBundleDiagram.full D) h)
  let a := (conjugates (AlgebraicBundleDiagram.full D) h P.real).total
  have hc := real_cycle J a (exhaustive (Realization h)) k x
  exact (congrArg (comparison h u) hc).trans (transformed h u P operator x)

def Stable (M : Submodule ℂ (Evaluation.complex D h).E) := ∀ r : Op,MapsTo (post h r) M M
def classes (T : Face (Evaluation.P D h)) := (T.on k).map (comparison h u).toLinearMap

include P in
theorem closed (T : Face (Evaluation.P D h)) (ht : Stable h T.v) (r : Op) :
    ∀ ⦃x : dual A k⦄, x∈classes h u T → (show dual A k from Scalar.post (pair A) k r x)∈classes h u T := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,hp,hz,he⟩ := (T.member k x).mp hx
  let w := transform h r P z
  let y := (Evaluation.P D h).at' k ((Evaluation.complex D h).cls w)
  have hg : (Evaluation.P D h).part k w.val=w.val := by
    change (Evaluation.P D h).part k (post h r z.val)=post h r z.val
    rw [post_degree,hp]
  refine ⟨y,(T.member k y).mpr ⟨w,hg,ht r hz,?_⟩,?_⟩
  · exact congrArg (Evaluation.complex D h).cls (Subtype.ext hg.symm)
  change representing h u w=_
  rw [transformed,representing,he,Grade.fixes];rfl

theorem supports (j : ℕ) : Stable h ((columns (Realization h)).total.W j).v := by
  intro r x hx
  apply (support _ _ _).mpr
  intro i hi
  have hz := (support _ _ _).mp hx i hi
  funext n a
  change r (x i n a)=0
  rw [hz];exact map_zero r

variable [Module.Finite ℤ (HZ (pair A) k)]
abbrev lattice := Conjugation.lattice (RelativeBetti.full (pair A) k)

theorem real : (starSite (AlgebraicBundleDiagram.full D) h P.real k).Real
    (lattice (A:=A) (k:=k)) (comparison h u).toLinearMap := by
  let J := starSite (AlgebraicBundleDiagram.full D) h P.real k
  let K := J.transfer (comparison h u)
  have e : K.bar=RationalHodge.conjugate (RelativeBetti.full (pair A) k) := by
    apply (real_structure (RelativeBetti.full (pair A) k)).choose_spec.2
    intro x hx
    obtain ⟨v,rfl⟩ := (comparison h u).surjective x
    have he := J.real_transfer (comparison h u) v
    change comparison h u (J.bar v) = K.bar (comparison h u v) at he
    rw [← he,real_on h u P v]
    apply RelativeBetti.ext (pair A) k RelativeBetti.C
    intro z
    obtain ⟨m,hm⟩ := hx z
    change _ = (comparison h u v) (RelativeBetti.inc _ _ z) at hm
    change (Scalar.post _ _ operator _ ) (Scalar.inc ℂ _ _ z)=_
    refine (Scalar.post_apply _ _ operator _ z).trans ?_
    change star ((comparison h u v) (RelativeBetti.inc _ _ z)) = _
    rw [← hm,star_intCast]
  intro x
  exact (J.real_transfer (comparison h u) x).trans (DFunLike.congr_fun e (comparison h u x))

include P in
theorem defined (T : Face (Evaluation.P D h)) (ht : Stable h T.v) :
    Rational (RelativeBetti.lattice (pair A) k) (classes h u T) := by
  apply rational (universal (pair A) k)
  intro x hx g
  let r := (Rat.castHom ℂ).toAddMonoidHom.comp g.toAddMonoidHom
  exact ⟨_,closed h u P T ht r hx,fun z => Scalar.post_apply (pair A) k r x z⟩

include P in
theorem columns_rational (j : ℕ) :
    Rational (RelativeBetti.lattice (pair A) k)
      (classes h u ((columns (Realization h)).total.W j)) :=
  defined h u P _ (supports h j)

end SharpPeriods.DeligneRational


end

/-! ## Changing the presentation of a topological pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRational
open Deligne DeligneComplex DeligneDiagram DeligneColumns AlgebraicBundleDiagram
open RelativeBetti RationalHodge Module

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {L : Set V} {M : Set W} {f : V →ₗ[ℂ] W}

theorem rational_map {T : Submodule ℂ V} (h : Rational L T) (u : MapsTo f L M) :
    Rational M (T.map f) := by
  let g : T →ₗ[ℂ] T.map f := f.restrict (fun _ hx => ⟨_,hx,rfl⟩)
  have e : Surjective g := by rintro ⟨x,y,hy,rfl⟩; exact ⟨⟨y,hy⟩,rfl⟩
  apply top_unique
  rw [← LinearMap.range_eq_top.mpr e,← Submodule.map_top,← show Submodule.span ℂ (within L T)=⊤ from h,
    Submodule.map_span]
  exact Submodule.span_mono (image_subset_iff.mpr (fun _ hx => u hx))

open CategoryTheory
variable {P Q : TopPair.{0}} (k : ℕ) (e : P ≅ Q)

theorem backwards : MapsTo (backward k e) (RelativeBetti.lattice Q k) (RelativeBetti.lattice P k) :=
  fun _ hx => (lattice_iff k e _).mpr hx

include e in
theorem finite_iso [Module.Finite ℤ (HZ P k)] : Module.Finite ℤ (HZ Q k) :=
  Module.Finite.equiv (((RelativeBetti.integral k).mapIso e).toLinearEquiv)

theorem real_back [Module.Finite ℤ (HZ P k)] [Module.Finite ℤ (HZ Q k)] :
    (Conjugation.lattice (RelativeBetti.full Q k)).Real
      (Conjugation.lattice (RelativeBetti.full P k)) (backward k e).toLinearMap :=
  fun v => (RationalHodge.natural (RelativeBetti.full Q k) (RelativeBetti.full P k) _
    (fun _ hx => RationalHodge.integral _ (backwards k e hx)) v).symm

end SharpPeriods.DeligneRational


end

/-! ## The canonical real structure and rational subspaces on actual scheme fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRational
open Deligne DeligneComplex DeligneDiagram DeligneColumns AlgebraicBundleDiagram
open RelativeBetti RationalHodge Module CategoryTheory AlgebraicGeometry
open scoped Schemes

theorem shape (N : ℕ) : Defined (Hyperdescent.Pair.shape N) := by
  have e (i j : Hyperdescent.Pair.Column) (e : i.Edge j) : ∃ a:ℚ,(a:ℂ)=i.weight j e := by
    cases i <;> cases j
    · exact ⟨(-1)^e.val,by simp [Hyperdescent.Pair.Column.weight,Hyperdescent.sign]⟩
    · exact ⟨1,by simp [Hyperdescent.Pair.Column.weight]⟩
    · exact e.elim0
    exact ⟨-(-1)^e.val,by simp [Hyperdescent.Pair.Column.weight,Hyperdescent.sign]⟩
  exact fun i j f => e _ _ f

variable {N : ℕ} {X Y U : Schemes.Space} {i : Y ⟶ X} {C : Hypercover.Pair i N N}
    {p : X ⟶ U} {W : Type} {a : W → Schemes.Point U}
    {L : Diagram.Bundle (Hyperdescent.Pair.shape N) W}
    (F : Hyperdescent.Pair.Frame C p a L) (t : W) {k : ℕ}
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]
    [LocallyOfFiniteType U.hom] [CompactSpace U.left]
    [IsClosedImmersion (a t).left] (hk : k+2 ≤ N) (c : (L.fiber t).Cancel)

def fiber := (Evaluation.perfect c k).trans (F.linear t hk).symm.dualMap
def fiberWeight (j : ℕ) := (((columns (Realization c)).total.W j).on k).map (fiber F t hk c).toLinearMap

theorem eqn : fiber F t hk c =
    (comparison c (F.resolves t hk)).trans (backward k (Schemes.pointIso p i (a t))) := by
  apply LinearEquiv.ext;intro x
  apply LinearMap.ext;intro y
  rfl

local instance fiberFinite : Module.Finite ℤ (HZ (Schemes.actual p i (a t)) k) := by
  let _ := IntegralChains.of_closed (Schemes.inclusion p (a t))
  let _ := IntegralChains.compact (Schemes.inclusion p (a t))
  exact IntegralChains.finite_closed (Schemes.fiberMap p (a t) i) k

local instance pointsFinite : Module.Finite ℤ (HZ ((Schemes.points p i).fiber (a t)) k) :=
  finite_iso k (Schemes.pointIso p i (a t))

abbrev actual := Conjugation.lattice (RelativeBetti.full (Schemes.actual p i (a t)) k)

theorem fiber_real : (starSite (AlgebraicBundleDiagram.full (L.fiber t)) c (shape N).real k).Real
    (actual (p:=p) (i:=i) (a:=a) t (k:=k)) (fiber F t hk c).toLinearMap := by
  have : Module.Finite ℤ (HZ (Cycles.Transport.pair (Hyperdescent.Pair.Base.part (i:=i) p (a t))) k) :=
    pointsFinite (i:=i) (p:=p) (a:=a) t (k:=k)
  rw [eqn]
  exact fun x => (congrArg (backward k (Schemes.pointIso p i (a t)))
    (real c (F.resolves t hk) (shape N) x)).trans (real_back k _ _)

theorem fiber_rational (T : Face (Evaluation.P (L.fiber t) c)) (h : Stable c T.v) :
    Rational (RelativeBetti.lattice (Schemes.actual p i (a t)) k)
      ((T.on k).map (fiber F t hk c).toLinearMap) := by
  have : Module.Finite ℤ (HZ (Cycles.Transport.pair (Hyperdescent.Pair.Base.part (i:=i) p (a t))) k) :=
    pointsFinite (i:=i) (p:=p) (a:=a) t (k:=k)
  rw [eqn]
  change Rational _ ((T.on k).map ((backward k (Schemes.pointIso p i (a t))).toLinearMap.comp
    (comparison c (F.resolves t hk)).toLinearMap))
  erw [Submodule.map_comp]
  exact rational_map (defined c (F.resolves t hk) (shape N) T h) (backwards k (Schemes.pointIso p i (a t)))

theorem fiber_columns (j : ℕ) :
    Rational (RelativeBetti.lattice (Schemes.actual p i (a t)) k) (fiberWeight F t hk c j) :=
  fiber_rational F t hk c _ (supports c j)

end SharpPeriods.DeligneRational


end

/-! ## Rationality of the weight filtration and comparison of conjugations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRational
open Deligne DeligneComplex DeligneDiagram DeligneColumns AlgebraicBundleDiagram
open RelativeBetti RationalHodge Module CategoryTheory AlgebraicGeometry
open scoped Schemes

structure Claims : Prop where
  post : ∀ {G : Diagram.Shape} {D : Diagram.System G} (h : D.Cancel) {X : TopCat.{0}}
    {A : Set X} {q : ∀i,C(D.X i,X)} {k : ℕ} (u : Hyperdescent.Pair.Resolves D A q k)
    (P : Defined G) (r : Op) (x : (Evaluation.complex D h).Z),
    representing h u (transform h r P x) = Scalar.post (Cycles.Transport.pair A) k r (representing h u x)
  rational : ∀ {G : Diagram.Shape} {D : Diagram.System G} (h : D.Cancel) {X : TopCat.{0}}
    {A : Set X} {q : ∀i,C(D.X i,X)} {k : ℕ} (u : Hyperdescent.Pair.Resolves D A q k)
    (_P : Defined G) [Module.Finite ℤ (HZ (Cycles.Transport.pair A) k)] (T : Face (Evaluation.P D h)),
    Stable h T.v → Rational (RelativeBetti.lattice (Cycles.Transport.pair A) k) (classes h u T)
  actual : ∀ {N : ℕ} {X Y U : Schemes.Space} {i : Y ⟶ X} {C : Hypercover.Pair i N N}
    {p : X ⟶ U} {W : Type} {a : W → Schemes.Point U} {L : Diagram.Bundle (Hyperdescent.Pair.shape N) W}
    (F : Hyperdescent.Pair.Frame C p a L) (t : W) {k : ℕ}
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]
    [LocallyOfFiniteType U.hom] [CompactSpace U.left]
    [IsClosedImmersion (a t).left] (hk : k+2 ≤ N) (c : (L.fiber t).Cancel),
    (starSite (AlgebraicBundleDiagram.full (L.fiber t)) c (shape N).real k).Real
      (DeligneRational.actual (p:=p) (i:=i) (a:=a) t (k:=k)) (fiber F t hk c).toLinearMap ∧
    ∀j,Rational (RelativeBetti.lattice (Schemes.actual p i (a t)) k) (fiberWeight F t hk c j)

theorem verified : Claims where
  post := transformed
  rational := defined
  actual := by
    intro _ _ _ _ _ _ _ _ _ _ F t _ _ _ _ _ _ _ hk c
    exact ⟨fiber_real F t hk c,fiber_columns F t hk c⟩

end SharpPeriods.DeligneRational
