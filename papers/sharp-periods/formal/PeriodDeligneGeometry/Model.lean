module

public import PeriodDeligneGeometry.Mixed

@[expose] public section

/-! # A weighted complex computing the cohomology of a rational lattice -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGeometry
open Deligne DeligneComplex DeligneDiagram AlgebraicBundleDiagram
open Hodge RationalHodge
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {L : Set V} {K : Set U}

open AlgebraicBundleLine AlgebraicBundleGM

/-- Data for computing the filtrations on a geometric cohomology group.
The comparison is unfiltered. The conditions concern the weight layers and rationality. -/
structure Model (L : Set V) (k : ℕ) where
  full : Full L
  C : System
  P : Grade C
  W : Levels P
  F : Filtration P
  R : W.Reality
  b : ℤ
  l : ℕ
  end' : (W.W l).v=⊤
  condition : Levels.Hypotheses R F b l
  compare : P.H k ≃ₗ[ℂ] V
  real : (Levels.conjugation R end' k).Real (Conjugation.lattice full) compare.toLinearMap
  rational : ∀j≤l,Rational L ((W.onWeight k j).map compare.toLinearMap)

namespace Model
variable {k : ℕ} (A : Model L k) (B : Model K k)
abbrev weight (i : ℕ) := (A.W.onWeight k i).map A.compare.toLinearMap
abbrev hodge (p : ℤ) := (A.F.on k p).map A.compare.toLinearMap
theorem down : Antitone A.hodge := fun _ _ e => Submodule.map_mono (A.F.mono k e)
theorem mixed : ((Conjugation.lattice A.full).flags A.hodge A.down).Mixed A.weight (k+A.b) A.l :=
  (A.condition.mixed A.end' k).move (identifies A.real (fun _ => rfl)) (fun _ _ => rfl)
def structure' : Mixed L := fromSteps A.full A.mixed A.rational

abbrev filtration (n : ℤ) := A.W.W (cut (k+A.b) A.l n)
theorem weight_eqn (n : ℤ) :
    A.structure'.W n=((A.filtration n).on k).map A.compare.toLinearMap := rfl
theorem hodge_eqn (p : ℤ) : A.structure'.F p=(A.F.on k p).map A.compare.toLinearMap := rfl

/-- A morphism between models in the same cohomological degree.
The finite index ranges of the two models may be different. -/
structure Morphism (f : V →ₗ[ℂ] U) where
  map : Map A.C B.C
  grade : A.P.Preserves B.P map
  hodge : A.F.Respects B.F map
  weight : ∀n,(A.filtration n).v ≤ (B.filtration n).v.comap map.f
  rational : MapsTo f L (fractions K)
  comm : ∀v, B.compare (grade.map k v) = f (A.compare v)

variable {A B} {f : V →ₗ[ℂ] U}

theorem Morphism.maps (h : A.Morphism B f) : A.structure'.Maps B.structure' f where
  rational := h.rational
  hodge p := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,A.F.respects h.grade h.hodge k p hv,h.comm v⟩
  weight n := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨z,he,hz,hv'⟩ := ((A.filtration n).member k v).mp hv
    exact ⟨_,((B.filtration n).member k _).mpr ⟨h.map.z z,(h.grade k _).trans (congrArg h.map.f he),
      h.weight n hz,(h.map.cls z).symm.trans (congrArg h.map.h hv')⟩,h.comm v⟩

theorem independent {B : Model L k} (p : A.Morphism B LinearMap.id) :
    A.structure'=B.structure' := Mixed.independent p.maps.weight p.maps.hodge

def Connected (A B : Model L k) :=
  Relation.EqvGen (fun C D : Model L k => Nonempty (C.Morphism D LinearMap.id)) A B

theorem Connected.agree {B : Model L k} (p : A.Connected B) : A.structure'=B.structure' := by
  induction p with
  | rel _ _ h => exact independent h.some
  | refl _ => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h t => exact h.trans t

end Model

end SharpPeriods.DeligneGeometry


end

/-! ## A criterion on the diagram resolving a relative Betti group -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGeometry
open Deligne DeligneComplex DeligneDiagram AlgebraicBundleDiagram
open Hodge RationalHodge
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {L : Set V} {K : Set U}

open AlgebraicBundleLine AlgebraicBundleGM DeligneColumns
variable {G : Diagram.Shape} (D : Diagram.System G) (h : D.Cancel) (q : DeligneRational.Defined G)
abbrev J := DeligneDiagram.conjugation (coefficients (AlgebraicBundleDiagram.full D) h)

def Stable (W : Levels (Evaluation.P D h)) := ∀i,DeligneRational.Stable h (W.W i).v

variable {D h} {W : Levels (Evaluation.P D h)}
include q in
theorem Stable.conjugates (v : Stable D h W) : Levels.Filtered W W (J D h).bar where
  weight i := fun _ hx => v i DeligneRational.operator hx
  degree := (DeligneColumns.conjugates (AlgebraicBundleDiagram.full D) h q.real).total.degree
  diff := (DeligneColumns.conjugates (AlgebraicBundleDiagram.full D) h q.real).total.diff

def Stable.reality (v : Stable D h W) := Levels.induced _ (v.conjugates q)

theorem Stable.site (v : Stable D h W) {l : ℕ} (g : (W.W l).v=⊤) (k : ℕ) :
    (Levels.conjugation (v.reality q) g k).bar =
      (starSite (AlgebraicBundleDiagram.full D) h q.real k).bar := by
  apply LinearMap.ext
  intro x
  have ec := (Evaluation.P D h).fixes k x
  obtain ⟨t,ht⟩ := (Evaluation.complex D h).onto x.val
  rw [← ht] at ec
  rw [← ec]
  exact (real_cycle _ (v.conjugates q) g k t).trans
    (real_cycle _ (DeligneColumns.conjugates _ h q.real).total (exhaustive _) k t).symm

variable (D h)
/-- Data on a resolving diagram. In the logarithmic case C can be a
complex of forms on a compactification. -/
structure Resolution (D : Diagram.System G) (h : D.Cancel) (q : DeligneRational.Defined G) where
  C : System
  grade : Grade C
  W : Levels grade
  B : Levels (Evaluation.P D h)
  F : Filtration grade
  b : ℤ
  l : ℕ
  complete : (W.W l).v=⊤
  exhaustive : (B.W l).v=⊤
  stable : Stable D h B
  comparison : Levels.Passage W B
  pure : Levels.Hypotheses (comparison.pull (stable.reality q)) F b l

variable {D h q} (T : Resolution D h q)
abbrev Resolution.total (k) := T.comparison.total T.complete T.exhaustive k

variable (k : ℕ) (u : Full L) (e : (Evaluation.P D h).H k ≃ₗ[ℂ] V)
  (s : (starSite (AlgebraicBundleDiagram.full D) h q.real k).Real (Conjugation.lattice u) e.toLinearMap)
  (r : ∀A:Face (Evaluation.P D h),DeligneRational.Stable h A.v →
    Rational L ((A.on k).map e.toLinearMap))

theorem Resolution.weight_eqn (j : ℕ) (hj : j≤T.l) :
    (T.W.onWeight k j).map ((T.total k).trans e).toLinearMap =
      (T.B.onWeight k j).map e.toLinearMap := by
  change (T.W.onWeight k j).map (e.toLinearMap.comp (T.total k).toLinearMap) = _
  rw [Submodule.map_comp,total,T.comparison.total_weight _ _ _ _ hj]

def Resolution.model : Model L k where
  full := u
  C := T.C
  P := T.grade
  W := T.W
  F := T.F
  R := T.comparison.pull (T.stable.reality q)
  b := T.b
  l := T.l
  end' := T.complete
  condition := T.pure
  compare := (T.total k).trans e
  real x := by
    have he := T.comparison.real T.complete T.exhaustive k (T.stable.reality q) x
    rw [T.stable.site] at he
    exact (congrArg e he).trans (s _)
  rational j hj := by
    rw [T.weight_eqn k e j hj]; exact r _ (T.stable j)

theorem Resolution.weight (n : ℤ) :
    (T.model k u e s r).structure'.W n=(T.B.onWeight k (cut (k+T.b) T.l n)).map e.toLinearMap :=
  T.weight_eqn k e _ (small ..)

open CategoryTheory RelativeBetti
variable {X : TopCat.{0}} {A : Set X} {f : ∀i,C(D.X i,X)} {k}
    (a : Hyperdescent.Pair.Resolves D A f k) [Module.Finite ℤ (HZ (Cycles.Transport.pair A) k)]

def Resolution.pair : Model (RelativeBetti.lattice (Cycles.Transport.pair A) k) k :=
  T.model k _ (DeligneRational.comparison h a) (DeligneRational.real h a q) (DeligneRational.defined h a q)

end SharpPeriods.DeligneGeometry


end

/-! ## Resolution criteria on geometric fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGeometry
open Deligne DeligneComplex DeligneDiagram DeligneColumns AlgebraicBundleDiagram
open RelativeBetti RationalHodge Module CategoryTheory AlgebraicGeometry
open scoped Schemes
variable {N : ℕ} {X Y U : Schemes.Space} {i : Y ⟶ X} {C : Hypercover.Pair i N N}
    {p : X ⟶ U} {W : Type} {a : W → Schemes.Point U}
    {L : Diagram.Bundle (Hyperdescent.Pair.shape N) W}
    (F : Hyperdescent.Pair.Frame C p a L) (t : W) {k : ℕ}
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]
    [LocallyOfFiniteType U.hom] [CompactSpace U.left]
    [IsClosedImmersion (a t).left] (hk : k+2 ≤ N) (c : (L.fiber t).Cancel)


attribute [local instance] DeligneRational.fiberFinite
variable (T : Resolution (L.fiber t) c (DeligneRational.shape N))

def geometric : Model (RelativeBetti.lattice (Schemes.actual p i (a t)) k) k :=
  T.model k (RelativeBetti.full _ _) (DeligneRational.fiber F t hk c)
    (DeligneRational.fiber_real F t hk c) (DeligneRational.fiber_rational F t hk c)

theorem weight (n : ℤ) : (geometric F t hk c T).structure'.W n =
    (T.B.onWeight k (cut (k+T.b) T.l n)).map (DeligneRational.fiber F t hk c).toLinearMap :=
  T.weight k _ (DeligneRational.fiber F t hk c) (DeligneRational.fiber_real F t hk c)
    (DeligneRational.fiber_rational F t hk c) n

theorem hodge (n : ℤ) : (geometric F t hk c T).structure'.F n =
    (T.F.on k n).map ((T.total k).trans (DeligneRational.fiber F t hk c)).toLinearMap := rfl

end SharpPeriods.DeligneGeometry


end

/-! ## The criterion for a diagram whose nodes are pure -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGeometry
open Deligne DeligneComplex DeligneDiagram AlgebraicBundleDiagram
open Hodge RationalHodge
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {L : Set V} {K : Set U}

open DeligneColumns
variable {A : Type} [CommRing A] [Algebra ℂ A] {G : Diagram.Shape}
    (S : Rings A G) (E : S.Presentation) [∀i,Algebra.Smooth ℂ (S.R i)]
    (q : DeligneRational.Defined G) (F : Forms S.abs.split) (t : Purity (actual S E q.real) F)

def ordinary : Resolution S.space S.square q where
  C := S.absolute
  grade := S.abs.grade
  W := (columns S.abs.split).total
  B := (columns (DeligneColumns.ordinary S)).total
  F := F.total
  b := -(depth G : ℤ)
  l := depth G+1
  complete := exhaustive S.abs.split
  exhaustive := exhaustive _
  stable := DeligneRational.supports S.square
  comparison := (DeligneColumns.integral S E).total
  pure := (actual S E q.real).deligne F t.hypotheses

theorem computes (k : ℕ) : ((ordinary S E q F t).total k).toLinearMap = S.graded E k :=
  integration S E k

open scoped AffineRings
open RelativeBetti CategoryTheory
variable {X : TopCat.{0}} {Z : Set X} {f : ∀i,C(S.space.X i,X)} {k : ℕ}
  (u : Hyperdescent.Pair.Resolves S.space Z f k) [Module.Finite ℤ (HZ (Cycles.Transport.pair Z) k)]

theorem evaluates (x : S.abs.H k) (z : S.space.Betti k) :
    ((ordinary S E q F t).pair u).compare x (u.linear z)=S.pair E k x z := by
  change Evaluation.pair S.square k (((ordinary S E q F t).total k).toLinearMap x) (u.linear.symm (u.linear z))=_
  rw [computes,LinearEquiv.symm_apply_apply];rfl

end SharpPeriods.DeligneGeometry
