module

public import PeriodRefinement.Change
public import PeriodCech.Induced
public import PeriodCech.Pair
public import PeriodEmbeddings.FiberMap
public import PeriodAlgebraicPairs.GraphBound

@[expose] public section

/-! # Refinement maps in algebraic coordinates -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Cycles.Chains
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings SharpPeriods.AffineRings
open scoped Classical
namespace SharpPeriods.Refinement

variable {m l k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K]
    {A : Covering l K} {B : Covering m K} (f : Fin m → Fin l)

instance shiftedC [∀ i, Algebra ℂ (A.ring i)] : ∀ i, Algebra ℂ ((shift A f).ring i) :=
  fun i => inferInstanceAs <| Algebra ℂ (A.ring (Change.target f i))

instance shiftedT [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)] :
    ∀ i, IsScalarTower ℂ K ((shift A f).ring i) :=
  fun i => inferInstanceAs <| IsScalarTower ℂ K (A.ring (Change.target f i))

instance shiftedF [∀ i, Algebra.FiniteType K (A.ring i)] : ∀ i, Algebra.FiniteType K ((shift A f).ring i) :=
  fun i => inferInstanceAs <| Algebra.FiniteType K (A.ring (Change.target f i))

variable [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)]
    (b : Hom (shift A f) B) {S : Affine K} {R : Frames A} {Q : Frames B}
    {X : Type} [TopologicalSpace X] {D : Transport.Bundle S.Ambient X}
    {U : Set S.Ambient} {F : Family D U l} {G : Family D U m}
    (P : A.Atlas (layout A S R) F) (W : B.Atlas (layout B S Q) G)

def Matches : Prop := ∀ i x, P.chart (Change.target f i) (b.point i x) = W.chart i x

abbrev frames (R : Frames A) : Frames (shift A f) := fun i => R (Change.target f i)

abbrev link (S : Affine K) (R : Frames A) (Q : Frames B) (t : S.Ambient) (i : Index m) :
    C(((layout B S Q).bundle.fiber t).X i,((layout A S R).bundle.fiber t).X (Change.target f i)) :=
  b.fiberMap S (frames f R) Q t i

namespace Matches

variable {f b P W} (h : Matches f b P W) {t : S.Ambient} (ht : t ∈ U)

include h in
theorem comm (i : Index m) :
    ((P.realize.fiber ht).map (Change.target f i)).comp (link f b S R Q t i) = (W.realize.fiber ht).map i := by
  refine ContinuousMap.ext fun x => Subtype.ext ?_
  exact (congrArg (P.chart (Change.target f i)) (b.read_fiber S (frames f R) Q t i x)).trans (h i _)

def cover : Cech.Refinement (G.onFiber ht) (F.onFiber ht) where
  chart := f
  sub a := by
    rw [← Cover.intersection_single _ (Family.relative D t),← Cover.intersection_single _ (Family.relative D t),
      ← Change.target_single f a,← (W.realize.fiber ht).image,← (P.realize.fiber ht).image]
    rintro _ ⟨x,rfl⟩
    exact ⟨link f b S R Q t _ x,DFunLike.congr_fun (h.comm ht _) x⟩

theorem equation (i : Index m) :
    (h.cover ht).link (W.realize.fiber ht) (P.realize.fiber ht) i = link f b S R Q t i := by
  apply ContinuousMap.ext
  intro x
  apply ((P.realize.fiber ht).embedding _).injective
  exact DFunLike.congr_fun (((h.cover ht).comm (W.realize.fiber ht) (P.realize.fiber ht) i).trans (h.comm ht i).symm) x

end Matches
end SharpPeriods.Refinement


end

/-! # Signed algebraic pullback on a tame simplex -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set MeasureTheory Filter SharpPeriods.Cycles SharpPeriods.Cycles.Chains
open SharpPeriods.AlgebraicPairs SharpPeriods.Cech SharpPeriods.Hartshorne SharpPeriods.DeRham
open SharpPeriods.Embeddings
open scoped Classical
namespace SharpPeriods.Refinement

variable {l m n a k p q : ℕ} {K : Type} [CommRing K] [Algebra ℂ K]
    {A : Covering l K} {B : Covering m K} {X : Type} [TopologicalSpace X]
    {I : Cech.Cover X m} {J : Cech.Cover X l} {Y : Set X}
    (R : Cech.Refinement I J) (f : Hom (shift A R.chart) B)
    {D : Diagram.Bundle (shape l) (RealSpace a)} {E : Diagram.Bundle (shape m) (RealSpace a)}
    {F : Diagram.Coordinates D} {G : Diagram.Coordinates E} {U : Set (RealSpace a)}
    (L : Realization F A.cochains U) (M : Realization G B.cochains U) {t : RealSpace a}
    (P : J.Atlas Y (D.fiber t)) (Q : I.Atlas Y (E.fiber t))

structure Compatible : Prop where
  scalar : ∀ i c x, slice (L.value (R.target i)) t c (F.place t _ (R.link Q P i x)) =
    slice (M.value i) t (f.map i c) (G.place t i x)
  carries : ∀ n i, MapsTo (fun z => (R.link Q P i).comp z) (tame (G.place t i) n) (tame (F.place t (R.target i)) n)
  constant : ∀ i c x, slice (M.value i) t (algebraMap K (B.ring i) (algebraMap ℂ K c)) (G.place t i x) = c

namespace Compatible

variable {R f L M P Q} (h : Compatible R f L M P Q) (ht : t ∈ U)
    {j : (shape m).Node} (g : RealSpace n → (E.fiber t).X j) (x : RealSpace n)
    (hg : ContDiffAt ℝ ⊤ ((G.place t j) ∘ g) x)
    (he : ContDiffAt ℝ ⊤ ((F.place t (R.target j)) ∘ (R.link Q P j) ∘ g) x)

include h in
theorem natural :
    L.sample ht (Diagram.Charted.test F t ((R.link Q P j) ∘ g) x he) (frame n) =
      (M.sample ht (Diagram.Charted.test G t g x hg) (frame n)).comp (f.map j) :=
  Reads.natural _ _ _ _ _ _ rfl (fun c => Eventually.of_forall fun y => h.scalar j c (g y))

include h in
theorem scale (c : ℂ) (u : B.cochains.Space n j) :
    M.eval ht (Diagram.Charted.test G t g x hg) (frame n) (algebraMap ℂ K c • u) =
      c * M.eval ht (Diagram.Charted.test G t g x hg) (frame n) u := by
  have he : (M.sample ht (Diagram.Charted.test G t g x hg) (frame n)).point (algebraMap K (B.ring j) (algebraMap ℂ K c)) = c := by
    rw [Realization.sample,Reads.point_apply]
    exact h.constant j c (g x)
  rw [← IsScalarTower.algebraMap_smul (B.ring j) (algebraMap ℂ K c) u,Realization.eval,Sample.scale,he]

variable {u : A.cochains.Cochain} {W : Realization.Representatives A.cochains}
    {Z : Realization.Representatives B.cochains} (hw : A.cochains.Represents u W)
    (hz : B.cochains.Represents (f.total (total A R.chart u)) Z)

include h ht hg he hw hz in
theorem density_eq :
    R.weight j * density ((F.place t (R.target j)) ∘ (R.link Q P j) ∘ g) ((L.forms W).ambient.field t n (R.target j)) x =
      density ((G.place t j) ∘ g) ((M.forms Z).ambient.field t n j) x := by
  rw [L.read_density ht hw _ x he,M.read_density ht hz g x hg,Hom.total_apply,total_apply,map_smul,h.scale]
  change _ * L.eval ht _ _ _ = _ * M.eval ht _ _ (transfer (f.map j) (f.along j) n (u n (R.target j)))
  unfold Realization.eval
  rw [Sample.on_transfer]
  simp only [h.natural ht g x hg he]

variable {σ : Simp ((E.fiber t).X j) n} (hσ : σ ∈ tame (G.place t j) n)

include h ht hw hz hσ in
theorem on_atom :
    R.pullback Q P ((L.forms W).ambient.cochain t) n j (atom σ) =
      (M.forms Z).ambient.cochain t n j (atom σ) := by
  rw [Cech.Refinement.pullback,LinearMap.smul_apply,LinearMap.comp_apply,mapping_atom]
  simp only [Diagram.Forms.cochain,extend_atom,smul_eq_mul]
  unfold integrate simplexIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Cohomologous.analytic (G.place t j) hσ,Cohomologous.analytic _ (h.carries n j hσ)] with x hx hx'
  exact h.density_eq ht (sample σ) x hx hx' hw hz

include h ht hw hz in
theorem reads {v : (D.fiber t).H k → ℂ} (hv : (L.forms W).ambient.Evaluates t k v) :
    (M.forms Z).ambient.Evaluates t k (v ∘ Cech.Refinement.classes Q P k) := by
  intro x hx
  have he : F.Tame t (R.cycle Q P x).val := R.supports Q P (fun n i _ hu => h.carries n i hu) hx
  rw [Function.comp_apply,R.classes_project,hv _ he]
  change ((L.forms W).ambient.cochain t).total k (R.forward Q P x.val) = _
  rw [R.read_period]
  change (∑ n ∈ Finset.range (k+1), ∑ i, R.pullback Q P ((L.forms W).ambient.cochain t) n i (x.val n i)) =
    ∑ n ∈ Finset.range (k+1), ∑ i, (M.forms Z).ambient.cochain t n i (x.val n i)
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => ?_
  exact supported_ext (fun _ hσ => h.on_atom ht hw hz hσ) (hx n i)

variable (S : Diagram.Geometry D k p) (T : Diagram.Geometry E k q)
    (L' : Realization S.coords A.cochains U) (M' : Realization T.coords B.cochains U)
    (hU : U ⊆ S.valid) (hV : U ⊆ T.valid) (h' : Compatible R f L' M' P Q)

include ht h' in
theorem cohomology (z : A.cochains.Cohomology k) :
    readClass T M' hV (pull R.chart k f z) t = readClass S L' hU z t ∘ Cech.Refinement.classes Q P k := by
  obtain ⟨x,rfl⟩ := A.cochains.surj k z
  obtain ⟨W,hw⟩ := A.cochains.representatives x.val
  let y := f.cycles k (cycles A R.chart k x)
  obtain ⟨Z,hz⟩ := B.cochains.representatives y.val
  have hi := M'.cocycle ht hz (B.cochains.isClosed y.2)
  have h₁ := Hartshorne.evaluates S L' hU _ ht x rfl W hw
  have h₂ := Hartshorne.evaluates T M' hV _ ht y rfl Z hz
  exact (T.pairing t (hV ht) _ hi.realizes).unique h₂ (h'.reads ht hw hz h₁)

end Compatible
end SharpPeriods.Refinement


end

/-! # Invariance of ordinary periods under refinement -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Cycles.Chains
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings SharpPeriods.AffineRings
open scoped Classical
namespace SharpPeriods.Refinement

variable {m l k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K]
    {A : Covering l K} {B : Covering m K} (f : Fin m → Fin l)

variable [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)]
    (b : Hom (shift A f) B) {S : Affine K} {R : Frames A} {Q : Frames B}
    {X : Type} [TopologicalSpace X] {D : Transport.Bundle S.Ambient X}
    {U : Set S.Ambient} {F : Family D U l} {G : Family D U m}
    (P : A.Atlas (layout A S R) F) (W : B.Atlas (layout B S Q) G)

namespace Matches

variable {f b P W} (h : Matches f b P W) {t : S.Ambient} (ht : t ∈ U)

theorem compatible : Compatible (h.cover ht) b ((layout A S R).realize A.constant) ((layout B S Q).realize B.constant)
    (P.realize.fiber ht) (W.realize.fiber ht) where
  scalar i c x := by
    rw [h.equation ht i]
    exact (b.compatible S (frames f R) Q t).scalar i c x
  carries n i := by
    rw [h.equation ht i]
    exact (b.compatible S (frames f R) Q t).carries n i
  constant i c x := by
    let v := B.readPoint (layout B S Q) i t x
    change Hartshorne.slice ((layout B S Q).value i) t _ _ = c
    rw [Layout.value_at]
    change (Q i).value (algebraMap K _ (algebraMap ℂ K c)) x.val = c
    rw [← B.read_eq (layout B S Q) i t x,Affine.value_store,← IsScalarTower.algebraMap_apply ℂ K (B.ring i)]
    exact v.val.commutes c

variable [Nontrivial K] (z : A.cochains.Cohomology k)

include h ht in
theorem same_value : (W.pairing (pull f k b z)).value t = (P.pairing z).value t := by
  let T := (layout A S R).geometry A.constant A.cancel k
  let T' := (layout B S Q).geometry B.constant B.cancel k
  let M := (layout A S R).realize A.constant
  let M' := (layout B S Q).realize B.constant
  let ρ := Cech.Refinement.classes (W.realize.fiber ht) (P.realize.fiber ht) k
  have hd := Compatible.cohomology (mem_univ t) T T' M M' Subset.rfl Subset.rfl (h.compatible ht) z
  refine LinearMap.ext fun c => ?_
  obtain ⟨x,rfl⟩ := (W.realize.equiv k ht).surjective c
  have hw := AlgebraicPairs.agrees W.realize T' M' Subset.rfl (subset_univ _) (pull f k b z) ht x
  have hp := AlgebraicPairs.agrees P.realize T M Subset.rfl (subset_univ _) z ht (ρ x)
  have he : P.realize.equiv k ht (ρ x) = W.realize.equiv k ht x := (P.realize.equiv k ht).apply_symm_apply _
  exact hw.trans ((congrFun hd x).trans (hp.symm.trans (congrArg ((P.pairing z).value t) he)))

include h in
theorem same : W.pairing (pull f k b z) = P.pairing z := by
  have he (t : S.Ambient) : (W.pairing (pull f k b z)).value t = (P.pairing z).value t := by
    by_cases ht : t ∈ U
    · exact h.same_value ht z
    simp only [Covering.Atlas.pairing,ordinary,Values.ordinary,Values.ordinaryValue,values,ht,dite_false]
    rfl
  exact congrArg (Pairing.mk D k) (funext he)

end Matches
end SharpPeriods.Refinement
