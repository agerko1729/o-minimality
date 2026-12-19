module

public import PeriodEmbeddings.CohomologyMap
public import PeriodAlgebraicPairs.Dual

@[expose] public section

/-!
# Naturality of integration

On any test germ the complex alternating form
pulls back by the algebra homomorphism. Tame
simplices admit such tests almost everywhere.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set MeasureTheory Filter SharpPeriods.Cycles SharpPeriods.Cycles.Chains
open SharpPeriods.AlgebraicPairs SharpPeriods.Cech SharpPeriods.Hartshorne SharpPeriods.DeRham
open scoped Classical

namespace SharpPeriods.Embeddings

variable {m a b n k p q : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {A B : Covering m K}
    (f : Hom A B) {D : Diagram.Bundle (shape m) (RealSpace a)} {E : Diagram.Bundle (shape m) (RealSpace b)}
    {F : Diagram.Coordinates D} {G : Diagram.Coordinates E} {U : Set (RealSpace a)} {V : Set (RealSpace b)}
    (L : Realization F A.cochains U) (M : Realization G B.cochains V) {s : RealSpace a} {t : RealSpace b}
    (ρ : (E.fiber t).Morphism (D.fiber s))

structure Compatible : Prop where
  scalar : ∀ i c x, slice (L.value i) s c (F.place s i (ρ.map i x)) = slice (M.value i) t (f.map i c) (G.place t i x)
  carries : ∀ n i, MapsTo (fun z => (ρ.map i).comp z) (tame (G.place t i) n) (tame (F.place s i) n)

namespace Compatible

variable {f L M ρ} (h : Compatible f L M ρ) (hs : s ∈ U) (ht : t ∈ V)
    {j : (shape m).Node} (g : RealSpace n → (E.fiber t).X j) (x : RealSpace n)
    (hg : ContDiffAt ℝ ⊤ ((G.place t j) ∘ g) x)
    (he : ContDiffAt ℝ ⊤ ((F.place s j) ∘ (ρ.map j) ∘ g) x)

include h in
theorem natural :
    L.sample hs (Diagram.Charted.test F s ((ρ.map j) ∘ g) x he) (frame n) =
      (M.sample ht (Diagram.Charted.test G t g x hg) (frame n)).comp (f.map j) :=
  Reads.natural _ _ _ _ _ _ rfl (fun c => Eventually.of_forall fun y => h.scalar j c (g y))

variable {u : A.cochains.Cochain} {W : Realization.Representatives A.cochains}
    {Y : Realization.Representatives B.cochains} (hw : A.cochains.Represents u W)
    (hy : B.cochains.Represents (f.total u) Y)

include h hs ht hg he hw hy in
theorem density_eq :
    density ((F.place s j) ∘ (ρ.map j) ∘ g) ((L.forms W).ambient.field s n j) x =
      density ((G.place t j) ∘ g) ((M.forms Y).ambient.field t n j) x := by
  rw [L.read_density hs hw _ x he,M.read_density ht hy g x hg]
  change L.eval hs _ _ _ = M.eval ht _ _ (transfer (f.map j) (f.along j) n (u n j))
  unfold Realization.eval
  rw [Sample.on_transfer]
  simp only [h.natural hs ht g x hg he]

variable {σ : Simp ((E.fiber t).X j) n} (hσ : σ ∈ tame (G.place t j) n)

include h hs ht hw hy hσ in
theorem on_atom :
    ((L.forms W).ambient.cochain s n j).comp (mapping (ρ.map j) n) (atom σ) =
      (M.forms Y).ambient.cochain t n j (atom σ) := by
  rw [LinearMap.comp_apply,mapping_atom]
  simp only [Diagram.Forms.cochain,extend_atom]
  apply integral_congr_ae
  filter_upwards [Cohomologous.analytic (G.place t j) hσ,Cohomologous.analytic _ (h.carries n j hσ)] with x hx hx'
  exact h.density_eq hs ht (sample σ) x hx hx' hw hy

include h hs ht hw hy in
theorem reads {v : (D.fiber s).H k → ℂ} (hv : (L.forms W).ambient.Evaluates s k v) :
    (M.forms Y).ambient.Evaluates t k (v ∘ ρ.classes k) := by
  intro x hx
  have he : F.Tame s (ρ.cycles k x).val := fun i j => supports_push (h.carries i j) (hx i j)
  rw [Function.comp_apply,ρ.on_class,hv _ he]
  change (∑ n ∈ Finset.range (k+1), ∑ i, (L.forms W).ambient.cochain s n i (mapping (ρ.map i) n (x.val n i))) =
    ∑ n ∈ Finset.range (k+1), ∑ i, (M.forms Y).ambient.cochain t n i (x.val n i)
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => ?_
  exact supported_ext (fun _ hσ => h.on_atom hs ht hw hy hσ) (hx n i)

variable (S : Diagram.Geometry D k p) (T : Diagram.Geometry E k q)
    (L' : Realization S.coords A.cochains U) (M' : Realization T.coords B.cochains V)
    (hU : U ⊆ S.valid) (hV : V ⊆ T.valid) (h' : Compatible f L' M' ρ)

include hs ht h' in
theorem cohomology (z : A.cochains.Cohomology k) :
    readClass T M' hV (f.induced k z) t = readClass S L' hU z s ∘ ρ.classes k := by
  obtain ⟨x,rfl⟩ := A.cochains.surj k z
  obtain ⟨W,hw⟩ := A.cochains.representatives x.val
  obtain ⟨Y,hy⟩ := B.cochains.representatives (f.total x.val)
  have hi := M'.cocycle ht hy (B.cochains.isClosed (f.cycle k x.2))
  have h₁ := Hartshorne.evaluates S L' hU _ hs x rfl W hw
  have h₂ := Hartshorne.evaluates T M' hV _ ht (f.cycles k x) (f.induced_class k x).symm Y hy
  exact (T.pairing t (hV ht) _ hi.realizes).unique h₂ (h'.reads hs ht hw hy h₁)

end Compatible
end SharpPeriods.Embeddings

end

/-!
## The comparison of the complex points

Algebraic pullback gives a polynomial map in
the chosen ambient coordinates. This map sends
tame simplices to tame simplices.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Cycles.Chains SharpPeriods.Stokes.Description
open SharpPeriods.AlgebraicPairs SharpPeriods.Cech SharpPeriods.AffineRings SharpPeriods.Boxes SharpPeriods.Volumes
open scoped Classical

namespace SharpPeriods.Embeddings

variable {a b n : ℕ}

theorem compose_poly {W : Set (RealSpace n)} {u : RealSpace n → RealSpace a} {g : RealSpace a → RealSpace b}
    (hu : Described (· ∈ mapGraph W u)) (hg : Tuple g) : Described (· ∈ mapGraph W (g ∘ u)) := by
  have hf := (Copy.left n b).comp (Copy.left (n+b) a)
  have hk := (Copy.right n b).comp (Copy.left (n+b) a)
  have hi := Copy.right (n+b) a
  obtain ⟨d,hd⟩ := (hu.pull (Tuple.copy (hf.append hi))).both ((Tuple.copy hk).eqv (hg.pre hi))
  have hs : Described (fun z : RealSpace (n+b) => ∃ w : RealSpace a,
      Fin.append (initial z) w ∈ mapGraph W u ∧ suffix z = g w) := by
    refine ⟨Tests.projectCost (n+b+a) d,?_⟩
    simpa only [mem_ofPred_eq,initial_append,suffix_append,Function.comp_apply] using Tests.exBlock hd
  refine hs.of_iff fun z => ?_
  simp only [mapGraph,mem_ofPred_eq,initial_append,suffix_append,Function.comp_apply]
  exact ⟨fun ⟨_,⟨hw,he⟩,hy⟩ => ⟨hw,hy.trans (congrArg _ he)⟩,fun h => ⟨_,⟨h.1,rfl⟩,h.2⟩⟩

namespace Hom

variable {m : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {A B : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)]
    (f : Hom A B) (S : Affine K) (R : Frames A) (Q : Frames B) (t : S.Ambient) (i : Index m)

def pre := (R i).pre (Q i) ((f.map i).restrictScalars ℂ)

theorem pre_mem {x : (Q i).Ambient} (hx : x ∈ (layout B S Q).fiber i t) :
    f.pre R Q i x ∈ (layout A S R).fiber i t := by
  refine ⟨(R i).pre_along (Q i) _ (f.along i) hx.1,?_⟩
  have he : ((f.map i).restrictScalars ℂ).comp (IsScalarTower.toAlgHom ℂ K (A.ring i)) =
      IsScalarTower.toAlgHom ℂ K (B.ring i) := AlgHom.ext (f.map i).commutes
  change S.pre (R i) _ ((R i).pre (Q i) _ x) = t
  rw [S.pre_comp _ _ _ _ hx.1]
  exact (congrArg (fun u => S.pre (Q i) u x) he).trans hx.2

def fiberMap : C(((layout B S Q).bundle.fiber t).X i,((layout A S R).bundle.fiber t).X i) :=
  ⟨fun x => ⟨f.pre R Q i x.val,f.pre_mem S R Q t i x.2⟩,
    (((R i).pre_smooth (Q i) _).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem read_fiber (x : ((layout B S Q).bundle.fiber t).X i) :
    A.readPoint (layout A S R) i t (f.fiberMap S R Q t i x) = f.point i (B.readPoint (layout B S Q) i t x) := by
  apply Subtype.ext
  apply (R i).injective
  refine (A.read_eq _ _ _ _).trans ?_
  exact ((congrArg (f.pre R Q i) (B.read_eq _ _ _ x)).symm).trans ((R i).pre_store (Q i) _ _)

def mapFiber : ((layout B S Q).bundle.fiber t).Morphism ((layout A S R).bundle.fiber t) where
  map := f.fiberMap S R Q t
  comm i j e := by
    refine ContinuousMap.ext fun x => Subtype.ext ?_
    let h := (adj e).subset
    have he : ((B.restrict i j h).restrictScalars ℂ).comp ((f.map i).restrictScalars ℂ) =
        ((f.map j).restrictScalars ℂ).comp ((A.restrict i j h).restrictScalars ℂ) :=
      congrArg (fun g => g.restrictScalars ℂ) (f.comm i j h)
    refine ((R i).pre_comp (Q i) (Q j) _ _ x.2.1).trans ?_
    exact (congrArg (fun g => (R i).pre (Q j) g x.val) he).trans ((R i).pre_comp (R j) (Q j) _ _ x.2.1).symm

theorem compatible : Compatible f ((layout A S R).realize A.constant) ((layout B S Q).realize B.constant)
    (f.mapFiber S R Q t) where
  scalar i b x := by
    change Hartshorne.slice ((layout A S R).value i) t _ _ = Hartshorne.slice ((layout B S Q).value i) t _ _
    rw [Layout.value_at,Layout.value_at]
    exact (R i).pre_value (Q i) ((f.map i).restrictScalars ℂ) b x.2.1
  carries n i _ h := compose_poly h ((R i).pre_poly (Q i) ((f.map i).restrictScalars ℂ))

end Hom
end SharpPeriods.Embeddings