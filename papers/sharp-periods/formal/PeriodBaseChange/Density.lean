module

public import PeriodBaseChange.Functorial
public import PeriodBaseChange.Analytic
public import PeriodEmbeddings.FiberMap

@[expose] public section

/-!
# Integration of completed forms after a change of base
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBase

open Set Function
open scoped Classical

open SharpLN.LN MeasureTheory Filter Cycles Cycles.Chains
open AlgebraicPairs Cech Hartshorne DeRham

variable {m a b n k p q : ℕ} {K K' : Type} [CommRing K] [Algebra ℂ K]
    [CommRing K'] [Algebra ℂ K'] {τ : K →ₐ[ℂ] K'} {A : Covering m K} {B : Covering m K'}
    (f : Arrow τ A B) {D : Diagram.Bundle (shape m) (RealSpace a)} {E : Diagram.Bundle (shape m) (RealSpace b)}
    {F : Diagram.Coordinates D} {G : Diagram.Coordinates E} {U : Set (RealSpace a)} {V : Set (RealSpace b)}
    (L : Realization F A.cochains U) (M : Realization G B.cochains V) {s : RealSpace a} {t : RealSpace b}
    (ρ : (E.fiber t).Morphism (D.fiber s))

structure Compatible : Prop where
  scalar : ∀ i c x, slice (L.value i) s c (F.place s i (ρ.map i x)) = slice (M.value i) t ((f.atNode i).map c) (G.place t i x)
  carries : ∀ n i, MapsTo (fun z => (ρ.map i).comp z) (tame (G.place t i) n) (tame (F.place s i) n)

namespace Compatible

variable {f L M ρ} (h : Compatible f L M ρ) (hs : s ∈ U) (ht : t ∈ V)
    {j : (shape m).Node} (g : RealSpace n → (E.fiber t).X j) (x : RealSpace n)
    (hg : ContDiffAt ℝ ⊤ ((G.place t j) ∘ g) x)
    (he : ContDiffAt ℝ ⊤ ((F.place s j) ∘ (ρ.map j) ∘ g) x)

include h in
theorem natural :
    L.sample hs (Diagram.Charted.test F s ((ρ.map j) ∘ g) x he) (frame n) =
      (f.atNode j).sample (M.sample ht (Diagram.Charted.test G t g x hg) (frame n)) :=
  read_sample _ _ _ _ _ _ rfl (fun c => Eventually.of_forall fun y => h.scalar j c (g y))

variable {u : A.cochains.Cochain} {W : Realization.Representatives A.cochains}
    {Y : Realization.Representatives B.cochains} (hw : A.cochains.Represents u W)
    (hy : B.cochains.Represents (f.total u) Y)

include h hs ht hg he hw hy in
theorem density_eq :
    density ((F.place s j) ∘ (ρ.map j) ∘ g) ((L.forms W).ambient.field s n j) x =
      density ((G.place t j) ∘ g) ((M.forms Y).ambient.field t n j) x := by
  rw [L.read_density hs hw _ x he,M.read_density ht hy g x hg]
  change L.eval hs _ _ _ = M.eval ht _ _ ((f.atNode j).forward (f.along j) n (u n j))
  unfold Realization.eval
  rw [Lift.evaluate]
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
end SharpPeriods.RelativeBase
