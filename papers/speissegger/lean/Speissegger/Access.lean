module

public import Speissegger.Transitions

@[expose] public section

/-!
# First hits when the endpoints have access to the same component

Let `H` be the allowed region for the open trajectory and `Y` the
outlet. Take the connected component of the inlet point `x` in
`Hᶜ ∪ Y ∪ {x}`. If this component contains the first hit `y` of `Y`,
the segment is a first return to that component. Indeed, a repeat of
`x` before the hit would imply an earlier hit by time translation.

The component varies definably, jointly in the inlet and the original
parameters. We do not assume the existence of a definable family of
paths from the inlet to the outlet.
-/

noncomputable section
open Set Dulac DulacOmin Hilbert16.Assembly
namespace Speissegger

set_option autoImplicit false

def access (H Y : Set Plane) (x : Plane) : Set Plane :=
  connectedComponentIn (Hᶜ ∪ Y ∪ {x}) x

theorem mem_access (H Y : Set Plane) (x : Plane) : x ∈ access H Y x :=
  mem_connectedComponentIn (.inr (mem_singleton x))

theorem access_of_connected {H Y K : Set Plane} {x y : Plane}
    (hc : IsPreconnected K) (hx : x ∈ K) (hy : y ∈ K) (hs : K ⊆ Hᶜ ∪ Y ∪ {x}) :
    y ∈ access H Y x :=
  hc.subset_connectedComponentIn hx hs hy

theorem avoids_start {X : Plane → Plane} {H Y : Set Plane} {γ : ℝ → Plane} {t : ℝ}
    (h : Returns.Segment X (H \ Y) γ 0 t) (ha : AnalyticOnNhd ℝ X univ)
    (hy : γ t ∈ Y) {s : ℝ} (hs : s ∈ Ioo 0 t) : γ s ≠ γ 0 := by
  intro he
  have g : Transport.Arc X (γ 0) (γ t) t γ :=
    ⟨h.lt, rfl, rfl, fun q hq => ⟨h.deriv q hq, ha _ (mem_univ _)⟩⟩
  have hh := g.cut hs.1.le (sub_pos.mpr hs.2) (show s + (t-s) ≤ t by linarith)
  rw [he] at hh
  have heq : γ (t-s) = γ t := by
    simpa only [sub_add_cancel] using
      g.agree hh (sub_nonneg.mpr hs.2.le) (sub_le_self _ hs.1.le) le_rfl
  exact (h.inside _ ⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩).2 (heq.symm ▸ hy)

theorem segment_access_iff {X : Plane → Plane} {H Y : Set Plane} {γ : ℝ → Plane}
    {t : ℝ} {x y : Plane} (ha : AnalyticOnNhd ℝ X univ)
    (hx : γ 0 = x) (he : γ t = y) (hy : y ∈ Y) :
    Returns.Segment X (H \ Y) γ 0 t ↔ Returns.Segment X ((H \ Y) \ access H Y x) γ 0 t := by
  constructor
  · intro h
    refine ⟨h.lt,h.deriv,h.regular,fun s hs => ⟨h.inside s hs, fun hc => ?_⟩⟩
    rcases connectedComponentIn_subset _ _ hc with ((hout | hin) | hstart)
    · exact hout (h.inside s hs).1
    · exact (h.inside s hs).2 hin
    exact avoids_start h ha (he.symm ▸ hy) hs ((mem_singleton_iff.mp hstart).trans hx.symm)
  intro h
  exact ⟨h.lt,h.deriv,h.regular,fun s hs => (h.inside s hs).1⟩

private theorem marked_access_iff {X : Plane → Plane} {H Y : Set Plane} {x y z : Plane}
    (ha : AnalyticOnNhd ℝ X univ) (hy : y ∈ Y) :
    Returns.Marked X (H \ Y) x y z ↔ Returns.Marked X ((H \ Y) \ access H Y x) x y z := by
  constructor
  · rintro ⟨t,γ,h,hx,he,hz⟩
    exact ⟨t,γ,(segment_access_iff ha hx he hy).mp h,hx,he,hz⟩
  rintro ⟨t,γ,h,hx,he,hz⟩
  exact ⟨t,γ,(segment_access_iff ha hx he hy).mpr h,hx,he,hz⟩

private theorem travel_access_iff {X : Plane → Plane} {H Y : Set Plane} {x y : Plane}
    (ha : AnalyticOnNhd ℝ X univ) (hy : y ∈ Y) :
    Returns.Travel X (H \ Y) x y ↔ Returns.Travel X ((H \ Y) \ access H Y x) x y :=
  ⟨fun h => ((marked_access_iff ha hy).mp h.first).travel,
   fun h => ((marked_access_iff ha hy).mpr h.first).travel⟩

/-- Apart from the degree bound and joint definability, no constraints
are placed on the field, sections or sets. -/
structure HitFamily (A E F : Type)
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] where
  d : ℕ
  V : A × Plane → Plane
  H : Set (A × Plane)
  Y : Set (A × Plane)
  I : Set (A × E)
  J : Set (A × F)
  i : A × E → Plane
  j : A × F → Plane
  polynomial : PolynomialFamily d V
  defV : DefMap sourceAtoms univ V
  defH : Definable sourceAtoms H
  defY : Definable sourceAtoms Y
  defi : DefMap sourceAtoms I i
  defj : DefMap sourceAtoms J j

variable {A E F : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

namespace HitFamily

variable (Q : HitFamily A E F)

/-- First positive hit of `Y` with the open part in `H`. -/
def hits : Set (A × E × F) :=
  {w | (w.1,w.2.1) ∈ Q.I ∧ (w.1,w.2.2) ∈ Q.J ∧ (w.1,Q.j (w.1,w.2.2)) ∈ Q.Y ∧
    Returns.Travel (fun p => Q.V (w.1,p)) (sliceAt Q.H w.1 \ sliceAt Q.Y w.1)
      (Q.i (w.1,w.2.1)) (Q.j (w.1,w.2.2))}

def markedHits : Set ((A × E × F) × Plane) :=
  {w | (w.1.1,w.1.2.1) ∈ Q.I ∧ (w.1.1,w.1.2.2) ∈ Q.J ∧
    (w.1.1,Q.j (w.1.1,w.1.2.2)) ∈ Q.Y ∧
    Returns.Marked (fun p => Q.V (w.1.1,p)) (sliceAt Q.H w.1.1 \ sliceAt Q.Y w.1.1)
      (Q.i (w.1.1,w.1.2.1)) (Q.j (w.1.1,w.1.2.2)) w.2}

def accessible : Set (A × E × F) :=
  {w | Q.j (w.1,w.2.2) ∈ access (sliceAt Q.H w.1) (sliceAt Q.Y w.1) (Q.i (w.1,w.2.1))}

theorem hits_iff (a : A) (u : E) (v : F) :
    (a,u,v) ∈ Q.hits ↔
      (a,u) ∈ Q.I ∧ (a,v) ∈ Q.J ∧ (a,Q.j (a,v)) ∈ Q.Y ∧
      ∃ (t : ℝ) (γ : ℝ → Plane),
        0 < t ∧ γ 0 = Q.i (a,u) ∧ γ t = Q.j (a,v) ∧
        (∀ s ∈ Icc 0 t, HasDerivAt γ (Q.V (a,γ s)) s) ∧
        (∀ s ∈ Icc 0 t, Q.V (a,γ s) ≠ 0) ∧
        (∀ s ∈ Ioo 0 t, (a,γ s) ∈ Q.H ∧ (a,γ s) ∉ Q.Y) := by
  constructor
  · rintro ⟨hi,hj,hy,t,γ,⟨ht,hd,hr,hg⟩,h₀,h₁⟩
    exact ⟨hi,hj,hy,t,γ,ht,h₀,h₁,hd,hr,hg⟩
  rintro ⟨hi,hj,hy,t,γ,ht,h₀,h₁,hd,hr,hg⟩
  exact ⟨hi,hj,hy,t,γ,⟨ht,hd,hr,hg⟩,h₀,h₁⟩

private theorem defIndicator {I : Set (A × E)} {i : A × E → Plane}
    (h : DefMap sourceAtoms I i) : DefMap sourceAtoms univ (I.indicator i) := by
  have he : graphOn univ (I.indicator i) = graphOn I i ∪ graphOn Iᶜ (fun _ => (0 : Plane)) := by
    ext z
    by_cases hz : z.1 ∈ I <;> simp [DulacOmin.graphOn,hz]
  rw [DefMap,he]
  exact h.graph.union ((DefMap.const (0 : Plane)).restrict h.domain.compl (subset_univ _)).graph

private def region : Set ((A × E) × Plane) :=
  {w | w.2 ∈ access (sliceAt Q.H w.1.1) (sliceAt Q.Y w.1.1) (Q.I.indicator Q.i w.1)}

private theorem defRegion : Definable sourceAtoms Q.region := by
  let w := DefMap.var (T := sourceAtoms) (X := (A × E) × Plane)
  have pi := w.fst.map (defIndicator Q.defi)
  have p := w.fst.fst.pair w.snd
  let U := {z : (A × E) × Plane |
    z.2 ∈ (sliceAt Q.H z.1.1)ᶜ ∪ sliceAt Q.Y z.1.1 ∪ {Q.I.indicator Q.i z.1}}
  have hU : Definable sourceAtoms U := by
    have he : U = {z : (A × E) × Plane |
      ((z.1.1,z.2) ∉ Q.H ∨ (z.1.1,z.2) ∈ Q.Y) ∨ z.2 = Q.I.indicator Q.i z.1} := by
      ext; simp only [U,mem_ofPred_eq,mem_union,mem_compl_iff,mem_singleton_iff,sliceAt]
    rw [he]
    exact ((p.test Q.defH.compl).union (p.test Q.defY)).union (Returns.plane_eq w.snd pi)
  exact (w.fst.pair (pi.pair w.snd)).test (family_components source_tests hU)

private def dropInlet : (A × E) × F →L[ℝ] A × F :=
  ((ContinuousLinearMap.fst ℝ A E).comp (ContinuousLinearMap.fst ℝ (A × E) F)).prod
    (ContinuousLinearMap.snd ℝ (A × E) F)

private def outlet : Set (A × F) := {w | w ∈ Q.J ∧ (w.1,Q.j w) ∈ Q.Y}

private theorem defOutlet : DefMap sourceAtoms Q.outlet Q.j := by
  have h := (DefMap.var (T := sourceAtoms) (X := A × F)).restrict Q.defj.domain (subset_univ _)
  exact Q.defj.restrict ((h.fst.pair Q.defj).preimage Q.defY) (fun _ h => h.1)

private def passage : Passage (A × E) E F where
  d := Q.d
  V := fun w => Q.V (w.1.1,w.2)
  W := Q.region
  H := {w | (w.1.1,w.2) ∈ Q.H ∧ (w.1.1,w.2) ∉ Q.Y}
  I := Prod.fst ⁻¹' Q.I
  J := dropInlet ⁻¹' Q.outlet
  i := fun w => Q.i w.1
  j := fun w => Q.j (w.1.1,w.2)
  polynomial := fun a => Q.polynomial a.1
  defV := (DefMap.var.fst.fst.pair DefMap.var.snd).map Q.defV
  defW := Q.defRegion
  defH := (DefMap.var.fst.fst.pair DefMap.var.snd).test (Q.defH.inter Q.defY.compl)
  connected := fun p => (isPreconnected_connectedComponentIn :
    IsPreconnected (connectedComponentIn
      ((sliceAt Q.H p.1)ᶜ ∪ sliceAt Q.Y p.1 ∪ {Q.I.indicator Q.i p}) (Q.I.indicator Q.i p)))
  defi := Q.defi.pull (ContinuousLinearMap.fst ℝ (A × E) E)
  defj := Q.defOutlet.pull (dropInlet (E := E))

private def liftInlet : A × E × F →L[ℝ] (A × E) × E × F :=
  let p := ContinuousLinearMap.fst ℝ A (E × F)
  let q := ContinuousLinearMap.snd ℝ A (E × F)
  (p.prod ((ContinuousLinearMap.fst ℝ E F).comp q)).prod q

private theorem lift_eq : Q.hits ∩ Q.accessible = liftInlet ⁻¹' Q.passage.graph := by
  ext ⟨a,u,v⟩
  let x := Q.i (a,u)
  let y := Q.j (a,v)
  let X := fun p => Q.V (a,p)
  let H := sliceAt Q.H a
  let Y := sliceAt Q.Y a
  let W := access H Y (Q.I.indicator Q.i (a,u))
  change ((a,u) ∈ Q.I ∧ (a,v) ∈ Q.J ∧ y ∈ Y ∧ Returns.Travel X (H \ Y) x y) ∧
    y ∈ access H Y x ↔
    ((a,u) ∈ Q.I ∧ (a,v) ∈ Q.J ∧ y ∈ Y) ∧ x ∈ W ∧ y ∈ W ∧
      Returns.Travel X ((H \ Y) \ W) x y
  by_cases hi : (a,u) ∈ Q.I
  · have hw : W = access H Y x := congrArg (access H Y) (indicator_of_mem hi Q.i)
    rw [hw]
    constructor
    · rintro ⟨⟨_,hj,hy,hr⟩,hc⟩
      exact ⟨⟨hi,hj,hy⟩,mem_access H Y x,hc,(travel_access_iff (Q.polynomial.analytic a) hy).mp hr⟩
    rintro ⟨⟨_,hj,hy⟩,_,hc,hr⟩
    exact ⟨⟨hi,hj,hy,(travel_access_iff (Q.polynomial.analytic a) hy).mpr hr⟩,hc⟩
  simp only [hi,false_and]

private def liftMark : (A × E × F) × Plane →L[ℝ] ((A × E) × E × F) × Plane :=
  (liftInlet.comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)

private theorem lift_mark_eq :
    Q.markedHits ∩ (Q.accessible ×ˢ univ) = liftMark ⁻¹' Q.passage.marked := by
  ext ⟨⟨a,u,v⟩,z⟩
  let x := Q.i (a,u)
  let y := Q.j (a,v)
  let X := fun p => Q.V (a,p)
  let H := sliceAt Q.H a
  let Y := sliceAt Q.Y a
  let W := access H Y (Q.I.indicator Q.i (a,u))
  change ((a,u) ∈ Q.I ∧ (a,v) ∈ Q.J ∧ y ∈ Y ∧ Returns.Marked X (H \ Y) x y z) ∧
    (y ∈ access H Y x ∧ z ∈ univ) ↔
    (((a,u) ∈ Q.I ∧ (a,v) ∈ Q.J ∧ y ∈ Y) ∧ z ∈ univ) ∧ x ∈ W ∧ y ∈ W ∧
      Returns.Marked X ((H \ Y) \ W) x y z
  by_cases hi : (a,u) ∈ Q.I
  · have hw : W = access H Y x := congrArg (access H Y) (indicator_of_mem hi Q.i)
    rw [hw]
    constructor
    · rintro ⟨⟨_,hj,hy,hr⟩,hc,hz⟩
      exact ⟨⟨⟨hi,hj,hy⟩,hz⟩,mem_access H Y x,hc,
        (marked_access_iff (Q.polynomial.analytic a) hy).mp hr⟩
    rintro ⟨⟨⟨_,hj,hy⟩,hz⟩,_,hc,hr⟩
    exact ⟨⟨hi,hj,hy,(marked_access_iff (Q.polynomial.analytic a) hy).mpr hr⟩,hc,hz⟩
  simp only [hi,false_and]

/-- Restricted to the accessible endpoint pairs, both joint relations
are predicates of the same o-minimal language, without further assumptions. -/
theorem named_accessible :
    Named.Names (language transitions) (Q.hits ∩ Q.accessible) ∧
    Named.Names (language transitions) (Q.markedHits ∩ (Q.accessible ×ˢ univ)) := by
  rw [Q.lift_eq, Q.lift_mark_eq]
  exact ⟨fun n e => Q.passage.named.1 n (liftInlet.comp e),
    fun n e => Q.passage.named.2 n (liftMark.comp e)⟩

theorem definable_accessible :
    Definable sourceAtoms (Q.hits ∩ Q.accessible) ∧
    Definable sourceAtoms (Q.markedHits ∩ (Q.accessible ×ˢ univ)) := by
  rw [Q.lift_eq, Q.lift_mark_eq]
  exact ⟨Q.passage.definable.1.pull liftInlet,Q.passage.definable.2.pull liftMark⟩

private theorem marks_sub (h : Q.hits ⊆ Q.accessible) : Q.markedHits ⊆ Q.accessible ×ˢ univ := by
  rintro ⟨⟨a,u,v⟩,z⟩ ⟨hi,hj,hy,hm⟩
  exact ⟨h ⟨hi,hj,hy,hm.travel⟩,mem_univ _⟩

/-- Only successful hits have to satisfy the accessibility condition. -/
theorem named (h : Q.hits ⊆ Q.accessible) :
    Named.Names (language transitions) Q.hits ∧ Named.Names (language transitions) Q.markedHits := by
  simpa only [inter_eq_left.mpr h,inter_eq_left.mpr (Q.marks_sub h)] using Q.named_accessible

theorem definable (h : Q.hits ⊆ Q.accessible) :
    Definable sourceAtoms Q.hits ∧ Definable sourceAtoms Q.markedHits := by
  simpa only [inter_eq_left.mpr h,inter_eq_left.mpr (Q.marks_sub h)] using Q.definable_accessible

end HitFamily

theorem accessible_first_hits :
    Named.Minimal (language transitions) ∧
    ∀ n m k : ℕ, ∀ Q : HitFamily (Fin n → ℝ) (Fin m → ℝ) (Fin k → ℝ),
      Q.hits ⊆ Q.accessible →
      Named.Names (language transitions) Q.hits ∧ Named.Names (language transitions) Q.markedHits :=
  ⟨transitions_ominimal,fun _ _ _ Q h => Q.named h⟩

end Speissegger
