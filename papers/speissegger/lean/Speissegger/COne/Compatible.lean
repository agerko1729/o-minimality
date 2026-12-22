module

public import Speissegger.COne.Maps
public import Speissegger.Subanalytic.Formulas

@[expose] public section

/-!
# From a globally subanalytic graph to its zero extension

The graph need only be given on its prescribed domain.
Compatibility is extended through projection in each
coordinate of the target. No boundedness is imposed.
-/

noncomputable section
open Set Function Dulac DulacOmin Hilbert16.Interior.Bridge
open Speissegger.Subanalytic

namespace Speissegger.COne

set_option autoImplicit false

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def Projects (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (E × F)},
    Compatible S → Compatible {x | ∃ y, (x,y) ∈ S}

theorem Projects.real : Projects ℝ := by
  intro E _ _ S h
  exact Compatible.ex h

theorem Projects.prod (hF : Projects F) (hG : Projects G) : Projects (F × G) := by
  intro E _ _ S h
  have hk : Respects (fun w : (E × F) × G => (w.1.1,w.1.2,w.2)) :=
    respects_pair (respects_fst.comp respects_fst) (respects_pair (respects_snd.comp respects_fst) respects_snd)
  have he : {x | ∃ y : F × G, (x,y) ∈ S} = {x | ∃ y : F, ∃ z : G, (x,y,z) ∈ S} := by
    ext x
    exact ⟨fun ⟨y,h⟩ => ⟨y.1,y.2,h⟩,fun ⟨y,z,h⟩ => ⟨(y,z),h⟩⟩
  rw [he]
  intro X p K v hv ht
  exact hF (hG (h.preimage hk)) K hv ht

theorem Projects.plane : Projects Plane := Projects.real.prod Projects.real

theorem Projects.of_surjective {f : F → G} (hF : Projects F) (hf : Respects f) (hs : Surjective f) :
    Projects G := by
  intro E _ _ S h
  have hk : Respects (fun w : E × F => (w.1,f w.2)) := respects_pair respects_fst (hf.comp respects_snd)
  have he : {x | ∃ y : G, (x,y) ∈ S} = {x | ∃ y : F, (x,f y) ∈ S} := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := hs y
      exact ⟨z,hy⟩
    exact fun ⟨y,hy⟩ => ⟨f y,hy⟩
  rw [he]
  intro X p K v hv ht
  exact hF (h.preimage hk) K hv ht

theorem Projects.coordinates (n : ℕ) : Projects (Fin n → ℝ) := by
  induction n with
  | zero =>
    exact Projects.real.of_surjective (Respects.const (0 : Fin 0 → ℝ))
      (fun y => ⟨0,Subsingleton.elim _ y⟩)
  | succ n ih =>
    let f := fun w : (Fin n → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) w.1 w.2
    have hs : Surjective f := fun y => ⟨(Fin.init y,y (Fin.last n)),Fin.snoc_init_self _⟩
    have hf : Respects f := by
      apply Respects.pi
      intro i
      induction i using Fin.lastCases with
      | last => simp only [f,Fin.snoc_last]; exact respects_snd
      | cast i =>
        simp only [f,Fin.snoc_castSucc]
        exact Respects.comp (Respects.linear (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) respects_fst
    intro E _ _ S h X p K g hg ht
    exact Projects.of_surjective (f := f) (Projects.prod ih Projects.real) hf hs h K hg ht

theorem Projects.finite [FiniteDimensional ℝ F] : Projects F := by
  let e := (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  intro E _ _ S h X p K g hg ht
  exact Projects.of_surjective (f := e.symm) (Projects.coordinates _) (Respects.linear e.symm.toContinuousLinearMap)
    e.symm.surjective h K hg ht

theorem compatible_union {S T : Set E} (hs : Compatible S) (ht : Compatible T) : Compatible (S ∪ T) := by
  have he : (Sᶜ ∩ Tᶜ)ᶜ = S ∪ T := by rw [compl_inter,compl_compl,compl_compl]
  rw [← he]
  intro X p K v hv he'
  exact Compatible.compl (Compatible.inter (Compatible.compl hs) (Compatible.compl ht)) K hv he'

variable {D : Set E} {V : E → F}

theorem compatible_domain (hp : Projects F) (h : Compatible (graphOn D V)) : Compatible D := by
  have he : {x | ∃ y, (x,y) ∈ graphOn D V} = D := by ext; simp [DulacOmin.graphOn]
  rw [← he]
  intro X p K v hv ht
  exact hp h K hv ht

theorem respects_indicator (hp : Projects F) (h : Compatible (graphOn D V)) :
    Respects (D.indicator V) := by
  have hD : Compatible D := compatible_domain hp h
  have hcomp (L : F →L[ℝ] ℝ) : Compatible {z : E × ℝ | L (D.indicator V z.1) = z.2} := by
    have hr : Respects (fun w : (E × ℝ) × F => (w.1.1,w.2)) :=
      respects_pair (respects_fst.comp respects_fst) respects_snd
    have hm : Compatible {w : (E × ℝ) × F | L w.2 = w.1.2} :=
      Respects.equal (Respects.comp (Respects.linear L) respects_snd) (respects_snd.comp respects_fst)
    have hk : Compatible {z : E × ℝ | ∃ v, (z.1,v) ∈ graphOn D V ∧ L v = z.2} := by
      intro X p K g hg ht
      exact hp (Compatible.inter (h.preimage hr) hm) K hg ht
    have hz : Compatible {z : E × ℝ | z.1 ∉ D ∧ 0 = z.2} :=
      Compatible.inter (Compatible.preimage (Compatible.compl hD) respects_fst)
        (Respects.equal (Respects.const (0:ℝ)) respects_snd)
    have he : {z : E × ℝ | L (D.indicator V z.1) = z.2} =
        {z | ∃ v, (z.1,v) ∈ graphOn D V ∧ L v = z.2} ∪ {z | z.1 ∉ D ∧ 0 = z.2} := by
      ext z
      by_cases hz : z.1 ∈ D <;> simp [DulacOmin.graphOn,hz]
    rw [he]
    intro X p K g hg ht
    exact compatible_union hk hz K hg ht
  intro X p K g hg L
  exact Compatible.apply (g := fun z => L (D.indicator V z)) (hcomp L) K hg

theorem respects_graph (hp : Projects F) (h : Compatible (graphOn univ V)) : Respects V := by
  have hv : Respects (univ.indicator V) := respects_indicator hp h
  rwa [indicator_univ] at hv

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {L : Set Atom}

theorem indicator_definable (h : DefMap L D V) : DefMap L univ (D.indicator V) := by
  have he : graphOn univ (D.indicator V) = graphOn D V ∪ graphOn Dᶜ (fun _ => (0 : F)) := by
    ext z
    by_cases hz : z.1 ∈ D <;> simp [DulacOmin.graphOn,hz]
  rw [DefMap,he]
  exact h.graph.union ((DefMap.const (0 : F)).restrict h.domain.compl (subset_univ _)).graph

theorem global_indicator (hp : Projects F) (h : Global (graphOn D V)) :
    Respects (D.indicator V) ∧ DefMap sourceAtoms univ (D.indicator V) :=
  ⟨respects_indicator hp h.compatible,indicator_definable h.definable⟩

end Speissegger.COne
