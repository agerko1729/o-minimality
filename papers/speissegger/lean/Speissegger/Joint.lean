module

public import Speissegger.Analytic.Language
public import Speissegger.Intrinsic
public import Speissegger.Correspondence
public import Speissegger.Correspondence.Formulas
public import Speissegger.Regular
public import Speissegger.Itinerary

@[expose] public section

/-!
# Simultaneous o-minimality

The same first-order real structure can name the spherical graphs,
all the analytic correspondence and almost regular germs, the local
analytic planar passages, and the polynomial returns in all degrees.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger

def germs : Set (ℝ → ℝ) :=
  {f | Sphere.Correspondence f ∨ Regular.HasExpansion f}

def NamesSphere (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  (∀ X, Sphere.AnalyticField X → ∀ W C, Sphere.Sections W C →
    Named.Names L (Sphere.successors X W C) ∧
    Named.Names L (graphOn univ (Sphere.forward X W C))) ∧
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B : Set A) (V : A × Sphere.Space → Sphere.Space) (W H : Set (A × Sphere.Space)),
    IsCompact B → Definable sourceAtoms B → Sphere.Intrinsic B V →
    (∀ a ∈ B, Sphere.Tangent (fun p => V (a,p))) →
    Definable sourceAtoms W → Definable sourceAtoms H → W ⊆ B ×ˢ Sphere.globe →
    (∀ a ∈ B, IsPreconnected (sliceAt W a)) →
    (∀ a ∈ B, Disjoint (sliceAt H a) (sliceAt W a)) →
    Named.Names L (Sphere.returns V W H) ∧ Named.Names L (Sphere.markedReturns V W H)

def NamesItineraries (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  ∀ (d : ℕ) (E : Set (Connector.Data d × Plane × Plane))
    (bs : List (Itinerary.Block (Connector.Data d))),
    Definable sourceAtoms E → (∀ b ∈ bs, b.Named sourceAtoms) →
    (∀ b ∈ bs, Itinerary.Suitable (coefficientField d) E b) → bs ≠ [] →
    Named.Names L (Itinerary.graph (coefficientField d) E bs) ∧
      ∀ Y, Definable sourceAtoms Y → Named.Names L (Itinerary.firstGraph (coefficientField d) E bs Y)

theorem names_sphere {D : Set (ℝ → ℝ)} {d : D → ℝ} :
    NamesSphere (Named.language D d true (Named.allRelations sourceAtoms)) := by
  constructor
  · intro X hX W C h
    exact ⟨Named.names (h.successors hX),Named.names (h.progression hX).graph⟩
  intro A _ _ _ B V W H hB hb ha ht hw hh hsub hc hd
  exact ⟨Named.names (Sphere.intrinsic_returns hB hb ha ht hw hh hsub hc hd),
    Named.names (Sphere.intrinsic_marks hB hb ha ht hw hh hsub hc hd)⟩

theorem names_itineraries {D : Set (ℝ → ℝ)} {d : D → ℝ} :
    NamesItineraries (Named.language D d true (Named.allRelations sourceAtoms)) := by
  intro k E bs hE hb hs hn
  obtain ⟨_,hg,hh⟩ := Itinerary.coefficient_itineraries.2.2 k E bs hE hb hs hn
  exact ⟨Named.names hg,fun _ h => Named.names (hh _ h)⟩

theorem joint :
    ∃ d : germs → ℝ, (∀ f, 0 < d f) ∧
      Named.Minimal (Named.language germs d false (fun _ => ∅)) ∧
      let L := Named.language germs d true (Named.allRelations sourceAtoms)
      Named.Minimal L ∧ NamesSphere L ∧ Analytic.NamesPassages L ∧
        Named.NamesReturns sourceAtoms L ∧ NamesItineraries L ∧ Interprets sourceAtoms L := by
  have hg : Named.Simultaneous sourceAtoms germs := by
    apply Named.simultaneous common_expansion
    rintro f (h | h)
    · exact Sphere.Correspondence.definable h
    · exact Regular.HasExpansion.definable h
  obtain ⟨d,h,hr,hm,_,hp,hi⟩ := hg
  exact ⟨d,h,hr,hm,names_sphere,Analytic.names_passages,hp,names_itineraries,hi⟩

end Speissegger
