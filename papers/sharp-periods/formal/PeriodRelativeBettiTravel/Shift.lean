module

public import PeriodDiagram.Rates
public import PeriodRelativeBettiLocal

@[expose] public section

/-!
# Equivalences on homology of the nodes give equivalences on total homology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open Set CategoryTheory Topology Cycles.Chains RelativeBetti

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (f : C(X,Y)) (e : IsEmbedding f) (h : Descent.Preserves f)

include e h in
theorem adjust (n : ℕ) (z : Chain Y n) (hz : IsCycle (range f) n z) :
    ∃ b, z - boundary Y n b ∈ (mapping f n).range := by
  let m : Cycles.Transport.pair (univ : Set X) ⟶ Cycles.Transport.pair (range f) :=
    Cycles.Transport.ofMap f (fun x _ => ⟨x,rfl⟩)
  let g := (Homeomorph.Set.univ X).trans e.toHomeomorph
  have he : Descent.Preserves m.hom.left.hom := Descent.homotopy g.toHomotopyEquiv
  have hi := Local.complex_iso n m (Descent.pair m he h n)
  rw [Diagram.embedded_range f e]
  apply (residue_eq_zero_iff z).mp
  obtain ⟨v,hv⟩ := hz.represents
  obtain ⟨w,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp hi).2 v
  obtain ⟨y,hy⟩ := representative (univ : Set X) n w
  have hr := hy.map m
  exact hv.trans (hr.symm.trans (residue_relative (range f) n (mapping_within f (B := range f) (fun x => ⟨x,rfl⟩) y)))

variable {G : Diagram.Shape} {L D : Diagram.System G} (r : L.Morphism D)
  (hr : ∀ i, IsEmbedding (r.map i)) (hp : ∀ i, Descent.Preserves (r.map i))

include hr hp in
theorem shift : Nonempty r.image.Shift := by
  refine r.image.shift_of_liftable fun n i z hz => adjust _ (hr i) (hp i) n z ?_
  cases n with
  | zero => trivial
  | succ n =>
    change boundary _ _ _ ∈ (mapping (r.map i) n).range at hz
    rwa [Diagram.embedded_range (r.map i) (hr i)] at hz

include hr hp in
theorem preserves (hc : D.Cancel) (k : ℕ) : Function.Bijective (r.classes k) :=
  r.iso k hc (fun i => (hr i).injective) (shift r hr hp).some

end SharpPeriods.Hyperdescent.Pair
