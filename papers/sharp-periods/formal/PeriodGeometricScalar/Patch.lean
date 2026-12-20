module

public import PeriodGeometricScalar.Situation

@[expose] public section

/-!
# Scalar periods suffice for every semialgebraic test on an algebraic open
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricScalar

open GeometricPeriods AlgebraicBundle Volumes Stokes.Description
open SharpLN.LN SharpLN.Filtration Converse
open scoped Schemes

open Boxes
variable {S : Schemes.Space} {j : ℕ}

variable [Smooth S.hom] {P : Pair S} (D : Image P) {k v : ℕ} {L : Assignment} {R : Selection}
  {U : Locus.Domain S k} {a : Reading P k v} {f : RealSpace k → Hodge.Vec v}

  (T : Test S k) (ω : Fin v → Γ(D.M,T.O))
  (hu : Locus.incidence T ⊆ U) (he : ∀ x p, T.allowed x p → a x p = D.sections ω x p)
  (hL : Reads R L) (hD : R D) (hb : Branch P U a f)

include hu he hL hD hb in
theorem patch (C : Chart D.M) (s : C.Pieces) (h : C.U.val ≤ T.O) :
    Def L (Cycles.mapGraph (initial '' (T.patch ω D.F C s h).incidence T.cut) (Grid.split ∘ f)) := by
  let Y : Set (RealSpace (k+(dim C+dim C))) := (T.patch ω D.F C s h).incidence T.cut
  have hi : ∀ z ∈ Y, Grid.join z ∈ (C.part s).part ∧ T.allowed (initial z) (C.enter s (Grid.join z)) :=
    fun z hz => ⟨hz.1,T.enters ω D.F C s h hz⟩
  have hY : Described (· ∈ Y) := (T.patch ω D.F C s h).test (C.part_signs s) T.semi
  exact on_window D _ _ Y hL hD hb hY (situated D T ω hu he C s h Y hi)

include hu he hL hD hb in
theorem test : Def L (Cycles.mapGraph T.domain (Grid.split ∘ f)) := by
  choose C hc hs using fun x : T.O => shrink D.M T.O x x.property
  obtain ⟨J,hJ⟩ := T.compact.elim_finite_subcover (fun x => ((C x).U.val : Set S.left))
    (fun x => (C x).U.val.isOpen) (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hc ⟨x,h⟩⟩)
  let I := (j : J) × (C j.val).Pieces
  let _ := Fintype.ofFinite I
  let A (i : I) := T.patch ω D.F (C i.1.val) i.2 (hs _)
  let Y (i : I) := initial '' (A i).incidence T.cut
  have e : T.domain = ⋃ i ∈ (Finset.univ : Finset I), Y i := by
    ext x
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨p,hx⟩
      obtain ⟨j,hj,hp⟩ := mem_iUnion₂.mp (hJ hx.1)
      obtain ⟨s,h⟩ := T.to_patch ω D.F hx (C j) (hs j) hp
      exact ⟨⟨⟨j,hj⟩,s⟩,Finset.mem_univ _,h⟩
    rintro ⟨⟨j,s⟩,_,y,hy,rfl⟩
    exact ⟨_,T.enters ω D.F (C j.val) s (hs _) hy⟩
  rw [e]
  exact graph_union fun i _ => patch D T ω hu he hL hD hb (C i.1.val) i.2 (hs _)

end SharpPeriods.GeometricScalar
