module

public import PeriodGeometricScalar.Partition
public import PeriodGeometricScalar.Window

@[expose] public section

/-!
# Comparison of the original sections with their restrictions on a sheet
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

theorem cut (C : Chart D.M) (h : C.U.val ≤ T.O) (x : RealSpace k)
    (p : Schemes.Point S) (hx : p ∈ Op.locus C.U) :
    D.sections ω x p = D.sections (fun i => Stalk.cut D.M h (ω i)) x p := by
  funext c i
  change D.period (ω i) p c = D.period (Stalk.cut D.M h (ω i)) p c
  rw [← D.eval,← D.eval]
  exact (Dual.restrict _ h hx (ω i)).symm

include hu he in
theorem situated (C : Chart D.M) (s : C.Pieces) (h : C.U.val ≤ T.O)
    (Y : Set (RealSpace (k+(dim C+dim C))))
    (hi : ∀ z ∈ Y, Grid.join z ∈ (C.part s).part ∧ T.allowed (initial z) (C.enter s (Grid.join z))) :
    Situated D (U := U) (a := a) (chart C s _ Subset.rfl (described C s))
      (fun i => Stalk.cut D.M h (ω i)) Y := by
  intro z hz
  obtain ⟨hv,ha⟩ := hi z hz
  have hs : suffix z ∈ coordinates C s := by
    change decode (suffix z) ∈ (C.part s).part
    rwa [decode_tail]
  refine ⟨hs,?_⟩
  change (initial z,C.enter s (decode (suffix z))) ∈ U ∧
    a (initial z) (C.enter s (decode (suffix z))) =
      D.sections (fun i => Stalk.cut D.M h (ω i)) (initial z) (C.enter s (decode (suffix z)))
  rw [decode_tail]
  exact ⟨hu ha,(he _ _ ha).trans (cut D T ω C h _ _ (C.mem s _))⟩

end SharpPeriods.GeometricScalar
