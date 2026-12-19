module

public import PeriodContinuation.Atlas
public import PeriodGeometry.ProjectivePeriod

@[expose] public section

/-!
# Uniform sharp analytic costs on principal opens, with scalar continuation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Continuation

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal Set MvPolynomial AlgebraicChart

variable {k n r d b t J v e : ℕ} {P : CPoly n} {B : Ordinary n r}
  {I : Input k n d b} (A : Family B I t)

def Complete : Prop := MapsTo (baseMap I.map) I.source (⋃ i, (A.part i).image)

theorem Complete.covers (S : A.Select J) (h : Complete A) :
    I.source ⊆ ⋃ i, (S.atlas.patch i).source := by
  intro x hx
  obtain ⟨i,y,⟨hy,hg⟩,he⟩ := mem_iUnion.mp (h hx)
  obtain ⟨D,hD,hh⟩ := mem_iUnion₂.mp ((S i).cover hy)
  let q : S.Label := ⟨i,⟨D,hD⟩⟩
  refine mem_iUnion.mpr ⟨Fintype.equivFin S.Label q,?_⟩
  change x ∈ (S.localPatch ((Fintype.equivFin S.Label).symm (Fintype.equivFin S.Label q))).source
  rw [Equiv.symm_apply_apply]
  exact (A.part i).model.patch_lift D I _ _ _ hx hg hh he.symm

theorem uniform (hA : A.Scale J) (hv : v ≤ J) (he : e ≤ J)
    (Q : Horizontal.Pairing k r v e) (hQ : Q.regular I.source) {f : RealSpace k → RealSpace (v+v)}
    (hf : Paired B I.source (baseMap I.map) Q f) (hc : Complete A) :
    Psi _ (valueGraph I.source f) (Family.formatCap J) (Family.degreeCap J) := by
  obtain ⟨S,hS⟩ := A.select_bound hA
  have hbound (i : Fin S.count) : (S.atlas.patch i).format v ≤ Family.patchFormat J ∧
      (S.atlas.patch i).degree e ≤ Family.patchDegree J := Family.patch_le S hA hv he _
  have hsup : Finset.univ.sup (fun i => (S.atlas.patch i).format v) ≤ Family.patchFormat J :=
    Finset.sup_le fun i _ => (hbound i).1
  have hd : S.atlas.regularDegree e ≤ S.count * Family.patchDegree J := by
    unfold Atlas.regularDegree
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hbound i).2)
  have hk := hA.ambient
  refine (atlas S.atlas Q hf hQ (Complete.covers A S hc)).enlarge ?_ ?_
  · unfold Atlas.regularFormat Family.formatCap
    omega
  · have hh := hd.trans (Nat.mul_le_mul_right _ hS)
    unfold Family.degreeCap
    omega

/-- The scale can be chosen before the restriction of the base,
the readout and the initial vectors. -/
def Uniform (B : Ordinary n r) (P : CPoly n) :=
  ∀ k d b v e : ℕ, ∃ J : ℕ, ∀ (I : Input k n d b), MapsTo (baseMap I.map) I.source {x | eval x P ≠ 0} →
    ∀ (Q : Horizontal.Pairing k r v e) (f : RealSpace k → RealSpace (v+v)),
      Q.regular I.source → Paired B I.source (baseMap I.map) Q f →
      Psi ((v+v)+k) (valueGraph I.source f) (Family.formatCap J) (Family.degreeCap J)

theorem principal (h : ∃ b₀, ∀ b ≥ b₀, Nonempty (PrincipalCover B P b)) : Uniform B P := by
  intro k d b v e
  obtain ⟨b₀,hb⟩ := h
  let c := max b₀ b
  obtain ⟨S⟩ := hb c (le_max_left ..)
  choose L hl using fun i => (S.part i).scale_exists
  let J := v+e+k+n+r+d+c+S.count+Finset.univ.sup L
  refine ⟨J,fun I hI Q f hQ hf => ?_⟩
  let I' : Input k n d c := ⟨I.source,I.map,I.regular,
    fun i => ⟨(I.degrees i).1.trans (le_max_right ..),(I.degrees i).2.trans (le_max_right ..)⟩,I.signs⟩
  let T := S.family I' hI
  have hT : T.Scale J := by
    refine ⟨by unfold J; omega,by unfold J; omega,by unfold J; omega,by unfold J; omega,by unfold J; omega,
      by unfold J; omega,?_⟩
    exact fun i => (hl i).mono ((Finset.le_sup (f := L) (Finset.mem_univ i)).trans (Nat.le_add_left ..))
  apply uniform T hT (by unfold J; omega) (by unfold J; omega) Q hQ hf
  exact fun _ hx => mem_iUnion.mpr (S.cover _ (hI hx))

end SharpPeriods.Continuation
