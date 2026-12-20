module

public import PeriodApparentFrames.Probe

@[expose] public section

/-!
# Definability of scalar levels along the selected disc
-/

namespace SharpPeriods.ApparentFrames

open Set Function Filter ApparentMeromorphic AlgebraicBundle

set_option autoImplicit false

noncomputable section

open scoped Classical Topology AlgebraicGeometry Schemes Matrix AffineRings
open SharpLN.LN FreeConnection RationalEtale
variable {B : Type} [CommRing B] [Algebra ℂ B]

open CurveComparison Boxes Stokes.Description
variable {X : Schemes.Space} {M : X.left.Modules}
  [AlgebraicGeometry.Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  {F : Connection M} (hf : DefinableFrames F)
  {O : Set (Schemes.Point X)} (ho : IsOpen O) (u : DualSection M) (hu : Horizontal F O u)
  (s : ℝ) (T : Test X 2) (y : ℂ → Schemes.Point X)
  (hs : ∀ b z, T.allowed b z ↔ number b ∈ disc s ∧ z = y (number b))
  (hy : ∀ z ∈ disc s, y z ∈ O)

include hf ho hu hs hy in
theorem levels (w : Γ(M,T.O)) : Levels s (fun z => (u (y z)).eval w) := by
  let f : RealSpace 2 → Space 1 := fun b _ => (u (y (number b))).eval w
  have hg : T.Single (fun _ : Fin 1 => w) F f := by
    intro b z _
    refine ⟨u z,fun γ δ _ _ _ hb ht => ⟨fun i => u (δ i),?_,?_,?_⟩⟩
    · subst z; rfl
    · intro i
      obtain ⟨hi,he⟩ := (hs ..).mp (ht i)
      exact ⟨O,ho,he.symm ▸ hy _ hi,u,hu,.of_forall (fun _ => rfl)⟩
    · change (fun _ => (u (δ 1)).eval w) = _
      rw [((hs ..).mp (ht 1)).2]
  have hd : T.domain = number ⁻¹' disc s := by
    ext b
    simp only [Test.domain,mem_ofPred_eq,hs,mem_preimage,exists_and_left,exists_eq,and_true]
  have he := T.graph _ _ _ (T.sufficient F hf) hg
  rw [hd] at he
  intro c
  have hc : Tuple (fun x : RealSpace 2 => Fin.append x (plane c)) :=
    Tuple.append (fun i => Poly.var i) (fun i => Poly.const _)
  apply RationalSections.D.iff' (RationalSections.D.pull he hc)
  intro z
  change Fin.append z (plane c) ∈ Cycles.mapGraph _ _ ↔ _
  simp only [Cycles.mapGraph,mem_ofPred_eq,initial_append,suffix_append,mem_preimage,comp_apply]
  change _ ∧ plane c = plane _ ↔ _ ∧ _ = c
  rw [plane_inj.eq_iff,eq_comm]

include hf ho hu hs hy in
theorem global_levels (he : T.O = ⊤) (w : Γ(M,⊤)) : Levels s (fun z => (u (y z)).eval w) := by
  have h := levels hf ho u hu s T y hs hy
  rw [he] at h
  exact h w

end
end SharpPeriods.ApparentFrames
