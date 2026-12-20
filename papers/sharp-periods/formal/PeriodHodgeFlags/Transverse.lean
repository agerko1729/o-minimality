module

public import PeriodHodgeFlags.Leibniz

@[expose] public section

/-!
# Equivalence of analytic and algebraic Griffiths transversality
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeFlags

open AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison
open Hodge (Vec)
open HodgeWeights (Flag Realizes)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P)
  (W T : Flag P) (A B : Part D.M)

theorem transverse (ha : Realizes D W A) (hb : Realizes D T B) (hw : W ≤ T)
    (hg : A.Lowers B D.F) : Transverse D W T := by
  intro L n p z hp hl u hu hm w
  obtain ⟨C,hx,⟨E⟩⟩ := Flat.joint D.M A.N (p z)
  let s := sections C A E
  let v := fun y i => Flat.read L (s i) (p y)
  have he : ∀ᶠ y in 𝓝 z,u y ∈ (present v y).toLinearMap.range := by
    filter_upwards [hm,hp.continuous.eventually (L.opened.eventually_mem hl),
      hp.continuous.eventually ((Op.open_locus _).eventually_mem hx)] with y hy hL hC
    change u y ∈ (Flat.presented L A.i E (p y)).toLinearMap.range
    rw [Flat.image D.identify L A.i E hL hC]
    change Flat.evaluate D.identify L _ _ ∈ A.space D.identify _
    rwa [ha]
  let Y := Flat.pull D.identify L (p z) (T (p z))
  refine tangent_span v (fun i => period D L hp hl hx (s i))
    (Flat.independent D.identify L A.i E hl hx A.split) u hu he w Y ?_ ?_
  · intro i
    change Flat.evaluate D.identify L _ (Flat.read L _ _) ∈ T _
    rw [Flat.reading _ _ hl]
    apply hw
    rw [← ha]
    exact Map.section_mem _ _ _ _
  intro i
  obtain ⟨δ,hδ⟩ := C.tangent_exists hp hx w
  change Flat.evaluate D.identify L _ (fderiv ℂ (Flat.read L (s i) ∘ p) z w) ∈ T _
  rw [derivative D L hp hl hx _ hδ,Flat.reading _ _ hl,← hb]
  obtain ⟨b,e⟩ := hg C.U δ (E.frame le_rfl i)
  change Map.app B.i _ b = (D.F.affine C.U).apply δ (s i) at e
  rw [← e]
  exact Map.section_mem _ _ _ _

theorem griffiths (ha : Realizes D W A) (hb : Realizes D T B) (hw : W ≤ T) :
    Transverse D W T ↔ A.Lowers B D.F :=
  ⟨fun h => lowers D W T A B h ha hb,transverse D W T A B ha hb hw⟩

end SharpPeriods.HodgeFlags
