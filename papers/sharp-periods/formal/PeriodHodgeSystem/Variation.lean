module

public import PeriodHodgeSystem.Germs
public import PeriodHodgeSystem.PeriodMap
public import PeriodHodgeSystem.Lattice

@[expose] public section

/-!
# Monodromy from local data on the base
-/

noncomputable section

open Set Filter Matrix Module SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.Hodge

variable {X : Type*} [TopologicalSpace X] {V : X → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] {l r : ℕ} {M : Mat r}

/-- The weight, Hodge and polarization data of a graded-polarizable
variation on a base. `test` specifies its holomorphic curve germs.
Transversality is required in local flat coordinates of the graded
pieces. There is no condition on a puncture or on a deck matrix. -/
structure Variation (A : Germs V) (test : (ℂ → X) → ℂ → Prop) (l : ℕ) where
  depth : Fin l → ℕ
  fibre : ∀ x, Filtered (V x) l
  polar : ∀ x, (fibre x).Polarizable depth
  weight : ∀ i, Parallel A (fun x v => v ∈ (fibre x).W i)
  form : ∀ i x, ∀ a ∈ A x, ∀ b ∈ A x, a x ∈ (fibre x).W i.succ → b x ∈ (fibre x).W i.succ →
    ∀ᶠ y in 𝓝 x, (fibre y).form i (a y) (b y) = (fibre x).form i (a x) (b x)
  griffiths : ∀ p z, test p z → ∀ i d (B : Vec d →ₗ[ℂ] (∀ x, V x)),
    (∀ v, B v ∈ A (p z)) → (fibre (p z)).BasisMod i ((LinearMap.proj (p z)).comp B) →
    ∀ j ≤ depth i, HolomorphicStep (fun k w v => B v (p w) ∈ (fibre (p w)).step i k) j z

/-- A full integral lattice in the underlying local system. -/
structure LatticeSystem (A : Germs V) where
  carrier : ∀ x, Set (V x)
  full : ∀ x, Full (carrier x)
  parallel : Parallel A (fun x v => v ∈ carrier x)

namespace Variation

variable {A : Germs V} {test : (ℂ → X) → ℂ → Prop} (F : Variation A test l)
  (Y : CoverFrame V M) (hc : ∀ z ∈ upper, ContinuousAt Y.p z)
  (ht : ∀ z ∈ upper, test Y.p z) (ha : Y.Flat A)

include hc ht ha

/-- Pull the weight filtration back in a single flat frame. The
Gram matrices become constant by connectedness, even when no
splitting of the weight filtration is transported. -/
theorem pull : Y.Variation F.fibre F.depth := by
  have hw : Y.FlatWeights F.fibre := fun i => ha.parallel hc (F.weight i)
  refine ⟨hw, ?_, fun _ _ => F.polar _, ?_⟩
  · intro i z hz v w hv hw
    obtain ⟨a, ha', ea⟩ := ha _ hz v
    obtain ⟨b, hb', eb⟩ := ha _ hz w
    rw [ea.self_of_nhds] at hv
    rw [eb.self_of_nhds] at hw
    have e := F.form i (Y.p z) _ ha' _ hb' hv hw
    filter_upwards [ea, eb, (hc z hz).eventually e] with t h₁ h₂ h₃
    rwa [h₁, h₂, ea.self_of_nhds, eb.self_of_nhds]
  · intro i z hz j hj
    obtain ⟨B, hb, he⟩ := ha.lifts hz ((Y.weights F.fibre).columns i)
    have h : (LinearMap.proj (Y.p z)).comp B = Y.lift F.fibre i z :=
      LinearMap.ext (fun v => he.self_of_nhds v)
    apply (F.griffiths _ _ (ht z hz) i _ B hb (h.symm ▸ Y.adapted hw hz i) j hj).congr
    filter_upwards [he] with w he k v
    rw [he v]
    rfl

include F in
theorem circle : CircleSpectrum M := (F.pull Y hc ht ha).graded.circle

include F in
theorem quasi (L : LatticeSystem A) : QuasiUnipotent M :=
  (Y.integral _ (ha.parallel hc L.parallel) (L.full _)).quasi (F.circle Y hc ht ha)

end Variation

end SharpPeriods.Hodge
