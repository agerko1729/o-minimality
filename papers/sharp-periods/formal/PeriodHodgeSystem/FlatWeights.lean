module

public import PeriodHodgeSystem.Cover

@[expose] public section

/-!
# The weight filtration in a horizontal trivialization
-/

noncomputable section

open Set Filter Matrix Module SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.Hodge

namespace CoverFrame

variable {X : Type*} {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {l r : ℕ} {M : Mat r}

variable (Y : CoverFrame V M) (L : ∀ x, Filtered (V x) l)

def FlatWeights : Prop := ∀ i, Y.parallel (fun x v => v ∈ (L x).W i)

def weights : Weights r l :=
  Weights.fromChain (fun i => ((L _).W i).comap (Y.b Complex.I).toLinearMap)
    (by rw [Filtered.first, Submodule.comap_bot, LinearEquiv.ker])
    (by rw [Filtered.last, Submodule.comap_top])
    (fun _ _ h => Submodule.comap_mono ((L _).increasing h))

variable {L} (h : Y.FlatWeights L)

include h in
theorem mem_weight {z : ℂ} (hz : z ∈ upper) (i : Fin (l+1)) (v : Vec r) :
    v ∈ (Y.weights L).sub i ↔ Y.b z v ∈ (L _).W i :=
  Y.same (h i) i_upper hz v

include h in
theorem stable : (Y.weights L).Preserves M :=
  fun i v => (Y.invariant (h i) i_upper v).mpr

def action : (Y.weights L).Action M := (Y.weights L).action (Y.stable h)

variable (L)

/-- Lifts in the moving fiber of a fixed basis of a weight quotient. -/
def lift (i : Fin l) (z : ℂ) := (Y.b z).toLinearMap.comp ((Y.weights L).columns i)

variable {L} {z : ℂ} (hz : z ∈ upper) (i : Fin l)

include h hz

theorem adapted : (L _).BasisMod i (Y.lift L i z) := by
  have a := (Y.weights L).adapted i
  constructor
  · exact fun v => (Y.mem_weight h hz _ _).mp (a.mem v)
  · exact fun v hv => a.independent v ((Y.mem_weight h hz _ _).mpr hv)
  · rintro u hu
    obtain ⟨v, rfl⟩ := (Y.b z).surjective u
    obtain ⟨e, he⟩ := a.spans v ((Y.mem_weight h hz _ _).mpr hu)
    refine ⟨e, ?_⟩
    have k := (Y.mem_weight h hz _ _).mp he
    rwa [map_sub] at k

/-- A change after one turn may have any component of lower weight. -/
theorem difference (v : Vec ((Y.weights L).dim i)) :
    Y.b (z+1) (M *ᵥ (Y.weights L).columns i v) - Y.lift L i (z+1) ((Y.action h).graded i *ᵥ v)
      ∈ (L _).W i.castSucc := by
  have e := (Y.weights L).mod_weight (Y.action h) i v
  have k := (Y.mem_weight h (shift_upper hz) _ _).mp e
  rwa [map_sub] at k

theorem step_shift (j : ℕ) (v : Vec ((Y.weights L).dim i)) :
    Y.lift L i z v ∈ (L _).step i j ↔ Y.lift L i (z+1) ((Y.action h).graded i *ᵥ v) ∈ (L _).step i j := by
  have e := Y.shift_apply (fun x v => v ∈ (L x).step i j) hz ((Y.weights L).columns i v)
  exact (iff_of_eq e.symm).trans ((L _).mem_iff i (Y.difference h hz i v) j)

theorem form_shift (v w : Vec ((Y.weights L).dim i)) :
    (L _).form i (Y.lift L i z v) (Y.lift L i z w) =
      (L _).form i (Y.lift L i (z+1) ((Y.action h).graded i *ᵥ v))
        (Y.lift L i (z+1) ((Y.action h).graded i *ᵥ w)) := by
  let c := (Y.weights L).columns i
  have e := Y.shift_pair (fun x => (L x).form i) hz (c v) (c w)
  have k (x) := (Y.mem_weight h (shift_upper hz) _ _).mp
    (Y.stable h _ _ (((Y.weights L).adapted i).mem x))
  exact e.symm.trans ((L _).descends i _ _ _ _ (k v) (k w) (Y.difference h hz i v) (Y.difference h hz i w))

end CoverFrame

end SharpPeriods.Hodge
