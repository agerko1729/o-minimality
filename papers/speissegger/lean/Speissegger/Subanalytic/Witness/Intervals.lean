module

public import Speissegger.Subanalytic.Maps

/-!
# Finite collections of strict order cuts

A lower and an upper bound that enclose a witness on the ultrafilter
are strictly ordered on the coarser filter. Thus a finite collection
of such bounds leaves an open interval of choices.
-/

@[expose] public section
noncomputable section
open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {v f g : X → ℝ}

namespace Witness


def Below (K : Algebra p) (v : X → ℝ) := {b : X → ℝ // K.mem b ∧ ∀ᶠ x in p.u, b x < v x}
def Above (K : Algebra p) (v : X → ℝ) := {b : X → ℝ // K.mem b ∧ ∀ᶠ x in p.u, v x < b x}

variable (S : Finset (Below K v)) (T : Finset (Above K v))

def window (x : X) : Set ℝ :=
  {z | (∀ b ∈ S, b.val x < z) ∧ (∀ b ∈ T, z < b.val x)}

lemma window_actual : ∀ᶠ x in p.u, v x ∈ window S T x :=
  (S.eventually_all.mpr (fun b _ => b.property.2)).and (T.eventually_all.mpr (fun b _ => b.property.2))

lemma window_open (x : X) : IsOpen (window S T x) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  exact (S.eventually_all.mpr (fun b hb => lt_mem_nhds (hz.1 b hb))).and
    (T.eventually_all.mpr (fun b hb => gt_mem_nhds (hz.2 b hb)))

lemma window_nonempty : ∀ᶠ x in p.l, (window S T x).Nonempty := by
  have hh : ∀ᶠ x in p.l, ∀ b ∈ S, ∀ c ∈ T, b.val x < c.val x := by
    apply S.eventually_all.mpr
    intro b _
    apply T.eventually_all.mpr
    intro c _
    exact K.lt b.property.1 c.property.1 ((b.property.2.and c.property.2).mono
      fun _ h => h.1.trans h.2)
  filter_upwards [hh] with x hx
  by_cases hs : S.Nonempty
  · obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image S (fun b => b.val x) hs
    by_cases ht : T.Nonempty
    · obtain ⟨c,hc,hmin⟩ := Finset.exists_min_image T (fun c => c.val x) ht
      obtain ⟨a,h₀,h₁⟩ := exists_between (hx b hb c hc)
      exact ⟨a,fun _ h => (hmax _ h).trans_lt h₀,fun _ h => h₁.trans_le (hmin _ h)⟩
    exact ⟨b.val x+1,fun _ h => (hmax _ h).trans_lt (lt_add_one _),fun i h => (ht ⟨i,h⟩).elim⟩
  by_cases ht : T.Nonempty
  · obtain ⟨c,hc,hmin⟩ := Finset.exists_min_image T (fun c => c.val x) ht
    exact ⟨c.val x-1,fun i h => (hs ⟨i,h⟩).elim,fun _ h => (sub_one_lt _).trans_le (hmin _ h)⟩
  exact ⟨0,fun i h => (hs ⟨i,h⟩).elim,fun i h => (ht ⟨i,h⟩).elim⟩

lemma window_antitone {S' : Finset (Below K v)} {T' : Finset (Above K v)}
    (hs : S ⊆ S') (ht : T ⊆ T') (x : X) : window S' T' x ⊆ window S T x :=
  fun _ h => ⟨fun i hi => h.1 i (hs hi),fun i hi => h.2 i (ht hi)⟩

end Witness
end Speissegger.Subanalytic
