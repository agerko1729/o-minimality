module

public import PeriodSchemes.Restrictions
public import PeriodCech.Family

@[expose] public section

/-!
# The topological pair above a scheme morphism to an affine base
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open scoped AffineRings
open Cycles.Transport

variable {X Y : Space} {m : ℕ} {K : Type} [CommRing K] [Algebra ℂ K]
  (p : X ⟶ affine K) (E : AffineRings.Affine K)

def slot (x : Point X) := E.store (algebraMapOf (x ≫ p))

theorem continuous_slot : Continuous (slot p E) :=
  E.continuous_store.comp ((affineHomeo K).continuous_invFun.comp (continuous_along p))

variable (f : Y ⟶ X)

/-- The complex points lying over the specified affine coordinates
with the induced topology of the total complex space. -/
def bundle : Bundle E.Ambient (Point X) :=
  ⟨fun s => {x | slot p E x = s},fun _ => range (along f)⟩

theorem bundle_locus (x : Point (affine K)) :
    (bundle p E f).locus (E.store (algebraMapOf x)) = {y | along p y = x} := by
  ext y
  change E.store _ = E.store _ ↔ _
  rw [E.injective.eq_iff]
  exact (affineEquiv (R := ℂ) (S := K)).symm.injective.eq_iff

variable (C : Cover X m) (U : Set E.Ambient)

def family : Cech.Family (bundle p E f) U m where
  charts _ i := range (C.chart i).map
  isOpen i := (C.chart i).embedding.isOpen_range.preimage (continuous_snd.comp continuous_subtype_val)
  covers _ _ x _ := by
    obtain ⟨i,hi⟩ := C.covers (origin x)
    exact ⟨i,(C.chart i).image.symm ▸ hi⟩

theorem locus_iff (i : Cech.Index m) (s : E.Ambient) (x : Point X) :
    x ∈ (family p E f C U).locus i s ↔
      slot p E x = s ∧ origin x ∈ C.sectionAt (names i) ∧ (relative i → x ∈ range (along f)) := by
  refine and_congr_right (fun _ => ?_)
  rw [C.mem_section]
  simp only [mem_names,Cech.Family.vertex,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
  change ((relative i → x ∈ range (along f)) ∧
    (∀ a, a.succ ∈ Cech.setAt i → x ∈ range (C.chart a).map)) ↔ _
  simp only [Chart.image,mem_preimage]
  exact and_comm
end SharpPeriods.Schemes
