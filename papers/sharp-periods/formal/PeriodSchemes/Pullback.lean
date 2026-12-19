module

public import PeriodSchemes.Join

@[expose] public section

/-!
# Topological fiber products on complex points
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open scoped AffineRings

variable {X S T : Space} (p : X ⟶ S) (u : T ⟶ S)
  {W : Type} [TopologicalSpace W] (z : W → Point (pull p u))

theorem continuous_pull_iff : Continuous z ↔
    Continuous (along (pr₁ p u) ∘ z) ∧ Continuous (along (pr₂ p u) ∘ z) := by
  constructor
  · exact fun hz => ⟨(continuous_along _).comp hz,(continuous_along _).comp hz⟩
  rintro ⟨hx,hy⟩
  refine continuous_iff_continuousAt.mpr (fun w => ?_)
  let x := along (pr₁ p u) ∘ z
  let y := along (pr₂ p u) ∘ z
  let M := Chart.above (origin (along p (x w)))
  have hm : along p (x w) ∈ range M.map := M.image.superset (Chart.above_mem _)
  have hn : along u (y w) ∈ range M.map := (square_apply p u (z w)) ▸ hm
  obtain ⟨U,hu,g,hg⟩ := near p M _ hm
  obtain ⟨V,hv,h,hh⟩ := near u M _ hn
  let J := x ⁻¹' range U.map ∩ y ⁻¹' range V.map
  have ho : IsOpen J := (U.embedding.isOpen_range.preimage hx).inter (V.embedding.isOpen_range.preimage hy)
  have hw : w ∈ J := ⟨hu,hv⟩
  obtain ⟨a,ha⟩ := U.reads (fun i : J => x i.val) (hx.comp continuous_subtype_val) (fun i => i.2.1)
  obtain ⟨b,hb⟩ := V.reads (fun i : J => y i.val) (hy.comp continuous_subtype_val) (fun i => i.2.2)
  exact (continuousOn_iff_continuous_domRestrict.mpr
    (continuous_fixed p u (J.domRestrict z) U V M g h hg hh a b ha hb)).continuousAt (ho.mem_nhds hw)

abbrev matching := {v : Point X × Point T // along p v.1 = along u v.2}

/-- The complex-point functor preserves fiber products with
their topology, without separatedness or finite-type assumptions. -/
def pullHomeo : Point (pull p u) ≃ₜ matching p u where
  toFun v := ⟨(along (pr₁ p u) v,along (pr₂ p u) v),square_apply p u v⟩
  invFun v := join p u v.val.1 v.val.2 v.2
  left_inv x := pull_ext p u (join_fst _ _ _ _ _) (join_snd _ _ _ _ _)
  right_inv x := Subtype.ext (Prod.ext (join_fst _ _ _ _ _) (join_snd _ _ _ _ _))
  continuous_toFun := ((continuous_along _).prodMk (continuous_along _)).subtype_mk _
  continuous_invFun := by
    apply (continuous_pull_iff _ _ _).mpr
    let w : matching p u → Point (pull p u) := fun v => join p u v.val.1 v.val.2 v.2
    have h : along (pr₁ p u) ∘ w = Prod.fst ∘ Subtype.val := funext (fun _ => join_fst _ _ _ _ _)
    have k : along (pr₂ p u) ∘ w = Prod.snd ∘ Subtype.val := funext (fun _ => join_snd _ _ _ _ _)
    exact ⟨h.symm ▸ continuous_fst.comp continuous_subtype_val,k.symm ▸ continuous_snd.comp continuous_subtype_val⟩
end SharpPeriods.Schemes
