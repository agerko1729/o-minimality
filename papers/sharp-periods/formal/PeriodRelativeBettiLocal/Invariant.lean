module

public import PeriodRelativeBettiLocal.Stable
public import PeriodRelativeBettiLocal.Metric
public import PeriodRelativeBettiDescent.Pullback
public import PeriodRelativeBettiGeometric.Stratify

@[expose] public section

/-!
# Actual scheme pairs after algebraic stratification satisfy integral invariance
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Local

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry TopologicalSpace Cycles.Transport
open Schemes (Point along)
open scoped Schemes Topology Geometric

variable {S X Y : Schemes.Space} (p : X ⟶ S) (f : Y ⟶ X) (U : Set (Point S))

def roll : Strata.Pull (along p) (Subtype.val : U → Point S) ≃ₜ (Schemes.points p f).total U where
  toFun z := ⟨(z.1.1.1,z.1.2),z.1.1.2,z.2⟩
  invFun z := ⟨(⟨z.1.1,z.2.1⟩,z.1.2),z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val.fst).prodMk
    continuous_subtype_val.snd).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd).subtype_mk _

variable [LocallyOfFiniteType S.hom]

def tubeIso : pair (Geometric.locus (along p) (Subtype.val : U → Point S) (range (along f))) ≅
    (family p f).tube U := ofHomeomorph (roll p f U) (fun _ => Iff.rfl)

theorem tube_insert (x : Point S) (hx : x ∈ U) :
    (family p f).ins hx = Descent.insertion (along p) (Subtype.val : U → Point S) ⟨x,hx⟩ (range (along f)) ≫
      (tubeIso p f U).hom := by
  apply pair_ext
  ext z
  rfl

variable (h : Geometric.Supports p f univ)

include h in
theorem tube [MetrizableSpace U] [ContractibleSpace U] (x : Point S) (hx : x ∈ U) (k : ℕ) :
    IsIso ((integral k).map ((family p f).insert hx)) := by
  let _ := metrizableSpaceMetric U
  obtain ⟨F⟩ := h U ⟨Subtype.val,continuous_subtype_val⟩ (fun _ => mem_univ _)
  have _ := Descent.preserved (along p) (Subtype.val : U → Point S) ⟨x,hx⟩ (range (along f)) F k
  have _ : IsIso ((integral k).map ((family p f).ins hx)) := by
    have he := ((integral k).congr_map (tube_insert p f U x hx)).trans
      ((integral k).map_comp (Descent.insertion (along p) (Subtype.val : U → Point S) ⟨x,hx⟩ (range (along f)))
        (tubeIso p f U).hom)
    exact he.symm ▸ inferInstanceAs (IsIso ((integral k).map
      (Descent.insertion (along p) (Subtype.val : U → Point S) ⟨x,hx⟩ (range (along f))) ≫
        (integral k).map (tubeIso p f U).hom))
  rw [Family.insert,Functor.map_comp]
  infer_instance

include h in
/-- Algebraic chart products imply homological invariance on the
whole pair, including on the pullback of every continuous path. -/
theorem invariant : Invariant (family p f) where
  tubes x W hW := by
    obtain ⟨U,hx,hu,hm,hc⟩ := metric_basis x W hW
    let _ := hm
    let _ := hc
    exact ⟨U,hx,hu,tube p f U h⟩
  paths γ i k := by
    let _ := interval
    obtain ⟨F⟩ := h unitInterval γ.toContinuousMap (fun _ => mem_univ _)
    exact Descent.preserved (along p) γ i (range (along f)) F k

include h in
theorem stable : Stable (family p f) := (invariant p f h).stable

end SharpPeriods.RelativeBetti.Local
