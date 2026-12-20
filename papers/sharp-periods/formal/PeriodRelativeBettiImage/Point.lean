module

public import PeriodRelativeBettiImage.Fixed
public import PeriodRelativeBettiImage.Augmentation

@[expose] public section

/-!
# Cocycles on a contracting pair reduce to relative constants
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory CategoryTheory.Limits TopologicalSpace Cycles.Transport Cycles.Chains HomologicalComplex

variable {X Y : TopCat.{0}} (i : Y ⟶ X) {U : Opens X} (x : U) (K : Adapted (range i) x.val U) (n : ℕ)

theorem fixed_value (v : co (range i) U n) (σ : Simp U n) :
    value (range i) ((fixedMap x K).f n v) σ = value (range i) v (.const _ x) := by
  let f := ContinuousMap.const (↥U) x
  have e := HomologicalComplex.congr_hom (proj_natural C (singularPairs.map (fixed x K))) n
  have hh (c : Chain U n) :
      test (range i) ((fixedMap x K).f n v) c = test (range i) v (mapping f n c) := by
    unfold test rel
    simp only [LinearMap.comp_apply,encode_map]
    exact congrArg v (ConcreteCategory.congr_hom e (encode U n c)).symm
  exact (hh (atom σ)).trans (congrArg (test (range i) v) (mapping_atom f σ))

theorem reduced (v : co (range i) U n) :
    ∃ a : parameters i U, (fixedMap x K).f n v = scal i U n a := by
  let σ : Simp U n := .const _ x
  have h : value (range i) v σ ∈ (scalarAt i U).hom.range := by
    apply (scalar_range i U _).mpr
    intro y hy
    apply vanish
    exact fun _ => show x.val ∈ range i from K.start ⟨i y,hy⟩ ▸ K.relative 0 ⟨i y,hy⟩ (mem_range_self y)
  obtain ⟨a,ha⟩ := h
  exact ⟨a,value_ext _ fun τ => (fixed_value i x K n v τ).trans
    (ha.symm.trans (scal_value i U n a τ).symm)⟩

include K in
theorem exact_at_zero (v : co (range i) U 0) (hv : d (range i) 0 1 v = 0) :
    ∃ a : parameters i U, fill i U 0 a = v := by
  obtain ⟨a,ha⟩ := reduced i x K 0 v
  have he := fixed_exact (fixedMap x K) 0 (fixedHomology x K 0) v hv
  rw [(openChains (range i) U).shape _ _ (by simp)] at he
  obtain ⟨_,hz⟩ := he
  have e : v = (fixedMap x K).f 0 v := sub_eq_zero.mp hz.symm
  exact ⟨a,(e.trans ha).symm⟩

theorem scal_exact (a : parameters i U) (hd : d (range i) (n+1) (n+2) (scal i U (n+1) a) = 0) :
    d (range i) n (n+1) (scal i U n a) = scal i U (n+1) a := by
  refine value_ext _ fun σ => ?_
  have he := d_scal i U (n+1) a (.const _ (σ (.single 0)))
  rw [hd,signs_next (n+2),sub_mul,one_mul] at he
  rw [d_scal,scal_value]
  exact (sub_eq_zero.mp he.symm).symm

include K in
theorem exact_positive (v : co (range i) U (n+1)) (hv : d (range i) (n+1) (n+2) v = 0) :
    v ∈ (d (range i) n (n+1)).hom.range := by
  let f := fixedMap x K
  obtain ⟨a,ha⟩ := reduced i x K (n+1) v
  have he := fixed_exact f (n+1) (fixedHomology x K _) v hv
  rw [show sh.prev (n+1) = n from sh.prev_eq' rfl] at he
  have hd : d (range i) (n+1) (n+2) (scal i U (n+1) a) = 0 := by
    rw [← ha]
    exact (commute f _ _ v).trans ((congrArg (f.f _) hv).trans (map_zero _))
  have hh : f.f (n+1) v ∈ (d (range i) n (n+1)).hom.range :=
    ⟨scal i U n a,(scal_exact i n a hd).trans ha.symm⟩
  exact sub_add_cancel v (f.f (n+1) v) ▸ Submodule.add_mem _ he hh

end SharpPeriods.RelativeBetti.Image
