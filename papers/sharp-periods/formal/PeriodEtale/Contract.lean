module

public import PeriodEtale.Mesh

@[expose] public section

/-!
# One contraction simultaneously reaches the smaller and larger faces
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Etale

open scoped BigOperators

open Set Filter SharpLN.LN Boxes Cycles.Transport.Flags Stokes.Description

open scoped Topology Classical
variable {m : ℕ} {B G : Set (RealSpace m)}

namespace Mesh
variable (T : Mesh B G) (L M : T.Label)

def region := T.side L ∪ T.side M

theorem region_sub : T.region L M ⊆ B := union_subset (T.side_sub _) (T.side_sub _)

def inclusion (u : T.region L M) : B := ⟨u.val,T.region_sub _ _ u.prop⟩
theorem inc_cont : Continuous (T.inclusion L M) := continuous_subtype_val.subtype_mk _

theorem contraction (x : T.region L M) (hx : x.val ∈ T.side L) (h : L ⊆ M) :
    ∃ F : C(unitInterval × ↥(T.region L M),B),
      (∀ y, F (0,y) = T.inclusion L M x) ∧ (∀ y, F (1,y) = T.inclusion L M y) ∧
      ∀ t, F (t,x) = T.inclusion L M x := by
  let a := T.e.symm ∘ T.inclusion L M
  have ha : Continuous a := T.e.symm.continuous.comp (T.inc_cont L M)
  have hi (y : T.region L M) : support (a x).val ⊆ support (a y).val := by
    change T.index (T.inclusion L M x) ⊆ T.index (T.inclusion L M y)
    rw [(T.side_iff (x := T.inclusion L M x)).mp hx]
    rcases y.prop with hy | hy
    · rw [(T.side_iff (x := T.inclusion L M y)).mp hy]
    · rw [(T.side_iff (x := T.inclusion L M y)).mp hy]
      exact h
  let b : unitInterval × ↥(T.region L M) → unionFaces T.D :=
    fun z => ⟨_,mix_faces (hi z.2) z.1⟩
  have hb : Continuous b :=
    (continuous_mix continuous_fst continuous_const ((continuous_subtype_val.comp ha).comp continuous_snd)).subtype_mk _
  refine ⟨⟨T.e ∘ b,T.e.continuous.comp hb⟩,fun y => ?_,fun y => ?_,fun t => ?_⟩
  · change T.e (b (0,y)) = _
    rw [show b (0,y) = a x from Subtype.ext (mix_zero _ _)]
    exact T.e.apply_symm_apply _
  · change T.e (b (1,y)) = _
    rw [show b (1,y) = a y from Subtype.ext (mix_one _ _)]
    exact T.e.apply_symm_apply _
  · change T.e (b (t,x)) = _
    rw [show b (t,x) = a x from Subtype.ext (mix_self _ _)]
    exact T.e.apply_symm_apply _

end Mesh

end SharpPeriods.Etale
