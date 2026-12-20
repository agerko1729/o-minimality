module

public import PeriodTransverseBetti.Coordinates

@[expose] public section

/-!
# The preimage of a polydisc under the normal exponential
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## The logarithmic cover and its deck transformations
-/

section n0log

open scoped Classical Topology
variable {X : Type} [TopologicalSpace X] (g : X → ℂ)
abbrev logSpace := {z : X × ℂ // Complex.exp z.2 = g z.1}
def projection : C(logSpace g,X) := ⟨fun z => z.val.1,continuous_fst.comp continuous_subtype_val⟩
def number : C(logSpace g,ℂ) := ⟨fun z => z.val.2,continuous_snd.comp continuous_subtype_val⟩

def shift (a : ℂ) (ha : Complex.exp a=1) : C(logSpace g,logSpace g) where
  toFun z := ⟨(projection g z,number g z+a),(Complex.exp_add _ _).trans ((congrArg (Complex.exp (number g z) * ·) ha).trans ((mul_one _).trans z.2))⟩
  continuous_toFun := ((projection g).continuous.prodMk ((number g).continuous.add continuous_const)).subtype_mk _

def deck (a : ℂ) (ha : Complex.exp a=1) : logSpace g ≃ₜ logSpace g where
  toFun := shift g a ha
  invFun := shift g (-a) (by rw [Complex.exp_neg,ha,inv_one])
  left_inv z := by apply Subtype.ext; exact Prod.ext rfl (add_neg_cancel_right (number g z) a)
  right_inv z := by apply Subtype.ext; exact Prod.ext rfl (neg_add_cancel_right (number g z) a)
  continuous_toFun := (shift g a ha).continuous
  continuous_invFun := (shift g _ _).continuous

theorem deck_preserves (a : ℂ) (ha : Complex.exp a=1) (z : logSpace g) :
    projection g (deck g a ha z) = projection g z := rfl

structure Disc (x : X) where
  n : ℕ
  i : Fin n
  e : OpenPartialHomeomorph X (Space n)
  inside : x∈e.source
  first : ∀ y∈e.source, e y i = g y
  zero : e x i = 0
  r : ℝ
  pos : 0 < r
  valid : ball (e x) r ⊆ e.target

namespace Disc
variable {g} {x : X} (D : Disc g x)
def U := D.e.source ∩ (D.e ⁻¹' ball (D.e x) D.r)
theorem isOpen : IsOpen D.U := D.e.isOpen_inter_preimage isOpen_ball
theorem center : x∈D.U := ⟨D.inside,mem_ball_self D.pos⟩

def chart : D.U ≃ₜ ↥(ball (D.e x) D.r) where
  toFun y := ⟨D.e y.val,y.2.2⟩
  invFun z := ⟨D.e.symm z.val,D.e.map_target (D.valid z.2),show D.e (D.e.symm z.val)∈ball (D.e x) D.r from by
    rw [D.e.right_inv (D.valid z.2)];exact z.2⟩
  left_inv y := Subtype.ext (D.e.left_inv y.2.1)
  right_inv z := Subtype.ext (D.e.right_inv (D.valid z.2))
  continuous_toFun := (continuous_iff_continuousAt.mpr fun y : D.U =>
    (D.e.continuousAt y.2.1).comp continuous_subtype_val.continuousAt).subtype_mk _
  continuous_invFun := (continuous_iff_continuousAt.mpr fun z : ↥(ball (D.e x) D.r) =>
    (D.e.continuousAt_symm (D.valid z.2)).comp continuous_subtype_val.continuousAt).subtype_mk _

theorem cofinal (h : RegularAt g x) (h₀ : g x=0) {W : Set X} (hW : W∈𝓝 x) : ∃D : Disc g x,D.U⊆W := by
  obtain ⟨n,i,e,hx,he⟩ := h
  have ht := e.map_source hx
  have ha : e.symm ⁻¹' W∈𝓝 (e x) := (e.continuousAt_symm ht) (by rwa [e.left_inv hx])
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds ht) ha)
  let D : Disc g x := ⟨n,i,e,hx,he,(he _ hx).trans h₀,r,hr,fun _ h => (hb h).1⟩
  exact ⟨D,fun y hy => (e.left_inv hy.1) ▸ (show e.symm (e y)∈W from (hb hy.2).2)⟩
end Disc

end n0log

/-!
## The preimage of a polydisc under the normal exponential
-/

section n0half

open scoped Classical Topology
variable {X : Type} [TopologicalSpace X] {g : X → ℂ} {x : X}
namespace Disc
variable (D : Disc g x)
def cover := projection g ⁻¹' D.U
def expo (v : Space D.n) : Space D.n := update v D.i (Complex.exp (v D.i))
def half := D.expo ⁻¹' ball (D.e x) D.r

theorem mem_iff (v : Space D.n) : v∈D.half ↔ (v D.i).re < Real.log D.r ∧
    ∀j,j≠D.i → v j∈ball (D.e x j) D.r := by
  change dist (D.expo v) (D.e x) < D.r ↔ _
  rw [dist_pi_lt_iff D.pos]
  have e : dist (D.expo v D.i) (D.e x D.i) < D.r ↔ (v D.i).re < Real.log D.r := by
    rw [expo,update_self,D.zero,dist_zero_right,Complex.norm_exp,Real.lt_log_iff_exp_lt D.pos]
  constructor
  · intro h
    exact ⟨e.mp (h _),fun j hj => by simpa [expo,hj] using h j⟩
  rintro ⟨h,h'⟩ j
  by_cases hj : j=D.i
  · rw [hj];exact e.mpr h
  simpa [expo,hj] using h' j hj

theorem inhabited : D.half.Nonempty := by
  let z := update (D.e x) D.i (↑(Real.log D.r-1) : ℂ)
  refine ⟨z,(D.mem_iff _).mpr ⟨?_,fun j hj => ?_⟩⟩
  · simp only [z,update_self,Complex.ofReal_re,sub_lt_self_iff];exact zero_lt_one
  simpa [z,hj] using (mem_ball_self (x := D.e x j) D.pos)

theorem convex : Convex ℝ D.half := by
  intro z hz w hw a b ha hb he
  rw [D.mem_iff] at hz hw ⊢
  exact ⟨(convex_halfSpace_lt Complex.reLm.isLinear (Real.log D.r)) hz.1 hw.1 ha hb he,
    fun j hj => convex_ball _ _ (hz.2 j hj) (hw.2 j hj) ha hb he⟩

theorem continuous_expo : Continuous D.expo :=
  (continuous_update D.i).comp (continuous_id.prodMk (Complex.continuous_exp.comp (continuous_apply D.i)))

def point : C(D.cover,D.U) := ⟨fun z => ⟨projection g z.val,z.2⟩,((projection g).continuous.comp continuous_subtype_val).subtype_mk _⟩
def lifted (z : D.cover) : Space D.n := update (D.chart (D.point z)).val D.i (number g z.val)
theorem returns (z : D.cover) : D.expo (D.lifted z) = (D.chart (D.point z)).val := by
  funext j
  by_cases h : j=D.i
  · rw [h,expo,update_self,lifted,update_self]
    exact z.val.prop.trans (D.first _ z.2.1).symm
  simp [expo,lifted,h]
def read (z : D.half) : D.U := D.chart.symm ⟨D.expo z.val,z.2⟩
theorem reading (z : D.half) : Complex.exp (z.val D.i) = g (D.read z).val := by
  rw [←D.first _ (D.read z).2.1]
  change _ = (D.chart (D.read z)).val D.i
  rw [read,D.chart.apply_symm_apply];exact (update_self D.i (Complex.exp (z.val D.i)) z.val).symm
def solve (z : D.half) : D.cover := ⟨⟨((D.read z).val,z.val D.i),D.reading z⟩,(D.read z).prop⟩
def logChart : D.cover ≃ₜ D.half where
  toFun z := ⟨D.lifted z,show D.expo (D.lifted z)∈ball (D.e x) D.r from by rw [D.returns];exact (D.chart (D.point z)).prop⟩
  invFun := D.solve
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change (D.read ⟨D.lifted z,_⟩).val = (D.point z).val
      refine congrArg Subtype.val (D.chart.injective ?_)
      rw [read,D.chart.apply_symm_apply]
      exact Subtype.ext (D.returns z)
    exact update_self D.i (number g z.val) (D.chart (D.point z)).val
  right_inv z := by
    apply Subtype.ext
    change update (D.chart (D.read z)).val D.i (z.val D.i) = z.val
    rw [read,D.chart.apply_symm_apply]
    funext j
    by_cases h : j=D.i <;> simp [expo,h]
  continuous_toFun := ((continuous_update D.i).comp
    ((continuous_subtype_val.comp (D.chart.continuous.comp D.point.continuous)).prodMk
      ((number g).continuous.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := by
    have h : Continuous D.read :=
      D.chart.symm.continuous.comp ((D.continuous_expo.comp continuous_subtype_val).subtype_mk _)
    exact (((continuous_subtype_val.comp h).prodMk ((continuous_apply D.i).comp continuous_subtype_val)).subtype_mk _).subtype_mk _

instance : ContractibleSpace D.U := by
  let _ := (convex_ball (D.e x) D.r).contractibleSpace ⟨D.e x,mem_ball_self D.pos⟩
  exact D.chart.contractibleSpace

instance : ContractibleSpace D.cover := by
  let _ := D.convex.contractibleSpace D.inhabited
  exact D.logChart.contractibleSpace
end Disc

end n0half

end
end SharpPeriods.TransverseBetti
