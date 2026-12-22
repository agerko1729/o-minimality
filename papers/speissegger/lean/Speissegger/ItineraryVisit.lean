module

public import DulacOmin.ReturnDefinable

@[expose] public section

/-!
# A piece of an excursion through an open set

The two ends of a larger trajectory are outside the open set. Every subarc
whose open part lies inside it extends in both directions to the frontier.
We transfer injectivity and the single-crossing property to the subarc.
This lets us apply the depth bound with *its own* allowed interior.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns

namespace Speissegger.Itinerary

set_option autoImplicit false

variable {X : Plane → Plane} {D H : Set Plane} {γ : ℝ → Plane}
  {u v s t T : ℝ}

theorem extend_visit (h : Segment X univ γ 0 T) (hD : IsOpen D)
    (hx : γ 0 ∉ D) (hy : γ T ∉ D) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (hi : MapsTo γ (Ioo s t) D) :
    ∃ u v, 0 ≤ u ∧ u ≤ s ∧ t ≤ v ∧ v ≤ T ∧
      γ u ∈ frontier D ∧ γ v ∈ frontier D ∧ Segment X D γ u v := by
  have hc : ContinuousOn γ (Icc 0 T) :=
    fun r hr => (h.deriv r hr).continuousAt.continuousWithinAt
  let M := Icc 0 T ∩ γ ⁻¹' Dᶜ
  have hm : IsCompact M := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc hD.isClosed_compl) inter_subset_left
  obtain ⟨u,⟨hu,hus⟩,hmax⟩ := (hm.inter_right isClosed_Iic).exists_isGreatest
    (show (M ∩ Iic s).Nonempty from ⟨0,⟨⟨le_rfl,h.lt.le⟩,hx⟩,hs⟩)
  obtain ⟨v,⟨hv,htv⟩,hmin⟩ := (hm.inter_right isClosed_Ici).exists_isLeast
    (show (M ∩ Ici t).Nonempty from ⟨T,⟨⟨h.lt.le,le_rfl⟩,hy⟩,ht⟩)
  have huv := (lt_of_le_of_lt hus hst).trans_le htv
  have hj : Icc u v ⊆ Icc 0 T := Icc_subset_Icc hu.1.1 hv.1.2
  have hin : MapsTo γ (Ioo u v) D := by
    intro r hr
    by_contra ho
    have hout : r ∈ M := ⟨hj (Ioo_subset_Icc_self hr),ho⟩
    rcases le_or_gt r s with hl | hl
    · exact hr.1.not_ge (hmax ⟨hout,hl⟩)
    rcases le_or_gt t r with hh | hh
    · exact hr.2.not_ge (hmin ⟨hout,hh⟩)
    exact ho (hi ⟨hl,hh⟩)
  have hcl (r) (hr : r ∈ Icc u v) : γ r ∈ closure D := by
    have hz : r ∈ closure (Ioo u v) := by rwa [closure_Ioo huv.ne]
    exact (h.deriv r (hj hr)).continuousAt.continuousWithinAt.mem_closure hz hin
  exact ⟨u,v,hu.1.1,hus,htv,hv.1.2,
    ⟨hcl _ (left_mem_Icc.mpr huv.le),fun h' => hu.2 (interior_subset h')⟩,
    ⟨hcl _ (right_mem_Icc.mpr huv.le),fun h' => hv.2 (interior_subset h')⟩,
    huv,fun _ hr => h.deriv _ (hj hr),fun _ hr => h.regular _ (hj hr),hin⟩

theorem shift (h : Segment X H γ u v) :
    Segment X H (fun r => γ (r+u)) 0 (v-u) := by
  have hcc {r} (hr : r ∈ Icc 0 (v-u)) : r+u ∈ Icc u v :=
    ⟨by linarith [hr.1],by linarith [hr.2]⟩
  exact ⟨sub_pos.mpr h.lt,
    fun r hr => (h.deriv _ (hcc hr)).comp_add_const r u,
    fun _ hr => h.regular _ (hcc hr),
    fun _ hr => h.inside _ ⟨by linarith [hr.1],by linarith [hr.2]⟩⟩

theorem visit_crossings (h : Segment X univ γ 0 T) (ha : ∀ p, AnalyticAt ℝ X p)
    (hD : IsOpen D) (hc : IsPreconnected (frontier D))
    (hx : γ 0 ∉ D) (hy : γ T ∉ D) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (hi : MapsTo γ (Ioo s t) D) :
    let f := fun r => γ (r+s)
    InjOn f (Ioo 0 (t-s)) ∧
      ∀ S, Geometry.TransversePiece X S → Disjoint S (frontier D) →
        (f '' Ioo 0 (t-s) ∩ S).Subsingleton := by
  obtain ⟨u,v,_,hus,htv,_,hu,hv,hseg⟩ := extend_visit h hD hx hy hs hst ht hi
  let g := fun r => γ (r+u)
  have hseg' : Segment X D g 0 (v-u) := shift hseg
  have h₀ : g 0 ∈ frontier D := by simpa [g] using hu
  have h₁ : g (v-u) ∈ frontier D := by simpa [g] using hv
  have hd : Disjoint D (frontier D) :=
    Set.disjoint_left.mpr fun _ hz hw => hw.2 (hD.interior_eq.symm ▸ hz)
  have htime {r} (hr : r ∈ Ioo 0 (t-s)) : r+s-u ∈ Ioo 0 (v-u) :=
    ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have he (r) : g (r+s-u) = γ (r+s) := by simp [g]
  constructor
  · intro r hr q hq heq
    have hh := hseg'.inj_open ha h₀ hd (htime hr) (htime hq)
      ((he r).trans (heq.trans (he q).symm))
    linarith
  intro S htr hd'
  apply (hseg'.single ha hc h₀ h₁ hd htr hd').anti
  rintro _ ⟨⟨r,hr,rfl⟩,hm⟩
  exact ⟨⟨r+s-u,htime hr,he r⟩,hm⟩

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {L : Set Atom} {d : ℕ}

/-- Uniform depth in the original allowed interior. Only the enclosing
domain must vary definably. Either end of the piece may be on the frontier. -/
theorem visit_depth (hb : PlanarBound L) (hp : PolynomialFamily d V)
    (hv : DefMap L univ V) {U : Set (A × Plane)} (hU : Definable L U) :
    ∃ n, ∀ (a : A) (γ : ℝ → Plane) (T s t : ℝ) (H : Set Plane),
      let X := fun p => V (a,p)
      let D := sliceAt U a
      Segment X univ γ 0 T → IsOpen D → IsPreconnected (frontier D) →
      γ 0 ∉ D → γ T ∉ D → 0 ≤ s → t ≤ T → Segment X H γ s t → H ⊆ D →
      Chain X H n (γ s) (γ t) := by
  let W := {z : A × Plane | z.2 ∈ closure (sliceAt U z.1)} ∩ Uᶜ
  have hW : Definable L W := hU.slice_closure.inter hU.compl
  obtain ⟨n,hn⟩ := depth_of_crossings hb hp hv hW
  refine ⟨n,fun a γ T s t H h ho hc hx hy hs ht hseg hsub => ?_⟩
  have he : sliceAt W a = frontier (sliceAt U a) := by
    rw [frontier,ho.interior_eq]
    rfl
  have hd : Disjoint H (sliceAt W a) :=
    Set.disjoint_left.mpr fun _ hz hw => hw.2 (hsub hz)
  obtain ⟨hi,hcross⟩ := visit_crossings h (fun p => hp.analytic a p (mem_univ _))
    ho hc hx hy hs hseg.lt ht (fun _ hr => hsub (hseg.inside _ hr))
  have hk := hn a H hd _ _ (shift hseg) hi
    (fun S htr hd' _ => hcross S htr (he ▸ hd'))
  simpa using hk 0 (t-s) le_rfl (sub_pos.mpr hseg.lt) le_rfl

end Speissegger.Itinerary
