module

public import Speissegger.COne.Closure
public import Speissegger.COne.Lifts

@[expose] public section

/-!
# Keeping a connected candidate on the same regular trajectory

Near a given candidate the slope is bounded. A local finite
graph cover consists of isolated pieces and tangent branches.
A branch approaching the candidate joins it inside the original
candidate set, even if its chosen auxiliary witnesses escape.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
open DulacOmin.Tangency (SameLeaf)

namespace Speissegger.COne

set_option autoImplicit false

variable {L : Set Atom} {V : Plane → Plane} {S : Set Plane} {x y : Plane}

theorem Lifts.near (D : Lifts L V S) (ht : Tests L) (hV : DefMap L univ V)
    (hS : Definable L S) (hc : ContinuousOn V S) (hn : ∀ z ∈ S, (V z).1 ≠ 0)
    (hx : x ∈ S) : ∀ᶠ y in 𝓝[S] x, SameLeaf V S x y := by
  classical
  let C := ‖ratio V x‖₊ + 1
  let U := {z ∈ S | |ratio V z| < (C : ℝ)}
  have hu : Definable L U := by
    have hr : DefMap L univ (ratio V) := Recovery.totalQuotient_definable hV.snd hV.fst
    have hd : Definable L {z : Plane | -(C : ℝ) < ratio V z ∧ ratio V z < (C : ℝ)} :=
      ((DefMap.const (-(C : ℝ))).less hr).inter (hr.less (DefMap.const (C : ℝ)))
    have he : Definable L {z : Plane | |ratio V z| < (C : ℝ)} := by simpa only [abs_lt] using hd
    exact hS.inter he
  have hn' : U ∈ 𝓝[S] x := by
    have hp : |ratio V x| < (C : ℝ) := by simp [C,Real.norm_eq_abs]
    exact inter_mem self_mem_nhdsWithin (((ratio_cont hc hn x hx).abs).eventually (Iio_mem_nhds hp))
  let W := {p : ℝ × Plane | p.2 ∈ U}
  let X := fun p : ℝ × Plane => V p.2
  have hw : Definable L W := DefMap.var.snd.test hu
  have hv : DefMap L univ X := DefMap.var.snd.map hV
  have hf (p : ℝ × ℝ) : (sliceAt (heights W) p).Finite :=
    (D.vertical_finite ht hS hn p.2).subset (fun _ h => h.1)
  obtain ⟨E⟩ := bands ht hv hw hf
  let A := fun i => E.arc i 0
  have hsub (i) : A i ⊆ U := E.subset i 0
  have hlim (i) (hx' : x ∈ closure (A i)) (y) (hy : y ∈ A i) : SameLeaf V S x y := by
    let f := fun t => E.F i (0,t)
    let I := sliceAt (E.U i) 0
    have hsm : Shape V f I := E.shape i 0
    have hmem (t) (h : t ∈ I) : path f t ∈ U := hsub i (mem_image_of_mem _ h)
    have hsing (h : I.Subsingleton) : SameLeaf V S x y := by
      have hA : (A i).Subsingleton := h.image _
      exact .inl (hA (hA.finite.isClosed.closure_subset hx') hy)
    rcases hsm with h | ⟨hd,htr | htan⟩
    · exact hsing h
    · have hd' : DefMap L univ f := ((DefMap.const (0:ℝ)).pair DefMap.var).map (E.defValue i)
      exact hsing (D.transverse_subsingleton ht hd' (slice_definable (E.defDomain i) 0)
        (fun t h => (hmem t h).1) hd htr)
    have hder t (h : t ∈ I) : HasDerivAt f (ratio V (path f t)) t :=
      derivative_of_tangent (hd.diff t h) (hn _ (hmem t h).1) (htan t h)
    have hbound t (h : t ∈ I) : ‖ratio V (path f t)‖₊ ≤ C := by
      apply NNReal.coe_le_coe.mp
      simpa only [coe_nnnorm,Real.norm_eq_abs] using (hmem t h).2.le
    exact graph_closure_leaf hd.interval hc hn (fun t h => (hmem t h).1) hder hbound
      ⟨hx,hx'⟩ ⟨(hsub i hy).1,subset_closure hy⟩
  have hnear (i) : ∀ᶠ y in 𝓝 x, y ∈ A i → SameLeaf V S x y := by
    by_cases hx' : x ∈ closure (A i)
    · exact .of_forall (hlim i hx')
    filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hx'] with y hy h
    exact (hy (subset_closure h)).elim
  filter_upwards [hn',(eventually_all.mpr hnear).filter_mono nhdsWithin_le_nhds] with y hy h
  change y ∈ sliceAt W 0 at hy
  rw [E.union] at hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy
  exact h i hi

theorem Lifts.component (D : Lifts L V S) (ht : Tests L) (hV : DefMap L univ V)
    (hS : Definable L S) (ha : Regular V) (hn : ∀ z ∈ S, (V z).1 ≠ 0)
    (hxy : y ∈ connectedComponentIn S x) : SameLeaf V S x y := by
  let Q := connectedComponentIn S x
  have hsub : Q ⊆ S := connectedComponentIn_subset _ _
  have hx : x ∈ Q := by
    by_cases hx : x ∈ S
    · exact mem_connectedComponentIn hx
    rw [connectedComponentIn_eq_empty hx] at hxy
    exact hxy.elim
  have : PreconnectedSpace Q :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  let f : Q → Prop := fun q => SameLeaf V S x q
  have hloc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro q
    have hk : Tendsto (fun v : Q => (v : Plane)) (𝓝 q) (𝓝[S] q.val) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨continuous_subtype_val.continuousAt, .of_forall fun v => hsub v.property⟩
    filter_upwards [hk.eventually (D.near ht hV hS (ha.continuousOn hn) hn (hsub q.property))] with v hv'
    exact propext ⟨fun h => trans_on h hv'.symm (ha.regularOn hn),fun h => trans_on h hv' (ha.regularOn hn)⟩
  exact (hloc.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hxy⟩).mp (.inl rfl)

end Speissegger.COne
