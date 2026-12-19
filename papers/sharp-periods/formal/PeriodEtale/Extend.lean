module

public import PeriodEtale.Contract
public import PeriodEtale.Sheets
public import PeriodEtale.Principal
public import PeriodEtale.Closed

@[expose] public section

/-!
# Definable horizontal sections on the exceptional faces
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Etale

open scoped BigOperators

open Set Filter SharpLN.LN Boxes AlgebraicChart Descent Volumes Cycles Stokes.Description

open scoped Topology Classical
variable {n a k r : ℕ} {A : Affine n a} {Y : LocalCoeffs n a r} {P : CPoly n}
  {B G : Set (RealSpace (Descent.size k n a))}

/-- Starting on the boundary, transport in the union with a larger
simplex. Definability on that larger simplex passes to the boundary
by relative closure. -/
theorem extend (h : Descent.Regular A Y) (hG : GraphsOn A Y P)
    (hb : B ⊆ base A k) (hg : G ⊆ good A P k) (hs : G ⊆ B) (hd : B ⊆ closure G)
    (T : Mesh B G) (L : T.Label) {x : RealSpace (Descent.size k n a)} (hx : x ∈ T.side L)
    (c : Space r) :
    ∃ v : RealSpace (Descent.size k n a) → Space r, v x = c ∧
      (system h).Along (proj A ((T.side_sub L).trans hb)) (fun z => v z.val) ∧
      Converse.Def Leaves (Cycles.mapGraph (T.side L) (Grid.split ∘ v)) := by
  let x₀ : B := ⟨x,T.side_sub L hx⟩
  obtain ⟨y,hy,hl⟩ := T.larger (x := x₀) hs (hd x₀.prop)
  have hl' : L ⊆ T.index y := (T.side_iff (x := x₀)).mp hx ▸ hl
  let M := T.index y
  let R := T.region L M
  let z : R := ⟨x,.inl hx⟩
  let p := proj A ((T.region_sub L M).trans hb)
  have hp : Continuous p := proj_cont A _
  obtain ⟨F,ha,hb',hc⟩ := T.contraction L M z hx hl'
  let H := (⟨proj A hb,proj_cont A hb⟩ : C(B,A.part)).comp F
  obtain ⟨w,hw,he⟩ := (system h).extend (p := p) z c H (fun t => congrArg (proj A hb) (ha t))
    (fun t => congrArg (proj A hb) (hb' t)) (fun t => congrArg (proj A hb) (hc t))
  let v := fun x => if h' : x ∈ R then w ⟨x,h'⟩ else 0
  have hv (u : R) : v u.val = w u := by simp only [v,dite_eq_left u.prop]; rfl
  have hw' : (system h).Along p (fun u => v u.val) := by rwa [funext hv]
  have hc' : ContinuousOn (Grid.split ∘ v) R := continuousOn_iff_continuous_domRestrict.mpr
    (split_cont.comp (continuous_along h hp hw'))
  let i := fun u : T.side L => (⟨u.val,.inl u.prop⟩ : R)
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  refine ⟨v,(hv z).trans he,hw'.comp hi,?_⟩
  have h₁ := Converse.Def.signs Leaves (T.signs L).choose_spec
  have h₂ := Converse.Def.signs Leaves (T.signs M).choose_spec
  have hM : Converse.Def Leaves (Cycles.mapGraph (T.side M) (Grid.split ∘ v)) :=
    principal_vector hG (T.signs M) (W := R) subset_union_right ((T.side_good hy).trans hg)
      ((along_iff h hp).mp hw')
  have hR := definable_dense hc' subset_union_right (union_subset (T.side_closure hl') subset_closure)
    (h₁.union h₂) hM
  rw [show Cycles.mapGraph (T.side L) (Grid.split ∘ v) =
    Cycles.mapGraph R (Grid.split ∘ v) ∩ initial ⁻¹' T.side L by
      ext w
      exact ⟨fun h => ⟨⟨.inl h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩]
  exact hR.inter (Converse.Def.copy h₁ (Copy.left _ _))

end SharpPeriods.Etale
