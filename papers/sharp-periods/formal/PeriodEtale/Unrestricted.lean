module

public import PeriodEtale.Extend
public import PeriodEtale.Transport
public import PeriodEtale.Evaluate
public import PeriodEtale.Dense

@[expose] public section

/-!
# Removing the exceptional algebraic locus from the principal graph theorem
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Etale

open scoped BigOperators

open Set Filter SharpLN.LN Boxes AlgebraicChart Descent Volumes Cycles Stokes.Description

open scoped Topology Classical
open Converse (Def)
variable {n a k r v : ℕ} {A : Affine n a} {Y : LocalCoeffs n a r} {P : CPoly n}
  {B G W : Set (RealSpace (Descent.size k n a))}
  {Q : Fin v → Fin r → Fraction (n+a)} {f : RealSpace k → Space v}

theorem Mesh.cover {m : ℕ} {S T : Set (RealSpace m)} (M : Mesh S T) :
    S = ⋃ L, M.side L :=
  Subset.antisymm (fun x hx => mem_iUnion.mpr ⟨M.index ⟨x,hx⟩,hx,rfl⟩)
    (iUnion_subset M.side_sub)

/-- The auxiliary dense locus need not meet the actual parameter cut. -/
theorem across (h : Descent.Regular A Y) (hG : GraphsOn A Y P)
    (hb : B ⊆ base A k) (hg : G ⊆ good A P k) (hs : G ⊆ B) (hd : B ⊆ closure G)
    (hB : Described (· ∈ B)) (hdG : Described (· ∈ G))
    (hW : Described (· ∈ W)) (hi : W ⊆ B) (hv : Single A Y W Q f) :
    Def Leaves (Descent.graph W f) := by
  obtain ⟨T⟩ := mesh hB hdG
  have he : W = ⋃ L, W ∩ T.side L := by rw [← inter_iUnion,← T.cover,inter_eq_left.mpr hi]
  refine graphs_union he (fun L => ?_)
  let S := W ∩ T.side L
  have hS : Described (· ∈ S) := hW.both (T.signs L)
  obtain ⟨U⟩ := mesh hS hS
  refine graphs_union U.cover (fun M => ?_)
  rcases (U.side M).eq_empty_or_nonempty with hz | ⟨x,hx⟩
  · rw [hz,show Descent.graph (∅ : Set (RealSpace (Descent.size k n a))) f = ∅ by
      ext; simp [Descent.graph,Cycles.mapGraph]]
    exact definable_empty
  have hx' := U.side_sub M hx
  obtain ⟨c,hc⟩ := endpoint h ((T.side_sub L).trans hb) hv hx'.1
  obtain ⟨w,hw,ha,hw'⟩ := extend h hG hb hg hs hd T L hx'.2 c
  exact evaluate (U.signs M) ((U.side_sub M).trans inter_subset_right) hw'
    (fun y hy => hc w hw ha y (U.joined hx hy))

theorem unrestricted (h : Descent.Regular A Y) (hs : Described (· ∈ base A 0))
    (hp : PrincipalGraphs A Y) : GraphsOn A Y 1 := by
  obtain ⟨P,hP,hG⟩ := hp
  intro k v W Q f hW hi _ hv
  have hb := base_test (k := k) A hs
  exact across h hG Subset.rfl Subset.rfl (fun _ hz => hz.1) (dense A hP) hb (good_test A P hb) hW hi hv

end SharpPeriods.Etale
