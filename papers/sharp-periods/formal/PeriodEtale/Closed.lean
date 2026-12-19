module

public import PeriodConverse.Logic
public import PeriodGeometry.Dense

@[expose] public section

/-!
# Extending a definable graph relatively along a dense set
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Etale

open scoped BigOperators

open Set Filter SharpLN SharpLN.LN Boxes Cycles Converse Volumes

variable {n m : ℕ} {S W : Set (RealSpace n)} {f : RealSpace n → RealSpace m}

theorem map_closure (hf : ContinuousOn f W) (hs : S ⊆ W) (hd : W ⊆ closure S) :
    mapGraph W f = closure (mapGraph S f) ∩ initial ⁻¹' W := by
  have hi : Continuous (initial : RealSpace (n+m) → RealSpace n) :=
    continuous_pi fun _ => continuous_apply _
  have hj : Continuous (suffix : RealSpace (n+m) → RealSpace m) :=
    continuous_pi fun _ => continuous_apply _
  let g : RealSpace n → RealSpace (n+m) := fun x => Fin.append x (f x)
  have hg : ContinuousOn g W :=
    (SharpLN.Presentation.continuous_join.comp_continuousOn (continuousOn_id.prodMk hf))
  have hmap : MapsTo g S (mapGraph S f) := fun _ hx => mem_mapGraph.mpr ⟨hx,rfl⟩
  ext z
  constructor
  · rintro ⟨hx,he⟩
    refine ⟨?_,hx⟩
    have hh := ((hg _ hx).mono hs).mem_closure (hd hx) hmap
    simpa only [g,← he,append_split] using hh
  · rintro ⟨hz,hw⟩
    have hc : ContinuousWithinAt (fun u => suffix u - f (initial u)) (mapGraph S f) z :=
      hj.continuousWithinAt.sub ((hf _ hw).comp hi.continuousWithinAt (fun _ hu => hs hu.1))
    exact ⟨hw,sub_eq_zero.mp (hc.eq_const_of_mem_closure hz (fun _ hu => sub_eq_zero.mpr hu.2))⟩

theorem definable_dense (hf : ContinuousOn f W) (hs : S ⊆ W) (hd : W ⊆ closure S)
    (hW : Def Leaves W) (hg : Def Leaves (mapGraph S f)) : Def Leaves (mapGraph W f) := by
  obtain ⟨F,D,h⟩ := (Language.definable_iff _).mp hg
  rw [map_closure hf hs hd]
  exact (Language.definable_of_cost (closure_cost h)).inter (Def.copy hW (Copy.left n m))

end SharpPeriods.Etale
