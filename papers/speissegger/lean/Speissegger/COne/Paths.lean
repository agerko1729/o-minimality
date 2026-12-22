module

public import Speissegger.COne.Towers
public import Speissegger.Recovery.SphereStereo

@[expose] public section

/-!
# A definable curve omits some point of the sphere

Continuity and boundedness are unnecessary. In a planar
chart each curve parameter has at most one abscissa.
There are only finitely many abscissas with infinite fibres.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16.Interior.Bridge DulacOmin
open Speissegger.Sphere

namespace Speissegger.COne.Spherical

set_option autoImplicit false

variable {L : Set Atom} {D : Set ℝ} {γ : ℝ → Space}

theorem misses_point (h : Tests L) (hγ : DefMap L D γ) : ∃ p ∈ globe, p ∉ γ '' D := by
  let S := {w : ℝ × Plane | ∃ y : ℝ, w.2.2 ∈ D ∧ γ w.2.2 = embed (w.2.1,y)}
  have hd : Definable L S := by
    let p := DefMap.var (T := L) (X := (ℝ × Plane) × ℝ)
    exact ((p.fst.snd.snd.pair (embed_definable (p.fst.snd.fst.pair p.snd))).test hγ.graph).ex
  have hi : interior (sliceAt S 0) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,t⟩ hw
    have hs := (show ContinuousAt (fun z : ℝ => (z,t)) x from
      continuousAt_id.prodMk continuousAt_const).tendsto.eventually (mem_interior_iff_mem_nhds.mp hw)
    obtain ⟨a,b,hx,ht⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
    obtain ⟨z,hz,hz'⟩ := exists_between hx.2
    obtain ⟨u,_,hu⟩ := ht hx
    obtain ⟨v,_,hv⟩ := ht ⟨hx.1.trans hz,hz'⟩
    have he : (x,u) = (z,v) := by
      rw [← project_embed (x,u),← project_embed (z,v),← hu,← hv]
    exact hz.ne (congrArg Prod.fst he)
  have ht := towers_finite h hd 0 hi
  obtain ⟨x,hx⟩ : ∃ x : ℝ, x ∉ sliceAt (towers S) 0 := by
    by_contra! hn
    exact Set.infinite_univ (ht.subset (show univ ⊆ sliceAt (towers S) 0 from fun x _ => hn x))
  let F := sliceAt (heights (ground S)) (0,x)
  have hf : F.Finite := ground_finite h hd _
  by_contra! hn
  have he : univ ⊆ (fun t => (project (γ t)).2) '' F := by
    intro y _
    obtain ⟨t,hm,hγ'⟩ := hn (embed (x,y)) (embed_mem _)
    exact ⟨t,⟨⟨y,hm,hγ'⟩,hx⟩,by simp only [hγ',project_embed]⟩
  exact Set.infinite_univ ((hf.image _).subset he)

end Speissegger.COne.Spherical
