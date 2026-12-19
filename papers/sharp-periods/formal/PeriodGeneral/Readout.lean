module

public import PeriodCartan.Theorem
public import PeriodEtale.Unrestricted

@[expose] public section

/-!
# Descent of transport through auxiliary coordinates
-/

namespace SharpPeriods.General

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Arithmetic and geometric systems on an entire étale patch
-/

section Locus

open SharpLN.LN Boxes AlgebraicChart Descent Volumes Cycles Stokes.Description
open Converse (Def)

variable {n a k r v : ℕ} (A : Affine n a) (Y : LocalCoeffs n a r)

def Semialgebraic := Described (· ∈ Etale.base A 0)

/-- The equations have arithmetic origin in a finite extension
of the function field of the parameters. -/
structure Admissible : Prop where
  signs : Semialgebraic A
  system : Intrinsic A Y

variable {A Y} (h : Admissible A Y)

theorem of_gauss (hs : Semialgebraic A) (ht : Gauss.Geometric A Y) : Admissible A Y :=
  ⟨hs,ht.intrinsic⟩

theorem of_cartan (hs : Semialgebraic A) (ht : Cartan.Geometric A Y) : Admissible A Y :=
  ⟨hs,ht.intrinsic⟩

include h in
theorem Admissible.unrestricted : GraphsOn A Y 1 :=
  Etale.unrestricted h.system.open_graph.1 h.signs h.system.open_graph.2

include h in
theorem Admissible.graph {W : Set (RealSpace (Descent.size k n a))} {Q : Fin v → Fin r → Fraction (n+a)}
    {f : RealSpace k → Space v} (hw : Described (· ∈ W)) (hm : MapsTo Grid.join W A.part)
    (hf : Single A Y W Q f) : Def Leaves (Descent.graph W f) :=
  h.unrestricted k v W Q f hw hm (fun _ _ => by simp) hf

end Locus

/-!
## Arbitrary definable readouts of transported classes
-/

section Endpoint

open SharpLN.LN Boxes AlgebraicChart Descent Volumes Cycles Stokes.Description Continuation
open Converse (Def)

variable {n a k r v : ℕ} {A : Affine n a} {Y : LocalCoeffs n a r}
  {S W : Set (RealSpace (Descent.size k n a))}
  {T : Set (RealSpace ((Descent.size k n a+v)+(r+r)))} {V : RealSpace k → RealSpace v → Prop}

theorem endpoint (h : Descent.Regular A Y) (hS : S ⊆ Etale.base A k) (hs : Continued A Y W T V)
    {x : RealSpace (Descent.size k n a)} (hx : x ∈ W) :
    ∃ c, ∀ w : RealSpace (Descent.size k n a) → Space r, w x = c →
      (Etale.system h).Along (Etale.proj A hS) (fun t => w t.val) →
      ∀ y, JoinedIn (W ∩ S) x y → Value T (fun z => V (initial z)) y (w y) := by
  obtain ⟨c,hc⟩ := hs x hx
  refine ⟨c,fun w hw ha y ⟨γ,hγ⟩ => ?_⟩
  obtain ⟨z,hz,h0,h1⟩ := hc y γ (fun t => (hγ t).1)
  let g : unitInterval → S := fun t => ⟨γ t,(hγ t).2⟩
  have hg : Continuous g := γ.continuous.subtype_mk _
  have hp := (Etale.proj_cont A hS).comp hg
  have he : (fun t => w (γ t)) = z := Etale.Atlas.Along.unique hp (ha.comp hg)
    ((Etale.along_iff h hp).mpr hz) 0 (by simpa only [Function.comp_apply,g,Path.source] using hw.trans h0.symm)
  rw [← he] at h1
  simpa only [Path.target] using h1

theorem evaluate (hs : Described (· ∈ S)) (hi : S ⊆ W) (ht : Def Leaves T)
    {w : RealSpace (Descent.size k n a) → Space r} (hw : Def Leaves (Cycles.mapGraph W (Grid.split ∘ w)))
    (he : ∀ y ∈ S, Value T (fun z => V (initial z)) y (w y)) :
    Def Leaves (outputs S (fun z => V (initial z))) := by
  let m := Descent.size k n a
  let x : RealSpace ((m+v)+(r+r)) → RealSpace m := initial ∘ initial
  have hx : Copy x := (Copy.left m v).comp (Copy.left (m+v) (r+r))
  let u := fun z => Fin.append (x z) (suffix z : RealSpace (r+r))
  have hu : Copy u := hx.append (Copy.right _ _)
  let R := x ⁻¹' S ∩ u ⁻¹' Cycles.mapGraph W (Grid.split ∘ w) ∩ T
  have hR : Def Leaves R := ((Def.copy (Def.signs Leaves hs.choose_spec) hx).inter (Def.copy hw hu)).inter ht
  rw [show outputs S (fun z => V (initial z)) = {z | ∃ y, Fin.append z y ∈ R} by
    ext z
    have hp (hz : initial z ∈ S) :
        Fin.append z (Grid.split (w (initial z))) ∈ T ↔ V (initial (initial z)) (suffix z) := by
      simpa only [Bundle.read,append_split] using he _ hz (suffix z)
    simp only [outputs,mem_ofPred_eq,R,mem_inter_iff,mem_preimage,u,x,Function.comp_apply,
      initial_append,suffix_append,mem_mapGraph]
    exact ⟨fun ⟨hz,he⟩ => ⟨_,⟨hz,hi hz,rfl⟩,(hp hz).mpr he⟩,fun ⟨_,⟨hz,_,hv⟩,hh⟩ => ⟨hz,(hp hz).mp (hv ▸ hh)⟩⟩]
  exact Def.exists_append hR

end Endpoint

/-!
## Descent of transport through auxiliary coordinates
-/

section Outputs

open SharpLN.LN Boxes AlgebraicChart Descent Volumes Cycles Stokes.Description Continuation
open Converse (Def)
open scoped Classical

theorem outputs_union {ι : Type} [Finite ι] {m l : ℕ} {W : Set (RealSpace m)}
    {V : RealSpace m → RealSpace l → Prop} {R : ι → Set (RealSpace m)} (he : W = ⋃ i, R i)
    (hf : ∀ i, Def Leaves (outputs (R i) V)) : Def Leaves (outputs W V) := by
  rw [show outputs W V = ⋃ i, outputs (R i) V by
    ext z; simp only [outputs,mem_ofPred_eq,he,mem_iUnion,exists_and_right]]
  exact definable_iUnion_of_finite hf

variable {n a k r v : ℕ} {A : Affine n a} {Y : LocalCoeffs n a r}
  {W : Set (RealSpace (Descent.size k n a))}
  {E : Set (RealSpace ((Descent.size k n a+v)+(r+r)))} {V : RealSpace k → RealSpace v → Prop}

theorem continued (h : Descent.Regular A Y) (hg : GraphsOn A Y 1)
    (hw : Described (· ∈ W)) (hm : MapsTo Grid.join W A.part) (he : Def Leaves E) (hv : Continued A Y W E V) :
    Def Leaves (outputs W (fun x => V (initial x))) := by
  have hb : W ⊆ Etale.base A k := hm
  have hp : W ⊆ Etale.good A 1 k := fun _ hx => ⟨hb hx,by simp⟩
  obtain ⟨T⟩ := Etale.mesh hw hw
  refine outputs_union T.cover fun L => ?_
  obtain ⟨U⟩ := Etale.mesh (T.signs L) (T.signs L)
  refine outputs_union U.cover fun M => ?_
  rcases (U.side M).eq_empty_or_nonempty with hz | ⟨x,hx⟩
  · rw [hz,show outputs (∅ : Set (RealSpace (Descent.size k n a))) (fun z => V (initial z)) = ∅ by
      ext; simp [outputs]]
    exact definable_empty
  have hL := U.side_sub M hx
  obtain ⟨c,hc⟩ := endpoint h ((T.side_sub L).trans hb) hv (T.side_sub L hL)
  obtain ⟨w,ha,hc',hw'⟩ := Etale.extend h hg hb hp Subset.rfl subset_closure T L hL c
  refine evaluate (U.signs M) (U.side_sub M) he hw' fun y hy => hc w ha hc' y ?_
  rw [inter_eq_right.mpr (T.side_sub L)]
  exact U.joined hx hy

theorem Admissible.continued (h : Admissible A Y)
    (hw : Described (· ∈ W)) (hm : MapsTo Grid.join W A.part) (he : Def Leaves E) (hv : Continued A Y W E V) :
    Def Leaves (outputs W (fun x => V (initial x))) :=
  General.continued h.system.open_graph.1 h.unrestricted hw hm he hv

theorem Admissible.project (h : Admissible A Y)
    (hw : Described (· ∈ W)) (hm : MapsTo Grid.join W A.part) (he : Def Leaves E) (hv : Continued A Y W E V) :
    Def Leaves (outputs (initial '' W) V) :=
  outputs_image _ W (Copy.left ..) (h.continued hw hm he hv)

end Outputs

end
end SharpPeriods.General
