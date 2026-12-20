module

public import PeriodMixedStrictness.Vanishing

@[expose] public section

/-!
# Base change of induced filtrations by descending induction along the weight flag
-/

noncomputable section

open Set Function Module
open scoped Classical

namespace SharpPeriods.MixedStrictness

open CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison
open scoped AlgebraicGeometry Schemes
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P)
  (L W G H : Part D.M) (x : Schemes.Point S)

def Induces := ∀ U, H.sections U = L.sections U ⊔ (W.sections U ⊓ G.sections U)

def Joint := ∀ v ∈ W.space D.identify x ⊓ G.space D.identify x,
  ∃ (U : Op S) (h : x ∈ Op.locus U), ∃ a ∈ W.sections U ⊓ G.sections U, read D x U h a = v

theorem start (e : ∀ y, W.space D.identify y = ⊤) : Joint D W G x := by
  intro v hv
  obtain ⟨C,_,hc,⟨B⟩,_⟩ := MixedComparison.local_split G (show Schemes.origin x ∈ (⊤ : S.left.Opens) from trivial)
  obtain ⟨a,ha,ea⟩ := sections D x C.U hc G B v hv.2
  refine ⟨C.U,hc,a,⟨(MixedComparison.flag_iff D W _).mpr ?_,ha⟩,ea⟩
  intro y _
  rw [e y]
  exact Submodule.mem_top

variable {D L W G H x} (e : Induces D L W G H) (h : Joint D W G x)
include e h

theorem induced : H.space D.identify x = L.space D.identify x ⊔ (W.space D.identify x ⊓ G.space D.identify x) := by
  apply le_antisymm
  · intro v hv
    obtain ⟨C,hc,⟨B⟩⟩ := Flat.joint D.M H.N x
    obtain ⟨a,ha,rfl⟩ := sections D x C.U hc H B v hv
    rw [e] at ha
    obtain ⟨b,hb,c,hh,rfl⟩ := Submodule.mem_sup.mp ha
    rw [map_add]
    exact Submodule.add_mem_sup (belongs D x C.U hc L hb)
      ⟨belongs D x C.U hc W hh.1,belongs D x C.U hc G hh.2⟩
  refine sup_le (Part.le_space D.identify _ _ (fun U => by rw [e]; exact le_sup_left) x) ?_
  intro v hv
  obtain ⟨U,hu,a,ha,rfl⟩ := h v hv
  apply belongs D x U hu H
  rw [e]
  exact Submodule.mem_sup_right ha

theorem descend (le : L ≤ W) : Joint D L G x := by
  intro v hv
  obtain ⟨U,hu,a,ha,ea⟩ := h v ⟨Part.le_space D.identify _ _ le x hv.1,hv.2⟩
  obtain ⟨K,k,hk,⟨B⟩,_⟩ := MixedComparison.local_split L hu
  obtain ⟨b,hb,eb⟩ := sections D x K.U hk L B v hv.1
  obtain ⟨C,j,hc,⟨E⟩,r,hr⟩ := MixedComparison.local_split H hk
  let t := Stalk.cut D.M (j.trans k) a
  let u := Stalk.cut D.M j b
  have ht : t ∈ W.sections C.U ⊓ G.sections C.U :=
    ⟨cuts D U W (j.trans k) ha.1,cuts D U G (j.trans k) ha.2⟩
  have h' : u ∈ L.sections C.U := cuts D K.U L j hb
  have et : read D x C.U hc t = v := (cut D x U hu (j.trans k) hc a).trans ea
  have eu : read D x C.U hc u = v := (cut D x K.U hk j hc b).trans eb
  have mem : t - u ∈ H.sections C.U := by
    rw [e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right ht) (Submodule.mem_sup_left h')
  obtain ⟨c,he,hd,ez⟩ := vanishing D x H C hc E r hr _ _ (e C.U).le (t-u) mem (by rw [map_sub,et,eu,sub_self])
  refine ⟨C.U,hc,t-c,⟨?_,(G.sections _).sub_mem ht.2 he.2⟩,by rw [map_sub,et,ez,sub_zero]⟩
  rw [show t - c = (t - u - c) + u by abel]
  exact (L.sections _).add_mem hd h'

end SharpPeriods.MixedStrictness
