module

public import PeriodKashiwaraLimit.Layer

@[expose] public section

/-!
# Eliminating the obstruction to lifting an intersection above the center
-/

noncomputable section

namespace SharpPeriods.KashiwaraLimit

open Set Function DeligneGeometry
open Deligne (Flags)
open scoped Classical
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V]


variable {X : Flags V} {M : ℤ → Submodule ℂ V} {N : Module.End ℂ V}
variable {L U : Submodule ℂ V} {c : ℤ}
namespace Layer
variable (h : Layer X M N L U c)
include h

theorem above (r : ℕ) {k : ℤ} (e : c+r≤k+1) (i : Lifts X M L U (k-2*r)) : Lifts X M L U k := by
  intro s p x hx
  obtain ⟨a,ha,y,hy,ey⟩ := Submodule.mem_sup.mp hx.1
  obtain ⟨b,hb,z,hz,ez⟩ := Submodule.mem_sup.mp hx.2
  let f := N^r
  have fM := (h.move.grade h.large h.small).pow r k hx.2
  have fF := (h.transverse.flags h.large h.small).pow s r p hx.1
  obtain ⟨v,hv,g⟩ := i s (p-r) (f x) ⟨fF,fM⟩
  have t : y-z∈L := by
    have s : y-z=b-a := by rw [← eq_sub_iff_add_eq'] at ey ez;rw [ey,ez];abel
    rw [s];exact L.sub_mem hb ha
  have j : v-f z∈L := by
    rw [← ez,map_add] at g
    convert L.sub_mem (stable h.small r hb) g using 1
    abel
  have err : f (y-z)∈X.flag s (p-r) ⊔ restrict M L (k-2*r) := by
    rw [map_sub]
    exact Submodule.mem_sup.mpr
      ⟨f y-v,(X.flag s _).sub_mem (h.transverse.pow s r p hy.2) hv.1,
        v-f z,⟨j,(M _).sub_mem hv.2.2 (h.move.pow r k hz.2)⟩,by abel⟩
  obtain ⟨n,hn⟩ := h.last
  have top : y-z∈restrict M L n := ⟨t,by rw [hn];trivial⟩
  have u := preimage h.lower (fun _ _ l => inf_le_inf_left L (h.mono l)) (h.move.restrict h.small)
    h.transverse r s p (h.inj r k e) n top err
  obtain ⟨q,hq,w,hw,ht⟩ := Submodule.mem_sup.mp u
  have eq : z+w=y-q := by rw [← eq_sub_iff_add_eq'] at ht;rw [ht];abel
  refine ⟨z+w,⟨by rw [eq];exact (X.flag s p).sub_mem hy.2 hq,
    U.add_mem hz.1 (h.nested hw.1),(M k).add_mem hz.2 hw.2⟩,?_⟩
  rw [← ez,show b+z-(z+w)=b-w by abel]
  exact L.sub_mem hb hw.1
end Layer


end SharpPeriods.KashiwaraLimit
