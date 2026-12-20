module

public import PeriodKashiwaraGlue.Lefschetz

@[expose] public section

/-!
# Uniqueness from strict support and the relative monodromy axiom
-/

noncomputable section

namespace SharpPeriods.KashiwaraGlue

open Set Function Module
open scoped Classical
set_option autoImplicit false

variable {R V E : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup E] [Module R E]


variable {f : V →ₗ[R] E} {g : E →ₗ[R] V} {W M : Flag R V} {P L : Flag R E}
  (h : Data f g W M P) (s : Support f g W L) (t : Relative (f.comp g) L P)
include h s t

theorem to_glue (k : ℤ) : L k≤glue f g W P k := by
  obtain ⟨a,w⟩ := t.weights.first
  induction k using Int.inductionOn' (b := a) with
  | zero => rw [w];exact bot_le
  | pred j q _ => exact ((t.weights.mono (by omega : j-1≤a)).trans_eq w).trans bot_le
  | succ j _ ih =>
    refine (s.spans _).trans (sup_le le_sup_left ?_)
    rintro v ⟨u,b⟩
    have e : ((f.comp g)^1) v∈L (j+1-1) ⊔ P (j+1-2*↑(1:ℕ)) := by
      rw [pow_one,add_sub_cancel_right]
      apply Submodule.mem_sup_left
      apply s.can j
      rwa [show j+1-2=j-1 by omega] at b
    have y := t.reflect (j+1) 1 (j+1) (by omega) u e
    rw [add_sub_cancel_right] at y
    obtain ⟨x,hx,z,hz,rfl⟩ := Submodule.mem_sup.mp y
    refine Submodule.add_mem _ (h.bounded.mono (by omega) (ih hx)) (Data.central _ hz ?_)
    have r := s.var (j+1) u
    have l := s.var (j+1) (t.weights.mono (by omega : j≤j+1) hx)
    rw [map_add] at r
    simpa using (W _).sub_mem r l

theorem from_glue (k : ℤ) : glue f g W P k≤L k := by
  refine sup_le (Submodule.map_le_iff_le_comap.mpr (s.can k)) ?_
  rintro v ⟨p,q⟩
  by_contra e
  have ell (j) (u : v∈L j) : k<j := by
    by_contra! w
    exact e (t.weights.mono w u)
  obtain ⟨b,r⟩ := t.weights.last
  obtain ⟨j,u,m⟩ := Int.exists_least_of_bdd (P := fun i => v∈L i)
    ⟨k,fun _ x => (ell _ x).le⟩ ⟨b,by simp [r]⟩
  have a := ell j u
  obtain ⟨x,hx,y⟩ := t.reach j 1 k (by omega) ⟨u,p⟩
  rw [pow_one,LinearMap.comp_apply] at y
  have w : g (f (g x))∈W (j-2) := by
    have d := s.var (j-1) y
    rw [map_sub,show j-1-1=j-2 by omega] at d
    simpa using (W _).add_mem d (h.nearby.weights.mono (by omega : k-1≤j-2) q)
  have r := s.direct j ⟨⟨g x,s.var j hx.1,rfl⟩,w⟩
  have z : v∈L (j-1) := by simpa using (L _).sub_mem r y
  have := m _ z
  omega

theorem unique : L=glue f g W P :=
  funext fun k => le_antisymm (to_glue h s t k) (from_glue h s t k)


end SharpPeriods.KashiwaraGlue
