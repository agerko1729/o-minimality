module

public import PeriodMonodromyDegree.Restriction

@[expose] public section

/-!
# Relative monodromy descends to the quotient by a strict Lefschetz subspace
-/

noncomputable section

namespace SharpPeriods.MonodromyDegree

open Set Function Module
open KashiwaraGlue (Flag Bounded)
open KashiwaraNumbers (dim jump dimension)
open scoped BigOperators Classical
set_option autoImplicit false
variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
variable {M W : Flag ℂ V} {A B C D : Submodule ℂ V}
open FiltrationDegree (rank weight delta degree Ends mono equality)
open KashiwaraGlue (Relative stable_power move_power represent by_sub)
variable (W M : Flag ℂ V) (A : Submodule ℂ V)
variable {W M A} {N : End ℂ V} (h : Relative N W M) (q : MapsTo N A A)
local notation "X" => layer W M A
local notation "μ" => mixedRank W M A


variable (f : V →ₗ[ℂ] E) {U : End ℂ E} (e : Surjective f) (t : ∀ x,f (N x)=U (f x))
  (s : Exact N W M f.ker)
omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ E] in
theorem maps_sum {x : V} (p : x∈C⊔D) : f x∈C.map f⊔D.map f := by
  rw [←Submodule.map_sup];exact ⟨x,p,rfl⟩

include h s
omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ E] in
theorem kernel_lift (i k : ℤ) {x : V} (v : x∈W i⊓M k) (j : f x∈(W (i-1)).map f⊔(M (k-1)).map f) :
    ∃ y∈f.ker⊓(W i⊓M k),x-y∈W (i-1)⊔M (k-1) := by
  obtain ⟨a,ha,b,hb,p⟩ := Submodule.mem_sup.mp j
  have g : W (i-1)≤W i := h.weights.mono (by omega)
  have l : M (k-1)≤M k := h.relative.mono (by omega)
  have a' : a∈(M k).map f := by
    rw [←add_sub_cancel_right a b,p]
    exact Submodule.sub_mem _ ⟨x,v.2,rfl⟩ (Submodule.map_mono l hb)
  have b' : b∈(W i).map f := by
    rw [←add_sub_cancel_left a b,p]
    exact Submodule.sub_mem _ ⟨x,v.1,rfl⟩ (Submodule.map_mono g ha)
  obtain ⟨u,hu,wu⟩ := (s.compatible.map f h.relative (i-1) k).ge ⟨ha,a'⟩
  obtain ⟨z,hz,wz⟩ := (s.compatible.map f h.relative i (k-1)).ge ⟨b',hb⟩
  refine ⟨x-(u+z),⟨?_,(W i⊓M k).sub_mem v (Submodule.add_mem _ ⟨g hu.1,hu.2⟩ ⟨hz.1,l hz.2⟩)⟩,?_⟩
  · change f (x-(u+z))=0
    rw [map_sub,map_add,wu,wz,p,sub_self]
  rw [sub_sub_cancel]
  exact Submodule.add_mem_sup hu.1 hz.2

include e t
omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ E] in
theorem quotient : Relative U (fun k => (W k).map f) (fun k => (M k).map f) := by
  refine ⟨bounded_map f e h.weights,bounded_map f e h.relative,fun k _ ⟨x,hx,z⟩ => ?_,
    fun k _ ⟨x,hx,z⟩ => ?_,fun i r x hx p => ?_,fun i r y hy => ?_⟩
  · exact ⟨_,h.stable k hx,by rw [t,z]⟩
  · exact ⟨_,h.move k hx,by rw [t,z]⟩
  · obtain ⟨a,ha,rfl⟩ := (s.compatible.map f h.relative _ _).ge hx
    have m : (N^r) a∈W i⊓M (i-r) := by
      rw [show i-(r:ℤ)=i+r-2*r by omega]
      exact ⟨stable_power (h.stable _) _ ha.1,move_power h.move _ ha.2⟩
    rw [←powers f t] at p
    obtain ⟨u,hu,j⟩ := kernel_lift h f s _ _ m p
    obtain ⟨b,hb,v⟩ := s.reach i r u hu
    let L := W (i-1)⊔M (i-r-1)
    have p' : (N^r) (a-b)∈L := by
      rw [map_sub,←sub_sub_sub_cancel_right ((N^r) a) ((N^r) b) u]
      have u' : (f.ker⊓W (i-1))⊔(f.ker⊓M (i-r-1))≤L := sup_le_sup inf_le_right inf_le_right
      exact L.sub_mem j (u' v)
    have w := maps_sum f (h.injective i r (a-b) (Submodule.sub_mem _ ha hb.2) p')
    rwa [map_sub,LinearMap.mem_ker.mp hb.1,sub_zero] at w
  obtain ⟨v,hv,rfl⟩ := (s.compatible.map f h.relative _ _).ge hy
  obtain ⟨x,hx,g⟩ := h.surjective i r v hv
  exact ⟨_,⟨⟨x,hx.1,rfl⟩,⟨x,hx.2,rfl⟩⟩,by rw [←powers f t,←map_sub];exact maps_sum f g⟩


end SharpPeriods.MonodromyDegree
