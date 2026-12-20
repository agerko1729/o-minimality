module

public import PeriodPureLocal
public import PeriodRelativeBettiImage.Small

@[expose] public section

/-! # Extension of a degree-one cocycle from simplices subordinate to any open cover -/

noncomputable section
open Set CategoryTheory Filter
open scoped Classical Topology
namespace SharpPeriods.PureGerms
open Cycles.Chains Cycles.Transport PureCup PureDisk PureLocal
variable {X Y:TopCat.{0}} {I:Type} {U:Set X} {f g:Raw X 1} {a b:X→ℂ}

abbrev Cover (X:TopCat.{0}) (I:Type):=RelativeBetti.Image.Covering I (∅:Set X)
variable (B:Cover X I)

theorem inside {n:ℕ}{σ:Simp X n}(h:σ∈B.small n):∃i,σ∈within (B.opens i) n:=
  h.resolve_right (fun t=>t (.single 0))

theorem null_bridge (c:Chain X 0):bridge X 0 c=0:=by
  have h:bridge X 0=0:=by
    apply ext_atoms
    intro σ
    simp [bridge,connecting]
  rw [h,LinearMap.zero_apply]

def Closed (B:Cover X I) (f:Raw X 1):=∀σ∈B.small 2,diff f σ=0

variable (h:Closed B f)
include h

theorem vanishes {c:Chain X 2} (hc:c∈supports (B.small 2)):extend f (boundary X 1 c)=0:=by
  change ((extend f).comp (boundary X 1)) c=(0:Chain X 2→ₗ[ℂ]ℂ) c
  rw [←d_eval]
  apply supported_ext _ hc
  intro σ u
  rw [extend_atom,h σ u,LinearMap.zero_apply]

theorem stable {c:Chain X 1} (hc:c∈supports (B.small 1)) (k:ℕ):extend f (repeated X 1 k c)=extend f c:=by
  induction k with
  | zero=>rw [repeated_zero]
  | succ k ih=>
    have e:=vanishes B h (B.action_small (connecting 1) (B.repeated_small hc k))
    change extend f (boundary X 1 (bridge X 1 (repeated X 1 k c)))=0 at e
    rw [bridge_boundary,null_bridge,sub_zero,map_sub,sub_eq_zero,ih] at e
    rw [repeated_succ,e]

theorem complete : ∃u:Raw X 1,diff u=0 ∧ ∀σ∈B.small 1,u σ=f σ:=by
  let S:=supports (B.small 1)
  let p:=(residue (∅:Set X) 1).comp S.subtype
  let F:=(extend f).comp S.subtype
  have t:p.ker≤F.ker:=by
    rintro ⟨w,hw⟩ e
    obtain ⟨b,rfl⟩:=(Cochains.bounds_iff w).mp e
    change extend f (boundary X 1 b)=0
    obtain ⟨k,hk⟩:=(B.small_chain b).exists
    rw [←stable B h hw k,←boundary_repeated]
    exact vanishes B h hk
  obtain ⟨v,hv⟩:=Cochains.factor _ _ t
  let l:=v.comp (residue (∅:Set X) 1)
  let u:Raw X 1:=fun σ=>l (atom σ)
  have e:extend u=l:=ext_atoms (fun σ=>extend_atom u σ)
  refine ⟨u,funext fun σ=>?_,fun σ k=>?_⟩
  · rw [←extend_atom (diff u),d_eval,e]
    change v (residue ∅ 1 (boundary X 1 (atom σ)))=0
    rw [residue_boundary,map_zero]
  · exact (DFunLike.congr_fun hv ⟨atom σ,supported_atom k⟩).trans (extend_atom _ _)

end SharpPeriods.PureGerms
