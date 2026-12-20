module

public import PeriodPureResidues

@[expose] public section

/-! # Completing local singular cocycles in arbitrary degree -/

noncomputable section
open CategoryTheory Set Filter
open scoped Classical Topology
namespace SharpPeriods.PureHigher
open PureCup PureGerms PureDisk PureSurface PureMeridian Cycles.Chains Cycles.Transport
variable {X Y:TopCat.{0}} {I:Type} {n:ℕ} (B:Cover X I) {f g:Raw X (n+1)}

def Closed (f:Raw X (n+1)):=∀σ∈B.small (n+2),diff f σ=0
variable (h:Closed B f)
include h

theorem vanishes {c:Chain X (n+2)} (hc:c∈supports (B.small (n+2))):extend f (boundary X (n+1) c)=0:=by
  change ((extend f).comp (boundary X (n+1))) c=(0:Chain X (n+2)→ₗ[ℂ]ℂ) c
  rw [←d_eval]
  apply supported_ext _ hc
  intro σ u
  rw [extend_atom,h σ u,LinearMap.zero_apply]

theorem stable {c:Chain X (n+1)} (hc:c∈supports (B.small (n+1))) (e:boundary X n c=0)(k:ℕ):
    extend f (repeated X (n+1) k c)=extend f c:=by
  induction k with
  | zero=>rw [repeated_zero]
  | succ k ih=>
    have t:=vanishes B h (B.action_small (connecting (n+1)) (B.repeated_small hc k))
    change extend f (boundary X (n+1) (bridge X (n+1) (repeated X (n+1) k c)))=0 at t
    rw [bridge_boundary,boundary_repeated,e,map_zero,map_zero,sub_zero,map_sub,sub_eq_zero,ih] at t
    rw [repeated_succ,t]

theorem complete : ∃u:Raw X (n+1),diff u=0 ∧ ∀σ∈B.small (n+1),u σ=f σ:=by
  let S:=supports (B.small (n+1))
  let p:=(residue (∅:Set X) (n+1)).comp S.subtype
  let F:=(extend f).comp S.subtype
  have t:p.ker≤F.ker:=by
    rintro ⟨w,hw⟩ e
    obtain ⟨b,rfl⟩:=(Cochains.bounds_iff w).mp e
    change extend f (boundary X (n+1) b)=0
    obtain ⟨k,hk⟩:=(B.small_chain b).exists
    have r:Represents ∅ (n+1) (boundary X (n+1) b) 0:=(residue_boundary _ _ _).trans (map_zero _).symm
    rw [←stable B h hw (Cochains.empty_zero (boundary_relative ∅ n r)) k,←boundary_repeated]
    exact vanishes B h hk
  obtain ⟨v,hv⟩:=Cochains.factor _ _ t
  let l:=v.comp (residue (∅:Set X) (n+1))
  let u:Raw X (n+1):=fun σ=>l (atom σ)
  have e:extend u=l:=ext_atoms (fun σ=>extend_atom u σ)
  refine ⟨u,funext fun σ=>?_,fun σ k=>?_⟩
  · rw [←extend_atom (diff u),d_eval,e]
    change v (residue (∅:Set X) (n+1) (boundary X (n+1) (atom σ)))=0
    rw [residue_boundary,map_zero]
  · exact (DFunLike.congr_fun hv ⟨atom σ,supported_atom k⟩).trans (extend_atom _ _)

end SharpPeriods.PureHigher
end

noncomputable section
open CategoryTheory Set Filter
open scoped Classical Topology
namespace SharpPeriods.PureHigher
open PureCup PureGerms PureDisk PureSurface PureMeridian Cycles.Chains Cycles.Transport
variable {X Y:TopCat.{0}} {I:Type} {n:ℕ} (B:Cover X I) {f g:Raw X (n+1)}

theorem stable_all (h:diff f=0) (c:Chain X (n+1)) (r:boundary X n c=0) (k:ℕ):
    extend f (repeated X (n+1) k c)=extend f c:=by
  let C:Cover X Unit:=⟨fun _=>univ,fun _=>isOpen_univ,fun _=>⟨(),mem_univ _⟩⟩
  exact stable C (fun _ _=>by rw [h];rfl) (fun _ _=>Or.inl ⟨(),fun _=>mem_univ _⟩) r k

theorem same (h:diff f=0)(s:diff g=0)(e:∀σ∈B.small (n+1),f σ=g σ)
    {v:V X (n+1)}(r:Reads g v):Reads f v:=by
  intro c y t
  have j:=Cochains.empty_zero (boundary_relative ∅ n t)
  obtain ⟨i,hi⟩:=(B.small_chain c).exists
  rw [←r _ _ t,←stable_all h c j i,←stable_all s c j i]
  apply supported_ext _ hi
  intro σ m
  rw [extend_atom,extend_atom,e _ m]

def In (U:Set X)(f:Raw X n):=∀σ∈within U (n+1),diff f σ=0
def EqIn (U:Set X)(f g:Raw X n):=∀σ∈within U n,f σ=g σ
def Exact (U:Set X)(f:Raw X (n+1)):=∃g:Raw X n,EqIn U (diff g) f

variable {U:Set X}
theorem In.iff {q:Raw X n}:In U q ↔diff (raw U q)=0:=
  ⟨fun h=>funext fun σ=>h ((i U).comp σ) fun j=>(σ j).prop,fun h σ t=>congrFun h (lift σ t)⟩

theorem eq_iff {q r:Raw X n}: EqIn U q r ↔raw U q=raw U r:=
  ⟨fun h=>funext fun σ=>h ((i U).comp σ) fun j=>(σ j).prop,fun h σ t=>congrFun h (lift σ t)⟩

theorem EqIn.diff {q r:Raw X n}(e:EqIn U q r):EqIn U (diff q) (diff r):=by
  intro σ k
  apply Finset.sum_congr rfl
  intro j _;rw [e _ (face_in k j)]

theorem derivative (q:Raw X n):diff (diff q)=0:=((exact_iff _).mpr ⟨q,rfl⟩).closed
theorem sub (q r:Raw X n):diff (q-r)=diff q-diff r:=by
  funext σ;simp only [diff,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem exact_reads :Exact U f ↔ Reads (raw U f) 0:=by
  rw [exact_iff]
  constructor
  · rintro ⟨g,k⟩;exact ⟨raw U g,eq_iff.mp k⟩
  rintro ⟨g,k⟩;exact ⟨up g,eq_iff.mpr (show diff (raw U (up g))=raw U f by rw [raw_up,k])⟩

end SharpPeriods.PureHigher
