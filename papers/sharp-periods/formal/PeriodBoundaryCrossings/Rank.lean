module

public import PeriodBoundaryCrossings.Contacts

@[expose] public section

/-!
# Specialization of regular flag steps and the rank of their sum
-/

namespace SharpPeriods.BoundaryCrossings

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## Specialization ranks and a single algebraic rank witness
-/

section d25pivot

open SharpPeriods.Lattice
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryFlag (rows act Flags)
open BoundaryDensity (Modules cut)
variable {r:ℕ} {R:Type} [CommRing R] {L:Type} [Field L]
abbrev fiber (f : R →+* L) (P : Modules R r) := BoundaryFlag.span (rows f r) P

theorem row_mem (f : R →+* L) {P : Modules R r} {v : Row R r} (hv : v∈P) :
    rows f r v∈fiber f P := Submodule.subset_span ⟨_,hv,rfl⟩
theorem mono (f : R →+* L) : Monotone (fiber (r:=r) f) :=
  fun _ _ h=>Submodule.span_mono (image_mono h)
theorem add_fiber (f : R →+* L) (P Q : Modules R r) : fiber f (P⊔Q)=fiber f P ⊔ fiber f Q := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (mono f le_sup_left) (mono f le_sup_right))
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (row_mem f ha) (row_mem f hb)


theorem pivot (f : R →+* L) {P : Modules R r} {u : Row R r} (hu : u∈P) {i : Fin r} (hi : f (u i)≠0) :
    Module.finrank L (fiber f P)=Module.finrank L (fiber f (cut P i))+1 := by
  let Q := fiber f (cut P i)
  let v := rows f r u
  have hq : Q ≤ (LinearMap.proj i : Row L r →ₗ[L] L).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,⟨_,hx⟩,rfl⟩
    change f (x i)=0
    rw [show x i=0 from hx,map_zero]
  have hn : v∉Q := fun h=>hi (hq h)
  have he : fiber f P = Q ⊔ L ∙ v := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (mono f inf_le_left)
      (Submodule.span_le.mpr (by rintro _ rfl;exact row_mem f hu)))
    rintro _ ⟨x,hx,rfl⟩
    have ha : u i • x - x i • u ∈ cut P i :=
      ⟨P.sub_mem (P.smul_mem _ hx) (P.smul_mem _ hu),by change u i*x i-x i*u i=0;rw [mul_comm,sub_self]⟩
    have hb := row_mem f ha
    rw [map_sub,(rows f r).map_smulₛₗ,(rows f r).map_smulₛₗ] at hb
    apply ((Q ⊔ L ∙ v).smul_mem_iff hi).mp
    have hh := Submodule.add_mem_sup hb ((L ∙ v).smul_mem (f (x i)) (Submodule.subset_span (mem_singleton _)))
    rwa [sub_add_cancel] at hh
  rw [he]
  exact Submodule.finrank_sup_span_singleton hn


abbrev rank (f:R→+*L) (P:Modules R r) := Module.finrank L (fiber f P)

/-- Any nonzero pivot of a row survives on a principal open. -/
theorem witness (f:R→+*L) (P:Modules R r) :
    ∃a:R,f a≠0 ∧ ∀(H:Type)[Field H](g:R→+*H),g a≠0→ rank f P≤rank g P := by
  generalize he:rank f P=b
  induction b using Nat.strong_induction_on generalizing P with
  | h k ih =>
    by_cases hm:∃x∈P,∃i,f (x i)≠0
    · obtain ⟨v,hv,i,hi⟩ := hm
      have ht : rank f (cut P i)<k := by rw [←he,rank,rank,pivot f hv hi];exact Nat.lt_succ_self _
      obtain ⟨a,ha,hg⟩ := ih _ ht (cut P i) rfl
      refine ⟨a*v i,by rw [map_mul];exact mul_ne_zero ha hi,fun H _ g hn=>?_⟩
      rw [map_mul,mul_ne_zero_iff] at hn
      rw [←he,rank,rank,pivot f hv hi,pivot g hv hn.2]
      exact Nat.succ_le_succ (hg _ _ hn.1)
    push Not at hm
    have hz : fiber f P=⊥ := by
      apply bot_unique
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x,hx,rfl⟩
      exact funext (hm x hx)
    rw [←he,rank,hz,finrank_bot]
    exact ⟨1,by simp,fun _ _ _ _=>Nat.zero_le _⟩

variable [IsDomain R]
abbrev generic (P:Modules R r) := rank (algebraMap R (FractionRing R)) P
theorem maxRank (f:R→+*L) (P:Modules R r) : rank f P ≤ generic P := by
  obtain ⟨a,ha,hg⟩ := witness f P
  exact hg _ _ (IsFractionRing.to_map_eq_zero_iff.not.mpr (fun he=>ha (by rw [he,map_zero])))
theorem open_rank (P:Modules R r) : ∃q:R,q≠0 ∧ ∀(L:Type)[Field L](f:R→+*L),f q≠0→ rank f P=generic P := by
  obtain ⟨a,ha,hg⟩ := witness (algebraMap R (FractionRing R)) P
  exact ⟨a,IsFractionRing.to_map_eq_zero_iff.not.mp ha,fun _ _ f h=>le_antisymm (maxRank f P) (hg _ f h)⟩

end d25pivot

/-!
## Specialization of regular flag steps and the rank of their sum
-/

section d25limit

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz)
open RationalEtale (Pt)
variable {R:Type} [CommRing R] [Algebra ℂ R] {n r:ℕ}

open BoundaryDensity (Modules)
variable [IsDomain R] (P Q:Modules R r) (p:DiscPoint R) (x:Pt R)
def Regular := rank x.toRingHom P=generic P

omit [IsDomain R] in
theorem specialize : fiber (center p).toRingHom P ≤ place.limit (fiber (puncture p).toRingHom P) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨fun i=>p (u i),row_mem _ hu,rfl⟩

theorem agrees (hp:Regular P (center p)) :
    fiber (center p).toRingHom P=place.limit (fiber (puncture p).toRingHom P) := by
  have he := specialize P p
  refine Submodule.eq_of_le_of_finrank_eq he (le_antisymm (Submodule.finrank_mono he) ?_)
  rw [place.rank]
  exact (maxRank _ _).trans hp.ge
theorem same (hp:Regular P (center p)) : rank (puncture p).toRingHom P=generic P :=
  (place.rank _).symm.trans ((congrArg (fun H:Submodule ℂ (Row ℂ r)=>Module.finrank ℂ H) (agrees P p hp)).symm.trans hp)

abbrev joint {L:Type} [Field L] (a:R→+*L) := Module.finrank L ↥(fiber a P⊓fiber a Q)
omit [IsDomain R] [Algebra ℂ R] in
theorem formula {L:Type} [Field L] (a:R→+*L) : rank a (P⊔Q) + joint P Q a=rank a P + rank a Q := by
  rw [rank,add_fiber]
  exact Submodule.finrank_sup_add_finrank_inf_eq _ _
theorem test (hp:Regular P (center p)) (hq:Regular Q (center p)) :
    joint P Q (center p).toRingHom=joint P Q (puncture p).toRingHom ↔
      rank (center p).toRingHom (P⊔Q)=rank (puncture p).toRingHom (P⊔Q) := by
  have ht := formula P Q (center p).toRingHom
  have hu := formula P Q (puncture p).toRingHom
  rw [same _ _ hp,same _ _ hq] at hu
  change rank _ _ = _ at hp hq
  rw [hp,hq] at ht
  omega

theorem all_contacts [Algebra.Smooth ℂ R] (S:System R n r) (m:Fin n→ℕ) (hm:S.Contact x m)
    (hp:Regular P x) (hq:Regular Q x) :
    Regular (P⊔Q) x ↔ ∀p:DiscPoint R,center p=x→S.Order m p→joint P Q x.toRingHom=joint P Q (puncture p).toRingHom := by
  constructor
  · intro ha p hc _
    subst x
    exact (test P Q p hp hq).mpr (ha.trans (same _ _ ha).symm)
  intro hv
  obtain ⟨a,ha,he⟩ := open_rank (P⊔Q)
  obtain ⟨p,hc,ho,hn⟩ := S.avoid x m hm ha
  subst x
  exact ((test P Q p hp hq).mp (hv p rfl ho)).trans
    (he K _ (IsFractionRing.to_map_eq_zero_iff.not.mpr hn))

end d25limit

end
end SharpPeriods.BoundaryCrossings
