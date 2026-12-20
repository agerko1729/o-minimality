module

public import PeriodBoundaryRegular.Theorem
public import PeriodBoundarySpaces.Theorem

@[expose] public section

/-!
# Submodules at a meromorphic point and at nearby complex points
-/

namespace SharpPeriods.BoundaryDensity

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundarySpaces

set_option autoImplicit false

noncomputable section

/-!
## Rank stability when all algebraic relations are preserved
-/

section d7rank

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l : ℕ}
variable {s m n : ℕ}
open BoundaryFlag (rows act Flags)
open BoundaryRegular (Converges)
variable {R : Type} [CommRing R]
abbrev Modules (R : Type) [CommRing R] (r : ℕ) := Submodule R (Row R r)
abbrev fiber (f : R →+* K) (P : Modules R r) := BoundaryFlag.span (rows f r) P

theorem row_mem (f : R →+* K) {P : Modules R r} {v : Row R r} (hv : v∈P) :
    rows f r v∈fiber f P := Submodule.subset_span ⟨_,hv,rfl⟩
theorem mono (f : R →+* K) : Monotone (fiber (r:=r) f) :=
  fun _ _ h=>Submodule.span_mono (image_mono h)
theorem add_fiber (f : R →+* K) (P Q : Modules R r) : fiber f (P⊔Q)=fiber f P ⊔ fiber f Q := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (mono f le_sup_left) (mono f le_sup_right))
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (row_mem f ha) (row_mem f hb)

def cut (P : Modules R r) (i : Fin r) := P ⊓ (LinearMap.proj i : Row R r →ₗ[R] R).ker

theorem pivot (f : R →+* K) {P : Modules R r} {u : Row R r} (hu : u∈P) {i : Fin r} (hi : f (u i)≠0) :
    Module.finrank K (fiber f P)=Module.finrank K (fiber f (cut P i))+1 := by
  let Q := fiber f (cut P i)
  let v := rows f r u
  have hq : Q ≤ (LinearMap.proj i : Row K r →ₗ[K] K).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,⟨_,hx⟩,rfl⟩
    change f (x i)=0
    rw [show x i=0 from hx,map_zero]
  have hn : v∉Q := fun h=>hi (hq h)
  have he : fiber f P = Q ⊔ K ∙ v := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (mono f inf_le_left)
      (Submodule.span_le.mpr (by rintro _ rfl;exact row_mem f hu)))
    rintro _ ⟨x,hx,rfl⟩
    have ha : u i • x - x i • u ∈ cut P i :=
      ⟨P.sub_mem (P.smul_mem _ hx) (P.smul_mem _ hu),by change u i*x i-x i*u i=0;rw [mul_comm,sub_self]⟩
    have hb := row_mem f ha
    rw [map_sub,(rows f r).map_smulₛₗ,(rows f r).map_smulₛₗ] at hb
    apply ((Q ⊔ K ∙ v).smul_mem_iff hi).mp
    have hh := Submodule.add_mem_sup hb ((K ∙ v).smul_mem (f (x i)) (Submodule.subset_span (mem_singleton _)))
    rwa [sub_add_cancel] at hh
  rw [he]
  exact Submodule.finrank_sup_span_singleton hn

structure Approximates (f : R →+* K) (g : ℕ→(R →+* K)) : Prop where
  approaches : ∀x,Converges (fun k=>g k x) (f x)
  relations : ∀k x,f x=0 → g k x=0

namespace Approximates
variable {f : R →+* K} {g : ℕ→(R →+* K)} (h : Approximates f g)
include h
theorem rank (P : Modules R r) : ∀ᶠk in atTop,Module.finrank K (fiber (g k) P)=Module.finrank K (fiber f P) := by
  generalize he : Module.finrank K (fiber f P)=a
  induction a using Nat.strong_induction_on generalizing P with
  | h a ih =>
    by_cases hm : ∃x∈P,∃i,f (x i)≠0
    · obtain ⟨x,hx,i,hi⟩ := hm
      have hp := pivot f hx hi
      have ha : Module.finrank K (fiber f (cut P i)) < a := by rw [←he,hp];exact Nat.lt_succ_self _
      filter_upwards [(h.approaches (x i)).ne hi,ih _ ha (cut P i) rfl] with k hk hi
      rw [pivot _ hx hk,hi,←hp,he]
    push Not at hm
    have hz (q : R →+* K) (hq : ∀x,f x=0 → q x=0) : fiber q P=⊥ := by
      apply bot_unique
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x,hx,rfl⟩
      exact funext fun i=>hq _ (hm x hx i)
    exact .of_forall fun k=>by rw [←he,hz (g k) (h.relations k),hz f fun _ p=>p]
end Approximates

end d7rank

/-!
## Submodules at a meromorphic point and at nearby complex points
-/

section d7ev

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l : ℕ}
variable {s m n : ℕ}
open BoundaryFlag (rows act Flags)
open BoundaryRegular (Converges)
variable {R : Type} [CommRing R]
abbrev values (f : R →+* ℂ) (P : Modules R r) := BoundaryFlag.span (rows f r) P
theorem realizes [Algebra ℂ R] (G : RelativeBetti.DiscMonodromy.Germ R)
    (P : Modules R r) (h : P.FG) :
    Realizes (fiber G.germ.toRingHom P) (fun z=>values (G.point z).toRingHom P) := by
  obtain ⟨S,hS⟩ := h
  let x : S→Row R r := Subtype.val
  have he : Submodule.span R (range x)=P := by rw [show range x=(S : Set _) from Subtype.range_val,hS]
  rw [←he]
  exact ⟨S,inferInstance,_,_,fun i j=>G.germ_rep (x i j),span_maps _ _,.of_forall fun _=>span_maps _ _⟩

theorem change (f : R →+* K) (p : BoundaryPull.Change) (P : Modules R r) :
    fiber (p.field.toRingHom.comp f) P=p.space (fiber f P) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact BoundaryFlag.maps_row _ _ (row_mem f hx)
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  have hh : fiber f P ≤ (fiber (p.field.toRingHom.comp f) P).comap (rows p.field.toRingHom r) :=
    Submodule.span_le.mpr (by rintro _ ⟨v,hv,rfl⟩;exact row_mem _ hv)
  exact hh hx

theorem apply_limit {x : O} {u : ℕ→K} (h : Converges u (inc x)) :
    ∀ᶠk in atTop,∃v:O,inc v=u k ∧ place.residue v=place.residue x := by
  filter_upwards [h 1] with k hk
  obtain ⟨a,ha⟩ := hk
  refine ⟨X*a+x,?_,by rw [map_add,map_mul,show place.residue X=0 from rfl,zero_mul,zero_add]⟩
  rw [pow_one] at ha
  rw [map_add,map_mul]
  exact (sub_eq_iff_eq_add.mp ha).symm

namespace Approximates
variable {f : R →+* K} {g : ℕ→(R →+* K)} (h : Approximates f g) (P : Modules R r)
include h
theorem lifts {x : Row K r} (hx : x∈fiber f P) :
    ∃y : ℕ→Row K r,(∀k,y k∈fiber (g k) P) ∧ ∀i,Converges (fun k=>y k i) (x i) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,hv,rfl⟩ := hx
    exact ⟨_,fun k=>row_mem (g k) hv,fun i=>h.approaches (v i)⟩
  | zero => exact ⟨_,fun k=>(fiber (g k) P).zero_mem,fun _=>Converges.const 0⟩
  | add x y _ _ hx hy =>
    obtain ⟨x,hx,px⟩ := hx
    obtain ⟨y,hy,py⟩ := hy
    exact ⟨_,fun k=>(fiber (g k) P).add_mem (hx k) (hy k),fun i=>(px i).add (py i)⟩
  | smul a x _ hx =>
    obtain ⟨x,hx,px⟩ := hx
    exact ⟨_,fun k=>(fiber (g k) P).smul_mem a (hx k),fun i=>(Converges.const a).mul (px i)⟩

variable {U : Sq K r} (hu : IsUnit U)

theorem belongs {x : Row ℂ r} (hx : x∈place.limit (act (right U hu) (fiber f P))) :
    ∀ᶠk in atTop,x∈place.limit (act (right U hu) (fiber (g k) P)) := by
  obtain ⟨v,⟨t,ht,he⟩,rfl⟩ := hx
  obtain ⟨y,hy,hc⟩ := h.lifts P ht
  have ha (j) : Converges (fun k=>(y k ᵥ* U) j) (inc (v j)) := by
    rw [←show (t ᵥ* U) j=inc (v j) from congrFun he j]
    exact Converges.sum Finset.univ fun i=>(hc i).mul (Converges.const (U i j))
  filter_upwards [eventually_all.mpr fun j=>apply_limit (ha j)] with k hk
  choose w hw hw' using hk
  exact ⟨w,⟨y k,hy k,(funext hw).symm⟩,funext hw'⟩

theorem central : ∀ᶠk in atTop,place.limit (act (right U hu) (fiber (g k) P)) =
    place.limit (act (right U hu) (fiber f P)) := by
  let Q := place.limit (act (right U hu) (fiber f P))
  obtain ⟨S,hS⟩ := IsNoetherian.noetherian Q
  have hi (v:S) := h.belongs P hu (x:=v.val) (show v.val∈Q from hS ▸ Submodule.subset_span v.prop)
  filter_upwards [eventually_all.mpr hi,h.rank P] with k hk hr
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · change Q≤_
    rw [←hS,Submodule.span_le]
    exact fun _ hx=>hk ⟨_,hx⟩
  rw [place.rank,place.rank,act,act,LinearEquiv.finrank_map_eq,LinearEquiv.finrank_map_eq,hr]
end Approximates

end d7ev

end
end SharpPeriods.BoundaryDensity
