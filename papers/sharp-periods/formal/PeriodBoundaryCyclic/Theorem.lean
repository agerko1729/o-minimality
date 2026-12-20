module

public import PeriodBoundaryCyclic.Descent

@[expose] public section

/-!
# A finite unramified test for simultaneous extension
-/

namespace SharpPeriods.BoundaryCyclic

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## Freeness of the double grades as a sum in the meromorphic bundle
-/

section d12strict

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Change)
variable {r s : ℕ} (e : ℕ) [NeZero e]
open BoundaryPull (inside Strict Covered)
variable {l:ℕ} (P:Submodule O (Row K r)) (H L:Submodule K (Row K r))
  {F:ℤ→Submodule K (Row K r)} {W:Fin (l+1)→Submodule K (Row K r)}

abbrev meet := P ⊓ H.restrictScalars O
def Distributes := meet P (H⊔L) ≤ meet P H ⊔ meet P L

theorem meet_sum (x:P) : x.val∈meet P H ⊔ meet P L ↔ x∈inside P H ⊔ inside P L := by
  simp only [Submodule.mem_sup]
  constructor
  · rintro ⟨v,⟨hv,hv'⟩,w,⟨hw,hw'⟩,he⟩
    exact ⟨⟨v,hv⟩,hv',⟨w,hw⟩,hw',Subtype.ext he⟩
  rintro ⟨v,hv,w,hw,rfl⟩
  exact ⟨v.val,⟨v.prop,hv⟩,w.val,⟨w.prop,hw⟩,rfl⟩

theorem distribute_iff (h:Nearby.Full X P) :
    Distributes P H L ↔ BoundaryFlag.Saturated (inside P H ⊔ inside P L) := by
  constructor
  · intro hf a ha x hx
    apply (meet_sum _ _ _ x).mp
    refine hf ⟨x.prop,?_⟩
    change x.val∈H⊔L
    apply ((H⊔L).smul_mem_iff (show inc a≠0 from IsFractionRing.to_map_eq_zero_iff.not.mpr ha)).mp
    rw [IsScalarTower.algebraMap_smul]
    obtain ⟨v,hv,w,hw,hw'⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨v.val,hv,w.val,hw,congrArg Subtype.val hw'⟩
  rintro hf x ⟨hx,hx'⟩
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp (show x∈H⊔L from hx')
  obtain ⟨n,hn⟩ := h v
  let b : P := ⟨v+w,hx⟩
  have hh : X^n • w∈P := by
    simpa only [smul_add,add_sub_cancel_left] using P.sub_mem (P.smul_mem (X^n) hx) hn
  apply (meet_sum P H L b).mpr
  refine hf _ (pow_ne_zero n prime.ne_zero) b (Submodule.mem_sup.mpr ?_)
  exact ⟨⟨_,hn⟩,(H.restrictScalars O).smul_mem _ hv,⟨_,hh⟩,(L.restrictScalars O).smul_mem _ hw,
    Subtype.ext (smul_add (X^n) v w).symm⟩

theorem strict (h:Nearby.Full X P) (hf:P.FG) (g:BoundaryFlag.Flags F W) :
    Strict P F W ↔ ∀i p,Distributes P (F p) (W i) := by
  let _ := Module.Finite.of_fg hf
  obtain ⟨hm,hw,⟨p,hp⟩,_,_,ht⟩ := g
  have hi : Monotone (inside P) := fun _ _ hh _ hv=>hh hv
  have he : inside P ⊤ = ⊤ := top_unique fun _ _=>Submodule.mem_top
  rw [Strict,BoundaryFlag.criterion _ _ (hi.comp hw) (hi.comp_antitone hm)
    ⟨p,by rw [Function.comp_apply,hp,he]⟩ (by rw [Function.comp_apply,ht,he])]
  simp only [BoundaryFlag.Compatible,Function.comp_apply,distribute_iff _ _ _ h]

end d12strict

/-!
## Character descent for the two filtrations
-/

section d12projectsum

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Change)
variable {r s : ℕ} (e : ℕ) [NeZero e]

open BoundaryPull (inside Strict Covered)
variable {l:ℕ} (P:Submodule O (Row K r)) (H L:Submodule K (Row K r))
  {F:ℤ→Submodule K (Row K r)} {W:Fin (l+1)→Submodule K (Row K r)}


theorem up_meet (j:ℤ) {x:Row K r} :
    up e j x∈meet P ((cover e).space H) ↔ x∈meet (down e j P) H :=
  and_congr_right fun _=>up_mem e j H x

theorem meet_stable (h:Stable e P) : Stable e (meet P ((cover e).space H)) :=
  fun u x hx=>⟨h u x hx.1,space e H u x hx.2⟩

theorem descend (h:Stable e P) (hs:Distributes P ((cover e).space H) ((cover e).space L)) (j:ℤ) :
    Distributes (down e j P) H L := by
  intro x hx
  have hv := (up_meet e P _ j).mpr hx
  rw [show (cover e).space (H⊔L)=(cover e).space H⊔(cover e).space L from BoundaryFlag.extend_sup _ _ _] at hv
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp (hs hv)
  obtain ⟨a,ha⟩ := piece e j y
  obtain ⟨b,hb⟩ := piece e j z
  refine Submodule.mem_sup.mpr ⟨a,(up_meet e P H j).mp ?_,b,(up_meet e P L j).mp ?_,up_injective e j ?_⟩
  · rw [ha];exact keeps e j (meet_stable e P H h) hy
  · rw [hb];exact keeps e j (meet_stable e P L h) hz
  rw [map_add,ha,hb,←map_add,he,fix]

theorem ascend (h:Stable e P) (hs:∀j:ℕ,j<e→Distributes (down e j P) H L) :
    Distributes P ((cover e).space H) ((cover e).space L) := by
  intro x hx
  rw [←BoundaryFlag.extend_sup] at hx
  rw [←sum e x]
  refine Submodule.sum_mem _ fun j hj=>?_
  obtain ⟨a,ha⟩ := piece e j x
  have hh := keeps e j (meet_stable e P (H⊔L) h) hx
  rw [←ha,up_meet] at hh
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp (hs j (Finset.mem_range.mp hj) hh)
  rw [←ha,map_add]
  exact Submodule.mem_sup.mpr ⟨_,(up_meet e P H j).mpr hv,_,(up_meet e P L j).mpr hw,rfl⟩

end d12projectsum

/-!
## Cover freeness is precisely freeness on all shifted Deligne extensions
-/

section d12all

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Change)
variable {r s : ℕ} (e : ℕ) [NeZero e]

open BoundaryPull (inside Strict Covered)
variable {l:ℕ} (P:Submodule O (Row K r)) (H L:Submodule K (Row K r))
  {F:ℤ→Submodule K (Row K r)} {W:Fin (l+1)→Submodule K (Row K r)}


variable {P} {A:Sq K r} (h:BoundaryPull.Nil ((cover e).apply A) P) (g:BoundaryFlag.Flags F W)
include h g in
theorem down_strict (j:ℤ) (hc:Covered A F W) : Strict (down e j P) F W := by
  rw [BoundaryPull.covers g (NeZero.pos e) ⟨P,h⟩,BoundaryPull.check_iff h,
    strict P h.full h.finite ((cover e).flags g)] at hc
  refine (strict _ (down_full e j P h.full) (down_finite e j P h.finite) g).mpr fun i p=>?_
  exact descend e P _ _ (stable e h) (hc i p) j

include h g in
theorem finite_test : Covered A F W ↔ ∀j:ℕ,j<e→Strict (down e j P) F W := by
  refine ⟨fun hc j _=>down_strict e h g j hc,fun hc=>?_⟩
  rw [BoundaryPull.covers g (NeZero.pos e) ⟨P,h⟩,BoundaryPull.check_iff h,
    strict P h.full h.finite ((cover e).flags g)]
  intro i p
  refine ascend e P _ _ (stable e h) fun j hj=>?_
  exact (strict _ (down_full e j P h.full) (down_finite e j P h.finite) g).mp (hc j hj) i p

def Interval (A:Sq K r) (F:ℤ→Submodule K (Row K r)) (W:Fin (l+1)→Submodule K (Row K r)) (I:Set ℚ) :=
  ∃Q,Normal (connection A) I Q ∧ Strict Q F W

theorem interval_iff {I:Set ℚ} (hs:Separate I) (hn:Normal (connection A) I P) :
    Interval A F W I ↔ Strict P F W :=
  ⟨fun ⟨_,hq,hh⟩=>hq.unique hn hs (Nearby.punctured prime.ne_zero).1 ▸ hh,fun hh=>⟨P,hn,hh⟩⟩

theorem interval (g:BoundaryFlag.Flags F W) (hc:Covered A F W) (a:ℚ) :
    Interval A F W (Ico a (a+1)) ∧ Interval A F W (Ioc a (a+1)) := by
  have hp := hc
  obtain ⟨m,hm,Q,hQ,_⟩ := hp
  let _ : NeZero m := ⟨hm.ne'⟩
  exact ⟨⟨_,closed_open m hQ a,down_strict m hQ g _ hc⟩,⟨_,open_closed m hQ a,down_strict m hQ g _ hc⟩⟩

theorem all (g:BoundaryFlag.Flags F W) :
    Covered A F W ↔ ∀a:ℚ,Interval A F W (Ico a (a+1)) := by
  refine ⟨fun hc a=>(interval g hc a).1,fun hc=>?_⟩
  obtain ⟨Q,hQ,_⟩ := hc 0
  obtain ⟨m,hm,P,hP⟩ := BoundaryPull.accessible (A:=A) ⟨Q,hQ.tame.choose,hQ.finite,hQ.full,hQ.tame.choose_spec.2⟩
  let _ : NeZero m := ⟨hm.ne'⟩
  refine (finite_test m hP g).mpr fun i _=>?_
  have ht := closed_open m hP ((↑(i:ℤ):ℚ)/m)
  rw [indexed] at ht
  exact (interval_iff (left_closed _) ht).mp (hc _)

end d12all

/-!
## A finite unramified test for simultaneous extension
-/

section d12claims

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Change)
variable {r s : ℕ} (e : ℕ) [NeZero e]
open BoundaryPull (Covered Strict Nil)
def Claims : Prop :=
  (∀(e:ℕ)[NeZero e](z:K),Invariant e z ↔ ∃x,(cover e).field x=z) ∧
  (∀(r l:ℕ)(A:Sq K r)(F:ℤ→Submodule K (Row K r))(W:Fin (l+1)→Submodule K (Row K r)),
    BoundaryFlag.Flags F W →
      (Covered A F W ↔ ∀a:ℚ,Interval A F W (Ico a (a+1))) ∧
      (Covered A F W → ∀a:ℚ,Interval A F W (Ioc a (a+1))) ∧
      (∀(e:ℕ)[NeZero e](P:Submodule O (Row K r)),Nil ((cover e).apply A) P →
        (∀a:ℚ,Normal (connection A) (Ico a (a+1)) (down e (start e a) P) ∧
              Normal (connection A) (Ioc a (a+1)) (down e (following e a) P)) ∧
        (Covered A F W ↔ ∀j:ℕ,j<e→Strict (down e j P) F W)))

theorem verified : Claims :=
  ⟨fun e _ z=>⟨field e z,fun ⟨x,hx⟩ u=>hx ▸ fixed u x⟩,fun _ _ _ _ _ g=>
    ⟨all g,fun h a=>(interval g h a).2,fun e _ _ h=>
      ⟨fun a=>⟨closed_open e h a,open_closed e h a⟩,finite_test e h g⟩⟩⟩

end d12claims

end
end SharpPeriods.BoundaryCyclic
