module

public import PeriodBoundaryV.Theorem

@[expose] public section

/-!
# Full differential submodules and the intermediate extension
-/

namespace SharpPeriods.BoundaryMinimal

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryV

set_option autoImplicit false

noncomputable section

/-!
## Exact normal order of a meromorphic section
-/

section d19degree

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

include h
theorem nested {a b:ℚ} (ha:a<b) : V A b≤higher A a :=
  fun v hv=>((properties h).above a v).mpr ⟨b,ha,hv⟩

theorem order {v:Row K r} (hn:v≠0) : ∃b:ℚ,v∈V A b ∧ v∉higher A b := by
  obtain ⟨d,hd,⟨G⟩⟩ := h
  let _ : NeZero d := ⟨hd.ne'⟩
  obtain ⟨a,ha⟩ := G.exhaustive v
  have hb : ∃j:ℤ,v∉G.term j := by
    by_contra! he
    exact hn (G.separated (fun b=>he (start d (b-1))))
  obtain ⟨j,hj⟩ := hb
  obtain ⟨i,hi,hmax⟩ := Int.exists_greatest_of_bdd (P:=fun i=>v∈G.term i)
    ⟨j,fun i hi=>le_of_not_gt fun ht=>hj (G.decreasing ht.le hi)⟩ ⟨_,ha⟩
  refine ⟨index d i,?_,?_⟩
  · rwa [(canonical G).1,G.at_index]
  rw [(canonical G).2,G.after_index]
  intro hv
  have := hmax _ hv
  omega

/-- Differentiation reduces the exact order by one, except at order one. -/
theorem precise (ha:a≠0) {v:Row K r} (hv:v∈V A (a+1)) (hh:v∉higher A (a+1)) :
    derivation A v∈V A a ∧ derivation A v∉higher A a := by
  refine ⟨dV h a hv,fun he=>hh ((killed (⟨v,hv⟩:complex (V A (a+1)))).mp ?_)⟩
  apply (d_iso h a ha).1
  rw [backward_apply,map_zero]
  exact (killed _).mpr he

theorem reverse (ha:a≤0) {v:Row K r} (hv:derivation A v∈V A a) : v∈V A (a+1) := by
  by_contra hh
  obtain ⟨b,hb,hn⟩ := order h (v:=v) (fun he=>hh (he.symm ▸ (V A (a+1)).zero_mem))
  have lt : b<a+1 := lt_of_not_ge fun he=>hh ((properties h).decreasing he hb)
  have ht := precise h (b-1) (by linarith) (v:=v)
  rw [sub_add_cancel] at ht
  exact (ht hb hn).2 (nested h (by linarith) hv)

theorem reverse_strict (ha:a<0) {v:Row K r} (hv:derivation A v∈higher A a) :
    v∈higher A (a+1) := by
  have he := reverse h a ha.le ((ordered h a).2 hv)
  by_contra hn
  exact (precise h a ha.ne he hn).2 hv

theorem period (m:ℕ) : V A (a+m)=lower (V A a) (X^m) := by
  obtain ⟨d,hd,⟨G⟩⟩ := h
  let _ : NeZero d := ⟨hd.ne'⟩
  rw [(canonical G).1,G.period]

/-- Downward induction on the finite set of jumps in a bounded interval. -/
theorem descend {U:Submodule O (Row K r)→Prop} {lo hi:ℚ} (hl:lo≤hi) (up:U (V A hi))
    (next:∀b:ℚ,lo≤b→b<hi→U (higher A b)→U (V A b)) : U (V A lo) := by
  obtain ⟨d,hd,⟨G⟩⟩ := h
  let _ : NeZero d := ⟨hd.ne'⟩
  rw [(canonical G).1] at up ⊢
  rw [(canonical G).1,(canonical G).2] at next
  have claim (j:ℤ) (hj:j≤start d (hi-1)) : start d (lo-1)≤j → U (G.term j) := by
    induction j,hj using Int.leInductionDown with
    | base => exact fun _=> up
    | pred j hj ih =>
      intro hm
      have hb : index d (j-1)<hi := lt_of_not_ge fun hk=>by
        have := (below _ _).mp hk
        omega
      have ht := next _ ((below _ _).mpr hm) hb
      rw [G.at_index,G.after_index,sub_add_cancel] at ht
      exact ht (ih (by omega))
  exact claim _ ((below lo _).mp (hl.trans ((below hi _).mpr le_rfl))) le_rfl

end d19degree

/-!
## Full differential submodules and the intermediate extension
-/

section d19stable

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

def Stable (A:Sq K r) (U:Submodule O (Row K r)) := MapsTo (derivation A) U U
include h
theorem lower_step {U:Submodule O (Row K r)} (hs:Stable A U) (ha:a≠0) (hu:higher A a≤U) :
    V A a≤U := by
  intro v hv
  let x:complex (V A a) := ⟨v,hv⟩
  obtain ⟨q,hq⟩ := (d_iso h a ha).2 (gr A a x)
  obtain ⟨y,rfl⟩ := (BoundaryFlag.Below _ _).mkQ_surjective q
  change backward h a (gr A (a+1) y)=gr A a x at hq
  rw [backward_apply] at hq
  have he : v-derivation A y.val∈U := hu ((BoundaryV.represents _ _).mp hq.symm)
  have hd : derivation A y.val∈U := hs (hu (nested h (by linarith) y.prop))
  simpa only [sub_add_cancel] using U.add_mem he hd

/-- Every differential submodule with full localization contains the positive steps. -/
theorem positive {U:Submodule O (Row K r)} (hs:Stable A U) (hf:Nearby.Full X U) : higher A 0≤U := by
  intro x hx
  obtain ⟨b,hb,hv⟩ := ((properties h).above 0 x).mp hx
  obtain ⟨d,hd⟩ := Nearby.uniform ((properties h).window b).finite (fun y _=>hf y)
  rw [←period h] at hd
  exact descend h (U:=fun J=>J≤U) (le_add_of_nonneg_right (Nat.cast_nonneg d)) hd
    (fun c hc _=>lower_step h c hs (hb.trans_le hc).ne') hv

theorem whole {U:Submodule O (Row K r)} (hs:Stable A U) (hv:V A 0≤U) : U=⊤ := by
  apply top_unique
  intro x _
  obtain ⟨b,hb⟩ := (properties h).exhaustive x
  rcases le_total 0 b with hp|hn
  · exact hv ((properties h).decreasing hp hb)
  exact descend h (U:=fun J=>J≤U) hn hv (fun c _ hc=>lower_step h c hs hc.ne) hb

omit h
def generated (A:Sq K r) (P:Submodule O (Row K r)) := sInf {U | Stable A U ∧ P≤U}
theorem generates (A:Sq K r) (P:Submodule O (Row K r)) : P≤generated A P :=
  le_sInf (fun _ hv=>hv.2)
theorem generates_le {U:Submodule O (Row K r)} (hu:Stable A U) (hp:P≤U) : generated A P≤U :=
  sInf_le ⟨hu,hp⟩
theorem stable (A:Sq K r) (P:Submodule O (Row K r)) : Stable A (generated A P) := by
  intro x hx
  exact Submodule.mem_sInf.mpr (fun U hu=>hu.1 (Submodule.mem_sInf.mp hx U hu))

def middle (A:Sq K r) := generated A (higher A 0)
/-- No supported quotient. A quotient is supported at zero when its localization vanishes. -/
def NoQuotients (A:Sq K r) (U:Submodule O (Row K r)) : Prop :=
  ∀Q:Submodule O (Row K r),Stable A Q → Q≤U → (∀v∈U,∃n:ℕ,X^n • v∈Q) → Q=U

theorem no_supported (U:Submodule O (Row K r)) (h:∀x∈U,∃n:ℕ,X^n • x=0) : U=⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨n,hn⟩ := h x hx
  exact (Nearby.punctured (pow_ne_zero n prime.ne_zero)).1 (hn.trans (smul_zero _).symm)

include h
theorem full : Nearby.Full X (middle A) := by
  intro x
  obtain ⟨n,hn⟩ := ((properties h).strictWindow 0).full x
  exact ⟨n,generates A _ hn⟩

theorem minimal {U:Submodule O (Row K r)} (hs:Stable A U) (hf:Nearby.Full X U) : middle A≤U :=
  generates_le hs (positive h hs hf)

theorem simple : NoQuotients A (middle A) := by
  intro Q hq hle hv
  refine le_antisymm hle (minimal h hq (fun x=>?_))
  obtain ⟨j,hj⟩ := full h x
  obtain ⟨k,hk⟩ := hv _ hj
  exact ⟨k+j,by rwa [pow_add,mul_smul]⟩

theorem intermediate (U:Submodule O (Row K r)) :
    Stable A U ∧ Nearby.Full X U ∧ NoQuotients A U ↔ U=middle A := by
  constructor
  · rintro ⟨hs,hf,hn⟩
    exact (hn _ (stable A _) (minimal h hs hf) (fun v _=>full h v)).symm
  rintro rfl
  exact ⟨stable A _,full h,simple h⟩

theorem localized : generated A (V A 0)=⊤ := whole h (stable A _) (generates A _)

end d19stable

end
end SharpPeriods.BoundaryMinimal
