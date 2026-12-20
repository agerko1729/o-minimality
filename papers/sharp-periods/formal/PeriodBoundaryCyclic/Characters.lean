module

public import PeriodBoundaryCyclic.Invariant

@[expose] public section

/-!
# Projections respecting both the connection lattice and pulled filtrations
-/

namespace SharpPeriods.BoundaryCyclic

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## Character projections and Laurent descent
-/

section d12project

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Change)
variable {r s : ℕ} (e : ℕ) [NeZero e]
noncomputable local instance : Fintype (Root e) := Fintype.ofFinite _
theorem exponent_ne : (e:K)≠0 := by
  rw [←map_natCast (algebraMap ℂ K)]
  exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (NeZero.ne e))

def project (j : ℤ) (x : K) := (e:K)⁻¹ * ∑u : Root e,cst u^j*action u x

theorem rotate_project (j : ℤ) (x:K) (u:Root e) :
    cst u^j * action u (project e j x)=project e j x := by
  have hv (v:Root e) : cst u^j * action u (cst v^j * action v x)= cst (u*v)^j * action (u*v) x := by
    rw [map_mul,map_zpow₀,show action u (cst v)=cst v from (action u).commutes _,←mul,
      show cst (u*v)=cst u*cst v from map_mul _ _ _,mul_zpow,mul_assoc]
  rw [project,map_mul,map_inv₀,map_natCast,map_sum,mul_left_comm,Finset.mul_sum]
  exact congrArg ((e:K)⁻¹ * ·) (Fintype.sum_equiv (Equiv.mulLeft u) _ _ hv)

theorem descends (j:ℤ) (x:K) : ∃a:K,project e j x=t^(-j)*(cover e).field a := by
  have hi : Invariant e (t^j*project e j x) := by
    intro u
    rw [map_mul,map_zpow₀,param,mul_zpow,mul_comm (cst u ^ j),mul_assoc,rotate_project]
  obtain ⟨a,ha⟩ := field e _ hi
  exact ⟨a,by rw [ha,←mul_assoc,←zpow_add₀ nz,neg_add_cancel,zpow_zero,one_mul]⟩

theorem projects (j:ℤ) (a:K) :
    project e j (t^(-j)*(cover e).field a)=t^(-j)*(cover e).field a := by
  have hh (u:Root e) : cst u^j * action u (t^(-j)*(cover e).field a) = t^(-j)*(cover e).field a := by
    have hu : cst u≠0 := (map_ne_zero _).mpr (not_zero u)
    rw [map_mul,map_zpow₀,param,mul_zpow,fixed,mul_assoc,←mul_assoc (cst u^j),
      ←zpow_add₀ hu,add_neg_cancel,zpow_zero,one_mul]
  rw [project]
  simp only [hh,Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,size,nsmul_eq_mul,
    inv_mul_cancel_left₀ (exponent_ne e)]

omit [NeZero e] in
theorem fourier (u:Root e) : (∑j∈Finset.range e,cst u^j) = if u=1 then (e:K) else 0 := by
  by_cases h:u=1
  · subst u
    simp only [cst,val_one,map_one,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,ite_true]
  have hh : cst u≠1 := fun hv=>h (Subtype.ext (Units.ext ((algebraMap ℂ K).injective (hv.trans (map_one _).symm))))
  rw [ite_eq_right h,geom_sum_eq hh,scalar_root,sub_self,zero_div]

theorem expansion (x:K) : ∑j∈Finset.range e,project e j x=x := by
  simp only [project,←Finset.mul_sum,zpow_natCast]
  rw [Finset.sum_comm]
  simp only [←Finset.sum_mul,fourier,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,one,
    inv_mul_cancel_left₀ (exponent_ne e)]

end d12project

/-!
## Semilinear pullback and the invariant lattice on a unipotent cover
-/

section d12action

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Change)
variable {r s : ℕ} (e : ℕ) [NeZero e]
abbrev move (p:Change) := BoundaryFlag.rows p.field.toRingHom r
def up (j:ℤ) : Row K r →ₛₗ[(cover e).ring] Row K r where
  toFun x := t^(-j) • move (cover e) x
  map_add' x y := by rw [map_add,smul_add]
  map_smul' b x := by
    ext i
    change t^(-j)*(cover e).field (b • x i) = (cover e).ring b • (t^(-j)*(cover e).field (x i))
    rw [Algebra.smul_def,Algebra.smul_def,map_mul,(cover e).square,mul_left_comm]
abbrev down (j:ℤ) (P:Submodule O (Row K r)) := P.comap (up e j)

theorem up_injective (j:ℤ) : Injective (up (r:=r) e j) := by
  intro x y h
  exact funext fun b=>(cover e).field.injective (mul_left_cancel₀ (zpow_ne_zero _ nz) (congrFun h b))

theorem pull_iff (p:Change) (L:Submodule K (Row K r)) (x:Row K r) :
    move p x∈p.space L ↔ x∈L := by
  refine ⟨fun h=>?_,BoundaryFlag.maps_row _ _⟩
  let H := (p.space L).comap (move p)
  have hl : L≤H := fun _ hv=>BoundaryFlag.maps_row _ _ hv
  have ht : p.space H≤p.space L := Submodule.span_le.mpr fun _ ⟨_,hv,he⟩=>he ▸ hv
  have he := Submodule.eq_of_le_of_finrank_le hl (show Module.finrank K H≤Module.finrank K L by
    rw [←BoundaryFlag.extend_rank p.field.toRingHom H,←BoundaryFlag.extend_rank p.field.toRingHom L]
    exact Submodule.finrank_mono ht)
  rwa [he]

theorem up_mem (j:ℤ) (L:Submodule K (Row K r)) (x:Row K r) :
    up e j x∈(cover e).space L ↔ x∈L := by
  change t^(-j) • move (cover e) x∈_ ↔ _
  rw [Submodule.smul_mem_iff _ (zpow_ne_zero _ nz),pull_iff]

def Stable (P:Submodule O (Row K r)) := ∀u:Root e,∀x∈P,move (rotate u) x∈P

theorem space (L:Submodule K (Row K r)) : Stable e (((cover e).space L).restrictScalars O) := by
  intro u x hx
  have he := congrFun (((cover e).after_space (rotate u)).symm.trans (Change.space_eq _ _ (after u))) L
  change move (rotate u) x∈(cover e).space L
  rw [←he]
  exact BoundaryFlag.maps_row _ _ hx

theorem maps_standard (p:Change) {x:Row K r} (hx:x∈standard r) : move p x∈standard r := by
  obtain ⟨v,rfl⟩ := hx
  exact ⟨fun b=>p.ring (v b),funext fun b=>p.square (v b)⟩

theorem reflects_standard {x:Row K r} (hx:move (cover e) x∈standard r) : x∈standard r := by
  obtain ⟨v,hv⟩ := hx
  choose w hw using fun i=>reflects e (congrFun hv.symm i)
  exact ⟨w,funext hw⟩

theorem stable {A:Sq K r} {P:Submodule O (Row K r)} (h:BoundaryPull.Nil ((cover e).apply A) P) : Stable e P := by
  obtain ⟨U,C,hU,hC,hB,rfl⟩ := BoundaryPull.normal_frame zero_separate h
  intro u x hx
  have ht : BoundaryPull.Nil ((cover e).apply A) (domain (U.map (action u))) := by
    rw [←Change.apply_eq _ _ (after u) A,(cover e).compose]
    exact (rotate u).nilpotent hU hC hB.nil
  rw [h.same ht]
  change move (rotate u) x ᵥ* U.map (action u).toRingHom ∈ standard r
  rw [←rows_vec]
  exact maps_standard _ hx

end d12action

/-!
## Projections respecting both the connection lattice and pulled filtrations
-/

section d12comp

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Change)
variable {r s : ℕ} (e : ℕ) [NeZero e]
noncomputable local instance : Fintype (Root e) := Fintype.ofFinite _
def component (j:ℤ) : Row K r →+ Row K r where
  toFun x i := project e j (x i)
  map_zero' := by ext i; simp [project]
  map_add' x y := by ext i; simp only [project,Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib]

theorem piece (j:ℤ) (x:Row K r) : ∃y,up e j y=component e j x := by
  choose y hy using fun i=>descends e j (x i)
  exact ⟨y,(funext hy).symm⟩

theorem fix (j:ℤ) (x:Row K r) : component e j (up e j x)=up e j x :=
  funext fun i=>projects e j (x i)

theorem sum (x:Row K r) : (∑j∈Finset.range e,component e (j:ℤ) x)=x := by
  funext i
  rw [Finset.sum_apply]
  exact expansion e (x i)

theorem project_formula (j:ℤ) (x:Row K r) : component e j x=
    ∑u:Root e, (constant ((e:ℂ)⁻¹*val u^j) : O) • move (rotate u) x := by
  funext i
  change project e j (x i) = _
  rw [project,Finset.mul_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro u _
  change _ = (constant _ : O) • action u (x i)
  rw [Algebra.smul_def,←DiscGerm.scalar,map_mul,map_inv₀,map_natCast,map_zpow₀,mul_assoc]

theorem keeps (j:ℤ) {P:Submodule O (Row K r)} (h:Stable e P) {x:Row K r} (hx:x∈P) :
    component e j x∈P := by
  rw [project_formula]
  exact P.sum_mem fun i _=>P.smul_mem _ (h i x hx)

theorem keep_space (j:ℤ) {L:Submodule K (Row K r)} {x:Row K r} (hx:x∈(cover e).space L) :
    component e j x∈(cover e).space L := keeps e j (space e L) hx

end d12comp

end
end SharpPeriods.BoundaryCyclic
