module

public import PeriodBoundaryFiltered.Generation

@[expose] public section

/-!
# Uniqueness from the initial lattice and strict normal derivative
-/

namespace SharpPeriods.BoundaryFiltered

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryV BoundaryMinimal

set_option autoImplicit false

noncomputable section

/-!
## Strict normal arrows on the filtered extensions
-/

section d20arrows

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

open BoundaryCyclic (meet)
variable {F:ℤ → Submodule K (Row K r)}

variable (g:Hodge A F) (P:Submodule O (Row K r))
abbrev graded (p:ℤ) := grade A a (term g P p)

theorem logarithmic (hp:V A a≤P) (p:ℤ) : graded a g P p=induced A a (F p) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,generic g P p hx,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  exact in_grade a ((startFlag g P).base A p ⟨hp x.prop,hx⟩)

theorem coordinate (H:Submodule K (Row K r)) :
    (induced A a H).map (forward h a)=induced A (a+1) H := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v,hv,rfl⟩
    exact BoundaryMinimal.coordinate h a (H.restrictScalars O) hv
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨x,hx⟩ := (Nearby.punctured prime.ne_zero).2 v.val
  have he := (times_eq x).trans hx
  have hm : x∈H := (H.smul_mem_iff nz).mp (show times r x∈H from he.symm ▸ hv)
  refine ⟨gr A a ⟨x,(timesV h a x).mp (he.symm ▸ v.prop)⟩,⟨_,hm,rfl⟩,?_⟩
  rw [forward_apply]
  exact congrArg _ (Subtype.ext he)

include h in
theorem t_step (hp:V A a≤P) (p:ℤ) :
    V A (a+1) ⊓ term g P p = lower (V A a ⊓ term g P p) X := by
  have hh := ((properties h).decreasing (le_add_of_nonneg_right (show (0:ℚ)≤1 by norm_num))).trans hp
  rw [equals g P hh,equals g P hp,(properties h).shift]
  apply le_antisymm
  · rintro x ⟨⟨v,hv,rfl⟩,hf⟩
    exact lower_mem _ _ ⟨hv,((F p).smul_mem_iff nz).mp (by rw [IsScalarTower.algebraMap_smul];exact hf)⟩
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨lower_mem _ _ hv.1,((F p).restrictScalars O).smul_mem _ hv.2⟩

theorem t_graded (hp:V A a≤P) (p:ℤ) :
    (graded a g P p).map (forward h a) = graded (a+1) g P p := by
  rw [logarithmic a g P hp, logarithmic (a+1) g P (((properties h).decreasing (by linarith)).trans hp),coordinate]

theorem d_graded (ha:a≤0) (hp:P≤higher A a) (p:ℤ) :
    (graded (a+1) g P (p+1)).map (backward h a) = graded a g P p := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v,hv,rfl⟩
    exact differentiate h a ((startFlag g P).filtered A p) hv
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨u,hu,v,hv,he⟩ := ((startFlag g P).step A p x.val).mp hx
  have hv' := reverse h a ha (v:=v) (by
    rw [show derivation A v=x.val-u by rw [←he,add_sub_cancel_left]]
    exact (V A a).sub_mem x.prop ((ordered h a).2 (hp hu.1)))
  let y:complex (V A (a+1)) := ⟨v,hv'⟩
  refine ⟨gr _ _ y,in_grade _ hv,?_⟩
  rw [backward_apply]
  apply Eq.symm
  apply (BoundaryV.represents _ _).mpr
  change x.val-derivation A v∈higher A a
  rw [←he,add_sub_cancel_right]
  exact hp hu.1

theorem vanishing (p:ℤ) : (graded 0 g (higher A 0) p).map (forward h 0) =
    (induced A (0+1) (F (p+1))).map (N h (0+1)) := by
  rw [←d_graded h 0 g _ le_rfl le_rfl p,logarithmic _ g _ (nested h (by norm_num)),←Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,t_d,Rat.cast_zero,zero_smul,add_zero]

end d20arrows

/-!
## Uniqueness from the initial lattice and strict normal derivative
-/

section d20unique

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

open BoundaryCyclic (meet)
variable {F:ℤ → Submodule K (Row K r)}

variable (g:Hodge A F) (P:Submodule O (Row K r))
/-- At the exceptional grade the seed takes all classes or starts strictly above zero. -/
def Cut (A:Sq K r) (P:Submodule O (Row K r)) := P=V A 0 ∨ P=higher A 0

namespace Cut
variable {P} (c:Cut A P)
include h c
theorem left : higher A 0≤P := c.elim (fun he=>he ▸ (ordered h 0).2) (fun he=>he.ge)
theorem right : P≤V A 0 := c.elim (fun he=>he.le) (fun he=>he.symm ▸ (ordered h 0).2)
theorem full : Nearby.Full X P := by
  intro x
  obtain ⟨n,hn⟩ := ((properties h).strictWindow 0).full x
  exact ⟨n,c.left h hn⟩
theorem split : V A a≤P ∨ (a≤0 ∧ P≤higher A a) := by
  rcases lt_trichotomy a 0 with hn|rfl|hp
  · exact Or.inr ⟨hn.le,(c.right h).trans (nested h hn)⟩
  · exact c.elim (fun he=>Or.inl he.ge) (fun he=>Or.inr ⟨le_rfl,he.le⟩)
  exact Or.inl ((nested h hp).trans (c.left h))
end Cut

structure Normal (h:Specializable A) (g:Hodge A F) (P:Submodule O (Row K r)) (L:Seed r) : Prop where
  initial : ∀p,P⊓L.term p=meet P (F p)
  shift : ∀p,MapsTo (derivation A) (L.term (p+1)) (L.term p)
  strict : ∀a:ℚ,a≤0→P≤higher A a→∀p,
    (grade A (a+1) (L.term (p+1))).map (backward h a)=grade A a (L.term p)

theorem normal : Normal h g P (flag g P) :=
  ⟨equals g P le_rfl,(startFlag g P).filtered A,fun b=>d_graded h b g P⟩

theorem unique (c:Cut A P) (L:Seed r) (hL:Normal h g P L) : L=flag g P := by
  have smallest : ∀p,term g P p≤L.term p :=
    (startFlag g P).least A _ (fun p=>(hL.initial p).ge.trans inf_le_right) hL.shift
  let U := fun Q:Submodule O (Row K r)=>∀p,L.term p ⊓ Q≤term g P p
  have start {Q:Submodule O (Row K r)} (hq:Q≤P) : U Q := fun p _ hx=>
    (startFlag g P).base A _ ((hL.initial p).le ⟨hq hx.2,hx.1⟩)
  have step (b:ℚ) (ih:U (higher A b)) : U (V A b) := by
    rcases c.split h b with hb|⟨hb,hp⟩
    · exact start hb
    rintro p x ⟨hx,hv⟩
    let v:complex (V A b) := ⟨x,hv⟩
    obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := (hL.strict b hb hp p).ge (in_grade b (x:=v) hx)
    have hy' : derivation A y.val∈term g P p := (startFlag g P).filtered A p
      (ih _ ⟨hy,nested h (by linarith) y.prop⟩)
    have hz : x-derivation A y.val∈higher A b := (BoundaryV.represents v _).mp he.symm
    exact (sub_add_cancel x _) ▸ (term g P p).add_mem (ih p ⟨(L.term p).sub_mem hx (smallest p hy'),hz⟩) hy'
  have out (b:ℚ) : U (V A b) := by
    rcases le_total 1 b with hl|hl
    · exact start ((nested h (by linarith)).trans (c.left h))
    exact BoundaryMinimal.descend h hl (start ((nested h (by norm_num)).trans (c.left h))) (fun d _ _=>step d)
  have he : L.term = (flag g P).term := by
    funext p
    refine le_antisymm ?_ (smallest p)
    intro x hx
    obtain ⟨b,hb⟩ := (properties h).exhaustive x
    exact out b p ⟨hx,hb⟩
  generalize flag g P = M at he ⊢
  cases L; cases M; cases he; rfl

end d20unique

end
end SharpPeriods.BoundaryFiltered
