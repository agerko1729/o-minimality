module

public import PeriodSaitoVanishing.Direct

@[expose] public section

/-!
# Strict support and uniqueness for the intermediate extension
-/

noncomputable section

namespace SharpPeriods.SaitoVanishing

open Set Function Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryV BoundaryMinimal
open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryCyclic (meet)
set_option autoImplicit false

open KashiwaraGlue (Flag Bounded Relative Data glue Support)
open SaitoDifferential (Localizes Extends Between moduleStep)
variable {r : ℕ} {A : Sq K r} (h : Specializable A)
  (W : Flag K (Row K r)) (M : Flag ℂ (Gr A (0+1)))
local notation "d" => backward h 0
local notation "q" => forward h 0
local notation "B" => N h (0+1)


abbrev can := (d).rangeRestrict
abbrev variation := (q).comp (d).range.subtype
abbrev imageM (k : ℤ) := (monodromy h M k).comap (d).range.subtype
abbrev imageW (L : Flag O (Row K r)) (k : ℤ) := (grade A 0 (L k)).comap (d).range.subtype

def Minimal (L : Flag O (Row K r)) :=
  (∀ k,L k≤middle A ∧ Stable A (L k) ∧ Localizes (L k) (W (k-1))) ∧
  Support (can h) (variation h) (nearby W) (imageW h L) ∧
  Relative ((can h).comp (variation h)) (imageW h L) (imageM h M)

theorem image_glue (k : ℤ) : glue (can h) (variation h) (nearby W) (imageM h M) k =
    (weights h W M k).comap (d).range.subtype := by
  apply le_antisymm
  · rintro x hx
    obtain ⟨_,⟨v,hv,rfl⟩,w,p,rfl⟩ := Submodule.mem_sup.mp hx
    exact Submodule.add_mem_sup ⟨v,hv,rfl⟩ p
  intro x hx
  obtain ⟨_,⟨v,hv,rfl⟩,w,p,e⟩ := Submodule.mem_sup.mp hx
  have t : (x-can h v).val=w := by change x.val-d v=w;exact (eq_sub_of_add_eq' e).symm
  refine Submodule.mem_sup.mpr ⟨_,⟨v,hv,rfl⟩,x-can h v,?_,by abel⟩
  change (x-can h v).val∈monodromy h M k ∧ q (x-can h v).val∈nearby W (k-1)
  rwa [t]

namespace Input
variable {h W M} (p : Input h W M)
include p

theorem image_data : Data (can h) (variation h) (nearby W) M (imageM h M) := by
  obtain ⟨t,⟨a,b⟩,⟨c,e⟩⟩ := p.data.vanishing
  refine ⟨p.data.nearby,⟨fun _ _ u => Submodule.comap_mono (t u),⟨a,?_⟩,⟨c,?_⟩⟩,
    p.data.can,fun _ _ u => u⟩
  · simp [imageM,b]
  simp [imageM,e]

theorem middle_spec (k : ℤ) :
    Extends (W (k-1)) (weights h W M k⊓(d).range) (intermediate h W M k) := by
  obtain ⟨t,u,e⟩ := p.extension k
  rw [← e,← BoundaryMinimal.vanishing h]
  exact SaitoDifferential.intersection h t (stable A _) u (full h)

theorem minimal : Minimal h W M (intermediate h W M) := by
  refine ⟨fun k => ⟨inf_le_right,(p.middle_spec k).1,(p.middle_spec k).2.1⟩,?_⟩
  apply (KashiwaraGlue.verified.canonical p.image_data _).mpr
  funext k
  rw [image_glue,imageW,(p.middle_spec k).2.2]
  ext v
  exact and_iff_left v.prop

theorem image_unique (L : Flag O (Row K r)) : Minimal h W M L ↔ L=intermediate h W M := by
  refine ⟨fun a => ?_,fun e => e.symm ▸ p.minimal⟩
  have z := (KashiwaraGlue.verified.canonical p.image_data _).mp a.2
  funext k
  obtain ⟨t,u,e⟩ := a.1 k
  have b : grade A 0 (L k)≤(d).range := (grade_le 0 t).trans_eq (BoundaryMinimal.vanishing h)
  have m := congrFun z k
  rw [image_glue] at m
  have j : grade A 0 (L k)=weights h W M k⊓(d).range := by
    apply le_antisymm
    · intro x v
      exact ⟨m.le (x:=⟨x,b v⟩) v,b v⟩
    exact fun x v => m.ge (x:=⟨x,v.2⟩) v.1
  have f := p.middle_spec k
  have i := SaitoDifferential.necessary h (p.flat _) f
  exact ((SaitoDifferential.iff_eq h (p.flat _) i).mp ⟨u,e,j⟩).trans
    ((SaitoDifferential.iff_eq h (p.flat _) i).mp f).symm
end Input


end SharpPeriods.SaitoVanishing
