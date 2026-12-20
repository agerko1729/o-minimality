module

public import PeriodSchmidScale.Orbit

@[expose] public section

/-!
# Opposition on the unsplit filtered space
-/

noncomputable section

namespace SharpPeriods.SchmidScale

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}
open SchmidSplit (Grade Pieces)
open NormedSpace (exp)
open Filter
open scoped Topology
variable (d : Fin r → ℤ) (t : ℝ) (N Q : Mat r)


abbrev cut (X : Submodule ℂ (Vec r)) (k : ℤ) := (part d X k).comap (space d k).subtype

theorem pull (Z : Mat r) (X : Submodule ℂ (Vec r)) (k : ℤ) :
    (lift d Z X).comap (SchmidOrbit.lift (degree d) Z k)=cut d X k := by
  ext x
  constructor
  · rintro ⟨v,hv,t⟩
    have h : v=x.val := mulVec_injective_of_isUnit (isUnit_exp Z) t
    change x.val∈part d X k
    rw [← intersection]
    exact ⟨h ▸ hv,x.property⟩
  intro h
  exact ⟨x.val,le_iSup (part d X) k h,rfl⟩

structure Pair {V : Type} [AddCommGroup V] [Module ℂ V] (X Y A B : Submodule ℂ V) : Prop where
  spans : B ≤ (X ⊓ B) ⊔ (Y ⊓ B) ⊔ A
  disjoint : ∀ x∈X ⊓ B,∀ y∈Y ⊓ B,x+y∈A → x∈A

theorem Pair.flip {V : Type} [AddCommGroup V] [Module ℂ V] {X Y A B : Submodule ℂ V}
    (h : Pair X Y A B) : Pair Y X A B := by
  constructor
  · rw [sup_comm (Y ⊓ B)]
    exact h.spans
  intro y w x v t
  have e := h.disjoint x v y w (by rwa [add_comm])
  simpa using A.sub_mem t e

theorem unsplit (X Y : Submodule ℂ (Vec r)) (k : ℤ) (h : IsCompl (cut d X k) (cut d Y k)) :
    Pair X Y (weight d (k-1)) (weight d k) := by
  let f : Vec r →ₗ[ℂ] space d k := (head d k).mulVecLin.codRestrict _ (homogeneous d k)
  have low (x) (hx : x∈weight d k) : f x=0 ↔ x∈weight d (k-1) := by
    rw [Subtype.ext_iff]
    exact lower d k x hx
  constructor
  · intro v hv
    have m : f v∈cut d X k ⊔ cut d Y k := by rw [h.sup_eq_top];trivial
    obtain ⟨u,⟨x,hx,ex⟩,w,⟨y,hy,ey⟩,s⟩ := Submodule.mem_sup.mp m
    have j : f (v-(x+y))=0 := by
      rw [map_sub,map_add,show f x=u from Subtype.ext ex,show f y=w from Subtype.ext ey,s,sub_self]
    have t := (low _ ((weight d k).sub_mem hv ((weight d k).add_mem hx.2 hy.2))).mp j
    exact Submodule.mem_sup.mpr ⟨x+y,Submodule.add_mem_sup hx hy,_,t,by abel⟩
  intro x hx y hy w
  have s := (low _ ((weight d k).add_mem hx.2 hy.2)).mpr w
  rw [map_add,add_eq_zero_iff_eq_neg] at s
  apply (low x hx.2).mp
  refine Submodule.disjoint_def.mp h.disjoint (f x) ⟨x,hx,rfl⟩ ?_
  rw [s]
  exact (cut d Y k).neg_mem ⟨y,hy,rfl⟩

variable {n : ℕ} {d N Q} {U : Pieces r n} {X Y : Flag r}
theorem Limit.opposed (h : Limit d N Q U X Y) (k p : ℤ) :
    Pair (X p) (Y (p-k)) (weight d (k-1)) (weight d k) := by
  have t := SchmidOrbit.verified.opposition h.orbit k p
  rw [← h.top,← h.bottom,pull,pull] at t
  exact unsplit d _ _ k t


end SharpPeriods.SchmidScale
