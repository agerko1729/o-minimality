module

public import PeriodOrderedMarks.Values

@[expose] public section

/-!
# A finite étale ordering cover over the locus with given fiber size
-/

noncomputable section

namespace SharpPeriods.OrderedMarks

open Set Function CategoryTheory AlgebraicGeometry
open Schemes (Space Point along origin pull pr₁ pr₂ join)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {X S T Z : Space} {n : ℕ}

open IntrinsicFibers (condition)
variable (q : Z ⟶ S) [IsFinite q.left] [Etale q.left]
abbrev Fiber (x : Point S) := {z : Point Z | along q z=x}
variable [LocallyOfFiniteType S.hom]
omit [Etale q.left] in
theorem finite (x : Point S) : (Fiber q x).Finite := by
  have : LocallyOfFiniteType Z.hom := by rw [←q.w];infer_instance
  apply ((q.left.finite_preimage_singleton (origin x)).preimage Schemes.origin_injective.injOn).subset
  intro z h
  exact congrArg origin h

structure Splitting (n : ℕ) where
  T : Space
  g : T ⟶ S
  [fin : IsFinite g.left]
  [et : Etale g.left]
  m : Fin n → (T ⟶ Z)
  first : ∀ j,m j ≫ q=g
  full : ∀ x z,along q z=along g x → ∃! j,along (m j) x=z
  lifts : ∀ x,(Fiber q x).ncard=n → x∈range (along g)
attribute [instance] Splitting.fin Splitting.et

def split (n : ℕ) : Splitting q n := by
  let A := all q n
  let i := incl A.valid
  refine {T:=_,g:=i ≫ A.g,fin:=inferInstanceAs (IsFinite ((incl A.valid).left ≫ A.g.left)),
          et:=inferInstanceAs (Etale ((incl A.valid).left ≫ A.g.left)),m:=fun j => i ≫ A.m j,
          first:=fun j => (Category.assoc _ _ _).trans (congrArg _ (A.first j)),full:=?_,lifts:=?_}
  · intro x z h
    have v := (A.full (along i x)).mp ((incidence _ _).mp ⟨x,rfl⟩) z (h.trans (Category.assoc _ _ _).symm)
    simpa only [along,Category.assoc] using v
  intro x h
  let _ := (finite q x).fintype
  let E : Fin n ≃ Fiber q x := (Fintype.equivFinOfCardEq (by rwa [←Nat.card_eq_fintype_card])).symm
  obtain ⟨y,s,g⟩ := A.lifts x (fun j => (E j).val) fun j => (E j).prop
  have u : origin y∈A.domain := by
    apply (A.full _).mpr
    intro z t
    let w : Fiber q x := ⟨z,t.trans s⟩
    refine ⟨E.symm w,(g _).trans (congrArg Subtype.val (E.apply_symm_apply w)),fun j c => ?_⟩
    exact E.injective ((Subtype.ext ((g j).symm.trans c)).trans (E.apply_symm_apply w).symm)
  obtain ⟨v,a⟩ := (incidence A.valid _).mpr u
  exact ⟨v,(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A.g) a).trans s)⟩


end SharpPeriods.OrderedMarks
