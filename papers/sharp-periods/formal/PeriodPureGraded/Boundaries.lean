module

public import PeriodPureGraded.Cycles

@[expose] public section

/-! # The relation defining a class in the associated graded -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureGraded
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration
variable {C : System} {P : Grade C} (F : Filtration P) (k : ℕ) (p : ℤ)

attribute [local instance] stepsAdd stepsModule

def Relation (x : C.E) := ∃ y ∈ F.sub p,x-C.d y ∈ F.sub (p+1)

theorem relation (hs : F.Strict) {x} (hx : P.part k x = x) (h : x ∈ F.sub p)
    (g : ∃ y,C.d y = x) : ∃ y ∈ F.sub p,C.d y = x := by
  obtain ⟨y,rfl⟩ := g
  cases k with
  | zero =>
    rw [P.zero] at hx
    exact ⟨0,Submodule.zero_mem _,(map_zero _).trans hx⟩
  | succ k =>
    have e := (P.succ k y).trans hx
    obtain ⟨z,hz,he⟩ := hs p k (P.part k y) (P.idem _ _) (by rw [e];exact h)
    exact ⟨z,hz,he.trans e⟩

theorem leading_zero (hs : F.Strict) (x : cycles F k p) :
    leading F k p x = 0 ↔ Relation F p x.val.val := by
  change (next F k p).mkQ _ = 0 ↔ _
  rw [←LinearMap.mem_ker,Submodule.ker_mkQ]
  change (cls F k p x).val ∈ F.on k (p+1) ↔ _
  constructor
  · intro h
    obtain ⟨z,hz,he,hg⟩ := (F.mem _ _ _).mp h
    rw [cls_eq] at hg
    have h1 : P.part k (x.val.val-z.val) = x.val.val-z.val := by rw [map_sub,x.prop.1,hz]
    have h2 := (F.sub p).sub_mem x.prop.2 (F.down (by omega) he)
    obtain ⟨y,hy,e⟩ := relation F k p hs h1 h2 ((C.equality _ _).mp hg.symm)
    exact ⟨y,hy,by rw [e,sub_sub_self];exact he⟩
  rintro ⟨y,_,e⟩
  let z : C.Z := ⟨x.val.val-C.d y,by change C.d _=0;rw [map_sub,C.square,sub_zero];exact x.val.prop⟩
  have g : C.cls x.val = C.cls z := (C.equality _ _).mpr ⟨y,(sub_sub_self ..).symm⟩
  exact ⟨z,e,congrArg (P.at' k) g.symm⟩

/-- Cocycles and coboundaries on the associated graded, using
representatives prior to quotienting by the next filtration step. -/
def cocycles : Submodule ℂ C.E where
  carrier := {x | Closed F k p x}
  zero_mem' := ⟨map_zero _,Submodule.zero_mem _,by rw [map_zero];exact Submodule.zero_mem _⟩
  add_mem' a b := ⟨by rw [map_add,(Closed.degree a),(Closed.degree b)],Submodule.add_mem _ (Closed.step a) (Closed.step b),
    by rw [map_add];exact Submodule.add_mem _ (Closed.next a) (Closed.next b)⟩
  smul_mem' t _ a := ⟨by rw [map_smul,(Closed.degree a)],Submodule.smul_mem _ t (Closed.step a),
    by rw [map_smul];exact Submodule.smul_mem _ t (Closed.next a)⟩

def boundaries : Submodule ℂ (cocycles F k p) :=
  ((F.sub p).map C.d ⊔ F.sub (p+1)).comap (cocycles F k p).subtype

theorem boundary (x : cocycles F k p) : x ∈ boundaries F k p ↔ Relation F p x.val := by
  change x.val ∈ (F.sub p).map C.d ⊔ F.sub (p+1) ↔ _
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,z,hz,e⟩
    exact ⟨y,hy,by rw [←e,add_sub_cancel_left];exact hz⟩
  rintro ⟨y,hy,e⟩
  exact ⟨_,⟨y,hy,rfl⟩,_,e,by abel⟩

end SharpPeriods.PureGraded
