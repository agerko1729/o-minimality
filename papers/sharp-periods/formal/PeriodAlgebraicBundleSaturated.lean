module

public import PeriodAlgebraicBundleSaturated.Spread

@[expose] public section

/-! # Filtration of a total complex by its ordered rows -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSaturated
open AlgebraicBundleLine AlgebraicBundleGM
open AlgebraicBundleCut (Action Semi)
variable {L R S T : Type} [CommRing L] [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
   [CommRing T] [Algebra ℂ T] [Algebra R L] [Algebra S L] [Algebra T L]

open AlgebraicBundleGrid (Flag Layers)
variable {I : Type} {A : Data R} {B : Data S} {P : I → Data R} {Q : I → Data S} {w : Flag I}

abbrev unsigned (w : Flag I) : Flag I := { w with weight := fun _ => 1,nz := fun _ => one_ne_zero }
structure Grouped (w : Flag I) (P : I → Data R) (A : Data R) where
  parts : Layers (fun i => (P i).C) (unsigned w) A.C
  times : ∀i b x,parts.at' i (A.act b x) = (P i).act b (parts.at' i x)
namespace Grouped
variable (s : Grouped w P A) (k : ℕ)
abbrev U := s.parts.tail k
def d : Module.End ℂ (s.U k) := (A.C.d.comp (s.U k).subtype).codRestrict _ fun x =>
  s.parts.differential x.prop
def sub : Action R (s.U k) where
  toFun b := ((A.act b).comp (s.U k).subtype).codRestrict _ fun x i hi => by
    change s.parts.at' i (A.act b x.val)=0
    rw [s.times,x.prop i hi,map_zero]
  map_mul' x y := LinearMap.ext fun z => Subtype.ext (DFunLike.congr_fun (map_mul A.act x y) z.val)
  map_add' x y := LinearMap.ext fun z => Subtype.ext (DFunLike.congr_fun (map_add A.act x y) z.val)
  map_one' := LinearMap.ext fun z => Subtype.ext (DFunLike.congr_fun (map_one A.act) z.val)
  map_zero' := LinearMap.ext fun z => Subtype.ext (DFunLike.congr_fun (map_zero A.act) z.val)
  commutes' c := LinearMap.ext fun z => Subtype.ext (DFunLike.congr_fun (A.act.commutes c) z.val)
abbrev cut : Data R where
  C := unmarked (s.d k) (fun x => Subtype.ext (A.C.square x.val))
  act := s.sub k
  diff b x := Subtype.ext (A.diff b x.val)
def full : Map (s.cut 0).C A.C := ⟨(s.U 0).subtype,fun _ => rfl⟩
theorem whole : Bijective s.full.h := s.full.bijective ⟨Subtype.val_injective,
  fun x => ⟨⟨x,fun _ h => (not_lt_zero h).elim⟩,rfl⟩⟩
def next : Map (s.cut (k+1)).C (s.cut k).C :=
  ⟨Submodule.inclusion (s.parts.level (Nat.le_succ k)),fun _ => rfl⟩
theorem empty (h : ∀i,w.order i<k) : Subsingleton (s.cut k).C.E :=
  ⟨fun x y => Subtype.ext ((s.parts.empty k h x.val x.prop).trans (s.parts.empty k h y.val y.prop).symm)⟩
theorem skip (h : ¬∃i,w.order i=k) : Bijective (s.next k).h := by
  apply Map.bijective
  refine ⟨fun _ _ e => Subtype.ext (congrArg (Subtype.val : s.U k → A.C.E) e),fun x => ?_⟩
  exact ⟨⟨x.val,(s.parts.no_layer k h).ge x.prop⟩,rfl⟩
variable (i : I)
def row : Map (s.cut (w.order i)).C (P i).C where
  f := (s.parts.at' i).comp (s.U _).subtype
  chain x := by
    have h := s.parts.acts x.prop (i:=i) le_rfl
    exact (one_smul ℂ _).symm.trans h.symm
theorem linear : Data.Compatible (s.row i) := fun a x => s.times i a x.val
def triangle : Map (s.cut (w.order i+1)).C (s.row i).cone :=
  (s.row i).include' (s.next _) (fun x => x.prop i (Nat.lt_succ_self _))
theorem into : (s.cut (w.order i+1)).Linear (Data.cone (s.row i) (s.linear i))
    (AlgHom.id ℂ R) (s.triangle i) := fun a _ => Prod.ext rfl (map_zero ((P i).act a)).symm
theorem valid : Bijective (s.triangle i).h := by
  apply Cochains.exact_cone
  · exact fun x hx => ⟨⟨x.val,s.parts.next x.prop hx⟩,rfl⟩
  · exact fun v => ⟨⟨s.parts.lift i v,s.parts.lift_mem i v⟩,s.parts.lift_eq i v⟩
  exact fun _ _ e => Subtype.ext (congrArg (Subtype.val : s.U (w.order i) → A.C.E) e)
end Grouped
end SharpPeriods.AlgebraicBundleSaturated


end

/-! ## Equivalence of comparison under quasi-isomorphisms -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSaturated
open AlgebraicBundleLine AlgebraicBundleGM
open AlgebraicBundleCut (Action Semi)
variable {L R S T : Type} [CommRing L] [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
   [CommRing T] [Algebra ℂ T] [Algebra R L] [Algebra S L] [Algebra T L]

namespace Data
variable {A B : Data R} {A' B' : Data S} {f : Map A.C B.C} {f' : Map A'.C B'.C}
    {a : Map A.C A'.C} {b : Map B.C B'.C}
theorem forward (u : f.Commutes f' a b) (r : Compatible f) (s : Compatible f')
    (i : Bijective f.h) (j : Bijective f'.h) (h : A.Test A' a L) : B.Test B' b L := by
  obtain ⟨P,hP⟩ := A.strong B f r i (L:=L)
  obtain ⟨Q,hQ⟩ := A'.strong B' f' s j (L:=L)
  obtain ⟨E,hE⟩ := h
  refine ⟨P.symm.trans (E.trans Q),?_⟩
  have g : Surjective (A.map B _ f r) := i.2
  intro x
  obtain ⟨y,rfl⟩ := g x
  change Q (E (P.symm (unit L R B.H (f.h y))))=unit L S B'.H (b.h (f.h y))
  have e : P.symm (unit L R B.H (f.h y))=unit L R A.H y := P.symm_apply_eq.mpr (hP y).symm
  rw [e,hE,hQ]
  exact congrArg (unit L S B'.H) (u.classes y).symm

theorem finite_forward (r : Compatible f) (i : Bijective f.h) (h : A.FiniteAt) : B.FiniteAt :=
  let z : A.H →ₗ[R] B.H := A.map B _ f r
  let w := LinearEquiv.ofBijective z i
  Bounded.transfer w.symm.toLinearMap w.symm.bijective h
theorem empty [Subsingleton A.C.E] : Subsingleton A.H := ⟨fun x y => by
  obtain ⟨x,rfl⟩ := A.C.onto x
  obtain ⟨y,rfl⟩ := A.C.onto y
  exact congrArg _ (Subtype.ext (Subsingleton.elim _ _))⟩
theorem test_empty [Subsingleton A.C.E] [Subsingleton A'.C.E] : A.Test A' a L := by
  have := empty (A:=A)
  have := empty (A:=A')
  have : Subsingleton (over_ L R A.H) := inferInstance
  have : Subsingleton (over_ L S A'.H) := inferInstance
  let f : over_ L R A.H →ₗ[L] over_ L S A'.H := 0
  exact ⟨LinearEquiv.ofBijective f ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩,
    fun _ => Subsingleton.elim _ _⟩
theorem finite_empty [Nontrivial R] [Subsingleton A.C.E] : A.FiniteAt := by
  have := empty (A:=A)
  exact ⟨1,one_ne_zero,fun _ _ => inferInstance⟩
end Data

end SharpPeriods.AlgebraicBundleSaturated


end

/-! ## Localization and generic finiteness of filtered complexes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSaturated
open AlgebraicBundleLine AlgebraicBundleGM
open AlgebraicBundleCut (Action Semi)
variable {L R S T : Type} [CommRing L] [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
   [CommRing T] [Algebra ℂ T] [Algebra R L] [Algebra S L] [Algebra T L]

open AlgebraicBundleGrid (Flag Layers)
variable {I : Type} {A : Data R} {B : Data S} {P : I → Data R} {Q : I → Data S} {w : Flag I}

namespace Grouped
variable (s : Grouped w P A) (t : Grouped w Q B) (f : Map A.C B.C)
    (g : ∀i,Map (P i).C (Q i).C)
def Agrees := ∀i x,t.parts.at' i (f.f x)=(g i).f (s.parts.at' i x)
variable {s t f g} (h : s.Agrees t f g) (k : ℕ)
def Agrees.cut : Map (s.cut k).C (t.cut k).C where
  f := (f.f.comp (s.U k).subtype).codRestrict _ fun x i hi => by
    change t.parts.at' i (f.f x.val)=0
    rw [h,x.prop i hi,map_zero]
  chain x := Subtype.ext (f.chain x.val)
variable {τ : R →ₐ[ℂ] S} (hg : ∀i,(P i).Linear (Q i) τ (g i))
include h hg in
theorem Agrees.linear : A.Linear B τ f := by
  intro a x
  apply t.parts.equal
  intro i
  rw [h,s.times,hg i,t.times,h]
include hg in
theorem Agrees.semi : (s.cut k).Linear (t.cut k) τ (h.cut k) :=
  fun b x => Subtype.ext (h.linear hg b x.val)
theorem Agrees.square (i : I) : (s.row i).Commutes (t.row i) (h.cut (w.order i)) (g i) :=
  fun x => (h i x.val).symm
theorem Agrees.tri (i : I) :
    (s.triangle i).Commutes (t.triangle i) (h.cut (w.order i+1)) (h.square i).cone :=
  fun _ => Prod.ext (Subtype.ext rfl) (map_zero (g i).f)
variable [Fintype I]
include h hg in
theorem Agrees.localized [Algebra ℂ L] [Module.Flat R L] [Module.Flat S L]
    (e : AlgebraicBundleSaturated.Agrees L τ.toRingHom) (u : ∀i,(P i).Test (Q i) (g i) L) :
    A.Test B f L := by
  have z : (s.cut 0).Test (t.cut 0) (h.cut 0) L := by
    apply w.induct (fun k => (s.cut k).Test (t.cut k) (h.cut k) L)
    · intro k hk
      have := s.empty k hk
      have := t.empty k hk
      exact Data.test_empty
    intro k hk
    by_cases he : ∃i,w.order i=k
    · obtain ⟨i,rfl⟩ := he
      have j := Data.forward (h.tri i) (s.into i) (t.into i) (s.valid i) (t.valid i) hk
      exact Data.source _ _ (s.linear i) (t.linear i) (h.square i) (h.semi _ hg) (hg i) e (u i) j
    exact Data.forward (f:=s.next k) (f':=t.next k) (a:=h.cut (k+1)) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (s.skip k he) (t.skip k he) hk
  exact Data.forward (f:=s.full) (f':=t.full) (a:=h.cut 0) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) s.whole t.whole z

variable (s)
include s in
theorem finite [IsDomain R] [IsNoetherianRing R] (u : ∀i,(P i).FiniteAt) : A.FiniteAt := by
  have z : (s.cut 0).FiniteAt := by
    apply w.induct (fun k => (s.cut k).FiniteAt)
    · intro k hk
      have := s.empty k hk
      exact Data.finite_empty
    intro k hk
    by_cases he : ∃i,w.order i=k
    · obtain ⟨i,rfl⟩ := he
      exact Data.finite_source (s.linear i) (u i) (Data.finite_forward (s.into i) (s.valid i) hk)
    exact Data.finite_forward (f:=s.next k) (fun _ _ => rfl) (s.skip k he) hk
  exact Data.finite_forward (f:=s.full) (fun _ _ => rfl) s.whole z
end Grouped
end SharpPeriods.AlgebraicBundleSaturated


end

/-! ## Comparison for a finite filtration -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSaturated
open AlgebraicBundleLine AlgebraicBundleGrid
structure Claims : Prop where
  supported : ∀{R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [IsNoetherianRing R]
    {I : Type} [Fintype I] {A : Data R} {P : I→Data R} {w : Flag I}
    (_ : Grouped w P A),(∀i,(P i).FiniteAt) → ∃(a:R) (r:ℕ) (v:Fin r→A.C.H),
      a≠0 ∧ AlgebraicBundleCut.Open.Supports A.action v a
  extension : ∀{R S L : Type} [CommRing R] [CommRing S] [CommRing L] [Algebra ℂ R] [Algebra ℂ S]
    [Algebra ℂ L] [Algebra R L] [Algebra S L] [Module.Flat R L] [Module.Flat S L]
    {I : Type} [Fintype I] {A : Data R} {P : I→Data R} {B : Data S} {Q : I→Data S} {w : Flag I}
    (s : Grouped w P A) (t : Grouped w Q B) (p : R →ₐ[ℂ] S)
    (f : Map A.C B.C) (g : ∀i,Map (P i).C (Q i).C),
    Agrees L p.toRingHom → s.Agrees t f g → (∀i,(P i).Linear (Q i) p (g i)) →
      (∀i,(P i).Test (Q i) (g i) L) → A.Test B f L
theorem verified : Claims where
  supported s h := Data.basis _ (s.finite h)
  extension _ _ _ _ _ e u m h := u.localized m e h

end SharpPeriods.AlgebraicBundleSaturated
