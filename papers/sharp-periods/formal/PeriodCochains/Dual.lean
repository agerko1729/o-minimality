module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import PeriodCochains.Basic

@[expose] public section

/-!
# Comparison within one ambient space
-/

namespace SharpPeriods.Cochains

open Set Function SharpLN.LN Cycles Cycles.Chains AlgebraicBundleLine

set_option autoImplicit false

noncomputable section

/-!
## Cycles and boundaries detected by evaluation
-/

section hDual

theorem factor {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (v : V →ₗ[ℂ] ℂ) (h : f.ker ≤ v.ker) : ∃ w : W →ₗ[ℂ] ℂ, w.comp f = v := by
  change v ∈ f.dualMap.range
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  exact (Submodule.mem_dualAnnihilator _).mpr (fun x hx => h hx)

namespace Kind
variable {X : Type} [TopologicalSpace X] (A : Kind X) (v : A.Cochain)

theorem zero_eval (n : ℕ) : A.eval 0 n = 0 :=
  ext_atoms fun σ => by simp [eval,value]

theorem kernel : v ∈ A.total.Z ↔
    ∀ n c, c ∈ A.space (n+1) → A.eval v n (boundary X n c) = 0 := by
  change A.d v = 0 ↔ _
  constructor
  · intro h n c hc
    rw [← A.evaluate v hc,h,zero_eval,LinearMap.zero_apply]
  intro h
  funext n σ
  cases n with
  | zero => rfl
  | succ n => exact (A.at_atom (A.d v) σ.prop).symm.trans ((A.evaluate v (supported_atom σ.prop)).trans
      (h _ _ (supported_atom σ.prop)))

def assign (f : ∀ n, Chain X n →ₗ[ℂ] ℂ) : A.Cochain := fun n σ => f n (atom σ.val)

theorem assigned (f : ∀ n, Chain X n →ₗ[ℂ] ℂ) {n : ℕ} {c : Chain X n} (hc : c ∈ A.space n) :
    A.eval (A.assign f) n c = f n c := supported_ext (fun _ h => A.at_atom _ h) hc

theorem range_iff : v ∈ A.d.range ↔
    ∀ n c, c ∈ A.space n → fullBoundary X n c = 0 → A.eval v n c = 0 := by
  constructor
  · rintro ⟨w,rfl⟩ n c hc he
    cases n with
    | zero =>
      have h : A.eval (A.d w) 0 c = (0 : Chain X 0 →ₗ[ℂ] ℂ) c :=
        supported_ext (fun _ h => A.at_atom _ h) hc
      exact h
    | succ n => rw [A.evaluate w hc,show boundary X n c = 0 from he,map_zero]
  intro h
  have he (n : ℕ) : ∃ g : Chain X n →ₗ[ℂ] ℂ, ∀ c ∈ A.space (n+1),
      g (boundary X n c) = A.eval v (n+1) c := by
    obtain ⟨g,hg⟩ := factor (V := ↥(A.space (n+1))) (W := Chain X n) ((boundary X n).domRestrict (A.space (n+1)))
      ((A.eval v (n+1)).domRestrict (A.space (n+1))) (fun c hc => h (n+1) c.val c.prop hc)
    exact ⟨g,fun c hc => LinearMap.congr_fun hg ⟨c,hc⟩⟩
  choose g hg using he
  refine ⟨A.assign g,?_⟩
  funext n σ
  cases n with
  | zero => exact ((A.at_atom v σ.prop).symm.trans (h _ _ (supported_atom σ.prop) rfl)).symm
  | succ n =>
    have hc := supported_atom σ.prop
    rw [← A.at_atom (A.d (A.assign g)) σ.prop,A.evaluate _ hc,A.assigned g (A.bound hc),
      hg _ _ hc,A.at_atom _ σ.prop]

end Kind

end hDual

/-!
## Homology comparison implies cohomology comparison
-/

section hQuasi

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
  {A : Kind X} {B : Kind Y}

structure Computes (A : Kind X) (B : Kind Y) (g : C(X,Y)) : Prop where
  onto : ∀ n c, c ∈ B.space n → fullBoundary Y n c = 0 →
    ∃ b ∈ A.space n, fullBoundary X n b = 0 ∧ ∃ t ∈ B.space (n+1), c = mapping g n b + boundary Y n t
  fills : ∀ n c, c ∈ A.space n → fullBoundary X n c = 0 → ∀ t ∈ B.space (n+1),
    mapping g n c = boundary Y n t → ∃ s ∈ A.space (n+1), c = boundary X n s

theorem pull_one (g : C(X,Y)) (h : Preserves A B g) (e : Computes A B g) : Injective (pull g h).h := by
  refine LinearMap.ker_eq_bot.mp (bot_unique ?_)
  intro w hw
  obtain ⟨v,rfl⟩ := B.total.onto w
  have hv := (A.total.exact ((pull g h).z v)).mp hw
  apply (B.total.exact v).mpr
  refine (B.range_iff _).mpr fun n c hc hz => ?_
  obtain ⟨b,hb,hd,t,ht,rfl⟩ := e.onto n c hc hz
  have he := (A.range_iff ((pull g h).f v.val)).mp hv n b hb hd
  rw [map_add,← pull_eval g h _ hb,he,(B.kernel _).mp v.prop _ _ ht,add_zero]

abbrev Z (A : Kind X) (n : ℕ) := A.space n ⊓ (fullBoundary X n).ker

theorem extend_one (g : C(X,Y)) (e : Computes A B g) (v : A.total.Z) (n : ℕ) :
    ∃ w : Chain Y n →ₗ[ℂ] ℂ, (∀ c ∈ Z A n, w (mapping g n c) = A.eval v.val n c) ∧
    (∀ t ∈ B.space (n+1), w (boundary Y n t) = 0) := by
  let f := ((mapping g n).domRestrict (Z A n)).coprod ((boundary Y n).domRestrict (B.space (n+1)))
  let a := ((A.eval v.val n).domRestrict (Z A n)).comp (LinearMap.fst ℂ _ ↥(B.space (n+1)))
  have hd : f.ker ≤ a.ker := by
    rintro ⟨c,t⟩ he
    change mapping g n c.val + boundary Y n t.val = 0 at he
    change A.eval v.val n c.val = 0
    obtain ⟨s,hs,hc⟩ := e.fills n c.val c.prop.1 c.prop.2 (-t.val) (Submodule.neg_mem _ t.prop)
      (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left he)
    rw [hc,(A.kernel _).mp v.prop _ _ hs]
  obtain ⟨w,hw⟩ := factor (V := ↥(Z A n) × ↥(B.space (n+1))) (W := Chain Y n) f a hd
  refine ⟨w,fun c hc => ?_, fun t ht => ?_⟩
  · have hh := LinearMap.congr_fun hw (⟨c,hc⟩,0)
    change w (mapping g n c + boundary Y n 0) = _ at hh
    rwa [map_zero,add_zero] at hh
  · have hh := LinearMap.congr_fun hw (0,⟨t,ht⟩)
    change w (mapping g n 0 + boundary Y n t) = A.eval v.val n 0 at hh
    simpa only [map_zero,zero_add] using hh

theorem eval_sub (v w : A.Cochain) {c : Chain X n} (hc : c ∈ A.space n) :
    A.eval (v-w) n c = A.eval v n c - A.eval w n c := by
  refine supported_ext (g := A.eval v n - A.eval w n) ?_ hc
  intro σ h
  simp only [LinearMap.sub_apply,A.at_atom _ h,Pi.sub_apply]

theorem pull_onto (g : C(X,Y)) (h : Preserves A B g) (e : Computes A B g) : Surjective (pull g h).h := by
  intro z
  obtain ⟨v,rfl⟩ := A.total.onto z
  choose w h₁ h₂ using extend_one g e v
  let a := B.assign w
  have ha : a ∈ B.total.Z := (B.kernel _).mpr fun n c hc => (B.assigned w (B.bound hc)).trans (h₂ n c hc)
  refine ⟨B.total.cls ⟨a,ha⟩,(A.total.equality _ _).mpr ?_⟩
  refine (A.range_iff ((pull g h).f a - v.val)).mpr fun n c hc he => ?_
  have hk : mapping g n c ∈ B.space n := supports_push (h n) hc
  rw [eval_sub _ _ hc,pull_eval g h _ hc,B.assigned w hk,h₁ n c ⟨hc,he⟩,sub_self]

theorem computes (g : C(X,Y)) (h : Preserves A B g) (e : Computes A B g) : Bijective (pull g h).h :=
  ⟨pull_one g h e,pull_onto g h e⟩

end hQuasi

/-!
## Comparison within one ambient space
-/

section hSame

variable {X : Type} [TopologicalSpace X] {A B : Kind X}

structure Same (A B : Kind X) : Prop where
  onto : ∀ n c, c ∈ B.space n → fullBoundary X n c = 0 →
    ∃ b ∈ A.space n, ∃ t ∈ B.space (n+1), c = b + boundary X n t
  fills : ∀ n c, c ∈ A.space n → ∀ t ∈ B.space (n+1),
    c = boundary X n t → ∃ s ∈ A.space (n+1), c = boundary X n s

theorem same (h : Includes A B) (e : Same A B) : Bijective (restrict h).h := by
  apply computes (ContinuousMap.id X) (show Preserves A B _ from h)
  constructor
  · intro n c hc hz
    obtain ⟨b,hb,t,ht,rfl⟩ := e.onto n c hc hz
    rw [map_add,fullBoundary_boundary,add_zero] at hz
    exact ⟨b,hb,hz,t,ht,by rw [mapping_id]⟩
  · intro n c hc _ t ht he
    rw [mapping_id] at he
    exact e.fills n c hc t ht he

theorem trans (P Q R : AlgebraicBundleLine.Complex ℂ 0) (f : Map P Q) (g : Map Q R)
    (hf : Bijective f.h) (hg : Bijective g.h) : Bijective (g.comp f).h := by
  have he : ⇑(g.comp f).h = ⇑g.h ∘ ⇑f.h := funext (g.trans f)
  rw [he]
  exact hg.comp hf

end hSame

end
end SharpPeriods.Cochains
