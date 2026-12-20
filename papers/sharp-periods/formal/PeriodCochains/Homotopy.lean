module

public import PeriodCochains.Comparison
public import PeriodCycles.Travel

@[expose] public section

/-!
# Continuous pullback on cohomology through the singular comparison
-/

namespace SharpPeriods.Cochains

open Set Function SharpLN.LN Cycles Cycles.Chains AlgebraicBundleLine

set_option autoImplicit false

noncomputable section

/-!
## Homotopy invariance for ordinary singular cochains
-/

section hHomo

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev all (X : Type) [TopologicalSpace X] := ordinary (univ : Set X)

theorem all_mem {n : ℕ} (c : Chain X n) : c ∈ (all X).space n := fun _ _ _ => mem_univ _

def global (f : C(X,Y)) : Map (all Y).total (all X).total :=
  pull f (fun _ _ _ _ => mem_univ _)

theorem global_eval (f : C(X,Y)) (v : (all Y).Cochain) {n : ℕ} (c : Chain X n) :
    (all X).eval ((global f).f v) n c = (all Y).eval v n (mapping f n c) :=
  pull_eval f _ v (all_mem c)

theorem global_id (x : (all X).total.H) : (global (ContinuousMap.id X)).h x = x := by
  obtain ⟨v,rfl⟩ := (all X).total.onto x
  rfl

theorem global_comp (f : C(X,Y)) (g : C(Y,Z)) (x : (all Z).total.H) :
    (global (g.comp f)).h x = (global f).h ((global g).h x) := by
  obtain ⟨v,rfl⟩ := (all Z).total.onto x
  rfl

theorem prism {f g : C(X,Y)} (h : f.Homotopic g) {n : ℕ} (c : Chain X n) (hc : fullBoundary X n c = 0) :
    ∃ t, mapping f n c - mapping g n c = boundary Y n t := by
  obtain ⟨H⟩ := h
  let p := Transport.ofMap f (A := ∅) (B := ∅) (fun _ e => e)
  let q := Transport.ofMap g (A := ∅) (B := ∅) (fun _ e => e)
  have he := Transport.relative_homotopy n H.toContinuousMap (fun _ _ e => e) p q H.apply_zero H.apply_one
  obtain ⟨v,hv⟩ := ((cycle_iff c).mpr hc).represents
  apply (bounds_iff _).mp
  rw [map_sub,sub_eq_zero]
  have hh := hv.map p
  rw [he] at hh
  exact hh.trans (hv.map q).symm

theorem homotopic {f g : C(X,Y)} (h : f.Homotopic g) : (global f).h = (global g).h := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (all Y).total.onto x
  apply ((all X).total.equality ((global f).z v) ((global g).z v)).mpr
  refine ((all X).range_iff ((global f).f v.val - (global g).f v.val)).mpr fun n c hc hz => ?_
  obtain ⟨t,ht⟩ := prism h c hz
  rw [eval_sub _ _ hc,global_eval,global_eval,← map_sub,ht]
  exact ((all Y).kernel v.val).mp v.prop _ _ (all_mem t)

theorem equivalence (e : ContinuousMap.HomotopyEquiv X Y) : Bijective (global e.toFun).h := by
  have hl (x) : (global e.invFun).h ((global e.toFun).h x) = x := by
    rw [← global_comp,homotopic e.right_inv,global_id]
  have hr (x) : (global e.toFun).h ((global e.invFun).h x) = x := by
    rw [← global_comp,homotopic e.left_inv,global_id]
  exact ⟨LeftInverse.injective hl,RightInverse.surjective hr⟩

end hHomo

/-!
## Continuous pullback on cohomology through the singular comparison
-/

section hTransfer

open Triangulating
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n p : ℕ}

def inside (U : Set X) : Map (ordinary U).total (all U).total :=
  pull (incl U) (fun _ σ _ x => (σ x).prop)

def internal (U : Set X) {k : ℕ} (σ : (ordinary U).pick k) : Simp U k :=
  ⟨fun x => ⟨σ.val x,σ.prop x⟩,σ.val.continuous.subtype_mk _⟩

theorem inside_bijective (U : Set X) : Bijective (inside U).f := by
  let p : (all U).Cochain → (ordinary U).Cochain :=
    fun v k σ => v k ⟨internal U σ,fun _ => mem_univ _⟩
  exact ⟨LeftInverse.injective (g := p) (fun v => rfl),RightInverse.surjective (g := p) (fun v => rfl)⟩

variable {F : Frame X m} {G : Frame Y n} {H : Frame Z p} {U : Set X} {V : Set Y} {W : Set Z}
  (a : Captures F U) (b : Captures G V) (c : Captures H W)

def identify : (active F.map U).total.H ≃ₗ[ℂ] (all U).total.H :=
  (LinearEquiv.ofBijective _ a.bijective).symm.trans
    (LinearEquiv.ofBijective _ ((inside U).bijective (inside_bijective U)))

theorem identify_eq (v : (ordinary U).total.H) : identify a ((comparison F.map U).h v) = (inside U).h v :=
  congrArg (inside U).h ((LinearEquiv.ofBijective _ a.bijective).symm_apply_apply v)

def induced (f : C(↥U,↥V)) : (active G.map V).total.H →ₗ[ℂ] (active F.map U).total.H :=
  (identify a).symm.toLinearMap.comp ((global f).h.comp (identify b).toLinearMap)

theorem induces (f : C(↥U,↥V)) (x) :
    identify a (induced a b f x) = (global f).h (identify b x) :=
  (identify a).apply_symm_apply _

theorem induced_comp (f : C(↥U,↥V)) (g : C(↥V,↥W)) (x) :
    induced a c (g.comp f) x = induced a b f (induced b c g x) := by
  apply (identify a).injective
  rw [induces,induces,induces,global_comp]

theorem induced_homotopic {f g : C(↥U,↥V)} (h : f.Homotopic g) : induced a b f = induced a b g := by
  unfold induced
  rw [homotopic h]

theorem induced_bijective (e : ContinuousMap.HomotopyEquiv U V) : Bijective (induced a b e.toFun) :=
  (identify a).symm.bijective.comp ((equivalence e).comp (identify b).bijective)

def sliced (f : C(X,Y)) (h : MapsTo f U V) : C(↥U,↥V) :=
  ⟨fun x => ⟨f x.val,h x.prop⟩,(f.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem natural (f : C(X,Y)) (h : MapsTo f U V)
    (e : Preserves (active F.map U) (active G.map V) f) :
    induced a b (sliced f h) = (pull f e).h := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := b.bijective.2 x
  let p := pull f (A := ordinary U) (B := ordinary V) (fun _ _ hσ z => h (hσ z))
  have he : (pull f e).h ((comparison G.map V).h y) = (comparison F.map U).h (p.h y) := by
    obtain ⟨v,rfl⟩ := (ordinary V).total.onto y
    rfl
  apply (identify a).injective
  rw [induces,identify_eq,he,identify_eq]
  obtain ⟨v,rfl⟩ := (ordinary V).total.onto y
  rfl

def inclusion {D : Set X} (h : U ⊆ D) : C(↥U,↥D) := sliced (ContinuousMap.id X) h

theorem induced_cut {D : Set X} (d : Captures F D) (h : U ⊆ D) :
    induced a d (inclusion h) = (cut F.map h).h :=
  natural a d (ContinuousMap.id X) h (active_le F.map U h)

end hTransfer

end
end SharpPeriods.Cochains
