module

public import PeriodSaitoDetection
public import PeriodDeligneSubquotient

@[expose] public section

/-!
# Recognizing the unique rational filtrations along injections and surjections
-/

noncomputable section

namespace SharpPeriods.SaitoPresentations

open Set Function AlgebraicGeometry GeometricPeriods DeligneGeometry
open MixedSubobjects (ofMixed)
open DeligneStrata (Structure Variation)
open DeligneSystems (Realized Admissible Identifies index)
open DeligneSubquotient (Has Both)
open DeligneDescentFlags (Maps)
open BoundaryProjection (Map)
open DeligneInjection (Into)
open SaitoExact (RationalMap pull push)
open scoped Schemes Classical
set_option autoImplicit false
variable {S : Schemes.Space} [Smooth S.hom] {P Q R : Pair S}
  {M : Structure P} {N : Structure Q} {B : Structure R} {d l t m : ℕ}

variable {V E U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup U] [Module ℂ U] {L : Set V} {K : Set E} {J : Set U}
  {X : Mixed L} {Y : Mixed K} {Z : Mixed J} {f : V →ₗ[ℂ] E} {g : E →ₗ[ℂ] U}

theorem induced (v : X.Maps Y f) (e : Injective f) : X.W=pull f Y.W ∧ X.F=pull f Y.F := by
  have h (P : Submodule ℂ V) (Q : Submodule ℂ E) (t : P.map f=Q⊓f.range) : P=Q.comap f := by
    rw [←Submodule.comap_map_eq_of_injective e P,t,Submodule.comap_inf]
    exact inf_eq_left.mpr (fun x _ => ⟨x,rfl⟩)
  exact ⟨funext fun p => h _ _ (v.strict p).2,funext fun p => h _ _ (v.strict p).1⟩

theorem projected (v : X.Maps Y f) (e : Surjective f) : Y.W=push f X.W ∧ Y.F=push f X.F := by
  have h (p) := v.strict p
  simp only [LinearMap.range_eq_top.mpr e,inf_top_eq] at h
  exact ⟨funext fun p => (h p).2.symm,funext fun p => (h p).1.symm⟩

theorem sub (s : Hodge.Full L) (p : RationalMap f L K) (e : Injective f) :
    (ofMixed Y).Sub f.range ↔ ∃! X : Mixed L,X.Maps Y f := by
  constructor
  · intro q
    let X := SaitoExact.substructure f s Y p e q
    exact ⟨X,⟨p,fun _ => le_rfl,fun _ => le_rfl⟩,fun _ m => Mixed.independent m.weight m.hodge⟩
  rintro ⟨_,h,_⟩
  exact (MixedSubobjects.mixed h).range

theorem quotient (s : Hodge.Full K) (p : RationalMap f L K) (e : Surjective f) :
    (ofMixed X).Sub f.ker ↔ ∃! Y : Mixed K,X.Maps Y f := by
  constructor
  · intro q
    let Y := SaitoExact.factor f s X p e q
    refine ⟨Y,⟨p,fun _ => Submodule.le_comap_map _ _,fun _ => Submodule.le_comap_map _ _⟩,fun _ m => Eq.symm ?_⟩
    exact Mixed.independent (fun k => Submodule.map_le_iff_le_comap.mpr (m.weight k))
      (fun k => Submodule.map_le_iff_le_comap.mpr (m.hodge k))
  rintro ⟨_,h,_⟩
  exact (MixedSubobjects.mixed h).kernel

theorem factor (s : Hodge.Full K) (p : RationalMap f L K) (q : RationalMap g K J)
    (a : Surjective f) (b : Injective g) (m : X.Maps Z (g.comp f)) :
    ∃! Y : Mixed K, X.Maps Y f ∧ Y.Maps Z g := by
  have r : (g.comp f).range=g.range := by rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr a,Submodule.map_top]
  obtain ⟨Y,t,u⟩ := (sub s q b).mp (r ▸ (MixedSubobjects.mixed m).range)
  obtain ⟨w,h⟩ := induced t b
  refine ⟨Y,⟨⟨p,?_,?_⟩,t⟩,fun B j => u B j.2⟩
  · rw [w]; exact m.weight
  rw [h]; exact m.hodge


end SharpPeriods.SaitoPresentations
