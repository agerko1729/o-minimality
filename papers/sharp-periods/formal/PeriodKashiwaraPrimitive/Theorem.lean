module

public import PeriodKashiwaraPrimitive.Radical

@[expose] public section

/-!
# Primitive decomposition for the relative monodromy filtration of a mixed Hodge limit
-/

noncomputable section

namespace SharpPeriods.KashiwaraPrimitive

open Function Set Module
open MixedSubobjects (System Maps ofMixed)
open DeligneGeometry (Mixed)
open scoped Classical ComplexOrder
set_option autoImplicit false
variable {V : Type} [AddCommGroup V] [Module ℂ V] (H : System V) (A B : Submodule ℂ V)
  (c : ℤ) (N : End ℂ V) (j : ℕ)


structure Decomposition : Prop where
  sub : H.Sub (primitive H A B c N j)
  base : H.Sub (below H A B (c+j))
  contains : below H A B (c+j)≤primitive H A B c N j
  types : (⨆ p,hodge H A B c N j p)=primitive H A B c N j
  independent : ∀ p,hodge H A B c N j p⊓(⨆ q : {q : ℤ // q≠p},hodge H A B c N j q)≤below H A B (c+j)
  sum : primitive H A B c N j ⊔ image H B c N j=layer H B (c+j)
  intersection : primitive H A B c N j⊓image H B c N j≤below H A B (c+j)
  filtered : ∀ s p,H.F s p⊓layer H B (c+j)=H.F s p⊓primitive H A B c N j ⊔ (H.F s (p+1)⊓layer H B (c+j+2)).map N

variable {H A B c N}
theorem Data.decompose (t : Data H A B N) (u : Lefschetz H A B c N) : Decomposition H A B c N j :=
  ⟨t.primitive_sub _ _,t.below_sub _,t.contains _ _,t.span_types _ _,t.independent_types _ _,
    t.decomposition j u,t.separate j u,t.filtered j u⟩

structure Claims : Prop where
  primitives : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (H : System V) (A B : Submodule ℂ V)
    (c : ℤ) (N : End ℂ V),Data H A B N → Lefschetz H A B c N → ∀ j,Decomposition H A B c N j
  radical : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (U D : Submodule ℂ V) (P : ℤ → Submodule ℂ V) (q : V → V → ℂ),
    (⨆ p,P p)=U → (∀ x∈U,∀ y∈U,∀ z∈U,q (x+y) z=q x z+q y z) →
    (∀ p r,p≠r → ∀ x∈P p,∀ y∈P r,q x y=0) → (∀ p,∀ x∈P p,q x x=0 → x∈D) →
    ∀ x∈U,(∀ y∈U,q x y=0) → x∈D

theorem verified : Claims := ⟨fun _ _ _ _ _ t v i => t.decompose i v,fun _ _ _ _ a b d m _ => detects a b d m⟩


end SharpPeriods.KashiwaraPrimitive
