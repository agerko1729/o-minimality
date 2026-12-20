module

public import PeriodRelativeBettiStrata.Products

@[expose] public section

/-!
# Joint product charts compatible with a relative subspace and all overlaps
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Geometric

open scoped BigOperators

open Set Topology Strata

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace B]

/-- Each chart is a product over the *whole* parameter space.
The charts can have different coordinate changes on different fibers.
Membership in the relative locus and in every other chart must be
independent of the parameter. -/
structure Atlas (u : X → B) (A : Set X) where
  count : ℕ
  model : Fin count → Type
  [topology : ∀ i, TopologicalSpace (model i)]
  map : ∀ i, B × model i → X
  embedding : ∀ i, IsOpenEmbedding (map i)
  covers : ∀ x, ∃ i, x ∈ range (map i)
  proj : ∀ i z, u (map i z) = z.1
  relative : ∀ i p q x, map i (p,x) ∈ A ↔ map i (q,x) ∈ A
  overlaps : ∀ i j p q x, map i (p,x) ∈ range (map j) ↔ map i (q,x) ∈ range (map j)

attribute [instance] Atlas.topology

variable {u : X → B} {A : Set X}

def Atlas.mapHomeo [TopologicalSpace Y] (F : Atlas u A) (v : Y → B) (D : Set Y) (e : X ≃ₜ Y)
    (hp : ∀ x, v (e x) = u x) (hd : ∀ x, x ∈ A ↔ e x ∈ D) : Atlas v D where
  count := F.count
  model := F.model
  map i := e ∘ F.map i
  embedding i := e.isOpenEmbedding.comp (F.embedding i)
  covers y := by
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨i,z,rfl⟩ := F.covers x
    exact ⟨i,z,rfl⟩
  proj i z := (hp _).trans (F.proj i z)
  relative i p q x := (hd _).symm.trans ((F.relative i p q x).trans (hd _))
  overlaps i j p q x := by
    simp only [range_comp,Function.comp_apply,e.injective.mem_set_image]
    exact F.overlaps i j p q x

def pos (f : X → Y) (g : B → Y) (z : Pull f g) := z.1.1

def locus (f : X → Y) (g : B → Y) (A : Set X) := {z : Pull f g | z.1.2 ∈ A}

abbrev Covered (f : X → Y) (g : B → Y) (A : Set X) := Atlas (pos f g) (locus f g A)

def Productive [TopologicalSpace Y] (f : X → Y) (A : Set X) (W : Set Y) :=
  ∀ (B : Type) [MetricSpace B] [ContractibleSpace B] (g : C(B,Y)),
    (∀ b, g b ∈ W) → Nonempty (Covered f g A)

theorem Productive.mono [TopologicalSpace Y] {f : X → Y} {V W : Set Y}
    (h : Productive f A W) (hv : V ⊆ W) : Productive f A V :=
  fun B _ _ g hg => h B g (fun b => hv (hg b))

end SharpPeriods.RelativeBetti.Geometric
