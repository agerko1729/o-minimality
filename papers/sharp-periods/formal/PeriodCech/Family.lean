module

public import PeriodCech.Cover
public import PeriodCycles.Path

@[expose] public section

/-!
# Finite relatively open covers of a family and its pullback along any path
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open Transport

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {m : ℕ}

/-- A finite relatively open cover of a family, specified
just over the slots in use. There is no condition on its
restriction to the relative subspace. -/
structure Family (B : Bundle S X) (U : Set S) (m : ℕ) where
  charts : S → Fin m → Set X
  isOpen : ∀ i, IsOpen {z : B.total U | z.val.2 ∈ charts z.val.1 i}
  covers : ∀ s ∈ U, ∀ x ∈ B.locus s, ∃ i, x ∈ charts s i

namespace Family

variable {B : Bundle S X} {U : Set S} (F : Family B U m)

def vertex (t : S) : Vertex m → Set X := Fin.cons (B.boundary t) (F.charts t)

def locus (i : Index m) (t : S) := {x | x ∈ B.locus t ∧ ∀ a ∈ setAt i, x ∈ F.vertex t a}

theorem locus_mono {i j : Index m} (h : Adj i j) (t : S) : F.locus j t ⊆ F.locus i t :=
  fun _ hx => ⟨hx.1,fun _ hi => hx.2 _ (h.subset hi)⟩

def onFiber {s : S} (hs : s ∈ U) : Cover (B.space s) m where
  opens i := {x | x.val ∈ F.charts s i}
  isOpen i := by
    let u : C(B.space s,B.total U) := ⟨fun x => ⟨(s,x.val),hs,x.2⟩,
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
    exact (F.isOpen i).preimage u.continuous
  covers x := F.covers _ hs _ x.2

def relative (B : Bundle S X) (s : S) := {x : B.space s | x.val ∈ B.boundary s}

theorem intersection_fiber {s : S} (hs : s ∈ U) (i : Index m) (x : B.space s) :
    x ∈ (F.onFiber hs).intersection (relative B s) i ↔ x.val ∈ F.locus i s := by
  have h (j : Vertex m) : x ∈ (F.onFiber hs).part (relative B s) j ↔ x.val ∈ F.vertex s j := by
    refine Fin.cases ?_ (fun a => ?_) j <;> simp [Cover.part,vertex,relative,onFiber]
  simp only [Cover.intersection,locus,mem_ofPred_eq,h,x.2,true_and]

variable {s t : S} (γ : Path s t) (hγ : ∀ i, γ i ∈ U)

def onPath : Cover (B.along γ) m where
  opens i := {x | x.val.2 ∈ F.charts (γ x.val.1) i}
  isOpen i := by
    let u : C(B.along γ,B.total U) := ⟨fun x => ⟨(γ x.val.1,x.val.2),hγ _,x.2⟩,
      ((γ.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
    exact (F.isOpen i).preimage u.continuous
  covers x := F.covers _ (hγ _) _ x.2

def relativePath (B : Bundle S X) := {x : B.along γ | x.val.2 ∈ B.boundary (γ x.val.1)}

theorem intersection_path (i : Index m) (x : B.along γ) :
    x ∈ (F.onPath γ hγ).intersection (relativePath γ B) i ↔ x.val.2 ∈ F.locus i (γ x.val.1) := by
  have h (j : Vertex m) : x ∈ (F.onPath γ hγ).part (relativePath γ B) j ↔ x.val.2 ∈ F.vertex (γ x.val.1) j := by
    refine Fin.cases ?_ (fun a => ?_) j <;> simp [Cover.part,vertex,relativePath,onPath]
  simp only [Cover.intersection,locus,mem_ofPred_eq,h,x.2,true_and]

end Family
end SharpPeriods.Cech
