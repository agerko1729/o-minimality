module

public import PeriodHodgeIncidence.Variation

@[expose] public section

/-!
# Every rational Hodge comparison at a very general point persists over a connected domain
-/

noncomputable section

namespace SharpPeriods.HodgeIncidence

open Set Function Filter Matrix
open Hodge (Vec)
open scoped Classical Topology
set_option autoImplicit false
variable {a b n : ℕ} {D : Set ℂ}


open SaitoExact (RationalMap)
open RationalHodge (fractions)
open DeligneEquations (atom integer expand)
variable {L : Set (Vec a)} {K : Set (Vec b)}

theorem count (s : Hodge.Full L) (t : Hodge.Full K) : {f : Vec a →ₗ[ℂ] Vec b | RationalMap f L K}.Countable := by
  have := (WeightRetractions.count t).to_subtype
  obtain ⟨n,A,h⟩ := s
  let C := {f : Vec a →ₗ[ℂ] Vec b | RationalMap f L K}
  let T : C → Fin n → fractions K := fun f i => ⟨f.val (atom A i),f.prop (h.symm ▸ integer A i)⟩
  have v : Injective T := by
    intro f g e
    apply Subtype.ext
    have w (i) : f.val (atom A i)=g.val (atom A i) := congrArg Subtype.val (congrFun e i)
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := A.surjective x
    rw [←expand]
    simp only [map_sum,map_smul,w]
  exact v.countable

variable {ι : Type} (U : ι → Families a) (V : ι → Families b)
abbrev Steps (f : Vec a →ₗ[ℂ] Vec b) (z : ℂ) := ∀i,MapsTo f (U i z) (V i z)

theorem avoid (s : Hodge.Full L) (t : Hodge.Full K) (h : ∀i,Bundle D (U i)) (g : ∀i,Bundle D (V i))
    (d : IsPreconnected D) : ∃Z : Set ℂ,Z.Countable ∧
      ∀z∈D,z∉Z → ∀f,RationalMap f L K → Steps U V f z → ∀w∈D,Steps U V f w := by
  let C := {f : Vec a →ₗ[ℂ] Vec b | RationalMap f L K ∧ ¬∀z∈D,Steps U V f z}
  have : Countable C := (count s t).mono (show C⊆_ from fun _ v => v.1)
  let Bad (f : C) := {z∈D | Steps U V f.val z}
  have w (f : C) : (Bad f).Countable := by
    have u := f.prop.2
    unfold Steps at u
    push Not at u
    obtain ⟨z,k,i,v⟩ := u
    rcases dichotomy (h i) d (g i) f.val with m | m
    · exact (v (m z k)).elim
    apply m.mono
    exact fun _ j => ⟨j.1,j.2 _⟩
  refine ⟨⋃f,Bad f,countable_iUnion w,fun z j r f m y => ?_⟩
  by_contra n
  exact r (mem_iUnion_of_mem (⟨f,m,n⟩:C) ⟨j,y⟩)


end SharpPeriods.HodgeIncidence
