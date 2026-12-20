module

public import PeriodPureMoving.Labels

@[expose] public section

/-! # Local paths of maps preserving both the marks and their complement -/

noncomputable section
open Set Function Filter CategoryTheory
open scoped Classical Topology
namespace SharpPeriods.PureMoving
open PureMarks PureDisk PureIndex PureMeridian
open PureLogarithm (coord)
variable {X:TopCat.{0}} {x y:X} {A:Atlas X}
variable {S:Type} [TopologicalSpace S] {p:S}

open unitInterval
variable {q:S}
structure Motion (D:S→Set X)(γ:Path p q) where
  f:C(I×X,X)
  fixed:∀w,f (0,w)=w
  marks:∀i w,f (i,w)∈D p ↔ w∈D (γ i)

def Local (D:S→Set X):= ∀p,∃U∈𝓝 p,∀q (γ:Path p q),range γ⊆U→Nonempty (Motion D γ)

theorem local_ [T2Space X][CompactSpace X]{ι:Type}[Fintype ι](A:Atlas X)(c:Labels S X ι)
    (k:∀p,Injective (fun j=>c j p)):Local (fun p=>range (fun j=>c j p)):=by
  intro p
  obtain ⟨g,l,t⟩:=move A (k p)
  refine ⟨_,t,fun q γ h=>?_⟩
  let w:I×X→S×X:=fun z=>(γ z.1,z.2)
  have b:Continuous w:=(γ.continuous.comp continuous_fst).prodMk continuous_snd
  have e:Continuous (g ∘ w):=continuous_iff_continuousAt.mpr (fun z=>
    (h (mem_range_self z.1) z.2).1.comp_of_eq b.continuousAt rfl)
  refine ⟨⟨⟨g ∘ w,e⟩,fun z=>?_,fun i z=>?_⟩⟩
  · change g (γ 0,z)=z
    rw [γ.source,l]
  have j:∀a,g (γ i,z)=c a p ↔ z=c a (γ i):=(h (mem_range_self i) z).2
  exact ⟨fun ⟨a,r⟩=>⟨a,((j a).mp r.symm).symm⟩,fun ⟨a,r⟩=>⟨a,((j a).mpr r.symm).symm⟩⟩

structure Claims :Prop where
  curves:∀{S:Type}[TopologicalSpace S]{X:TopCat.{0}}[T2Space X][CompactSpace X]
    {ι:Type}[Fintype ι](_A:Atlas X)(c:Labels S X ι),
    (∀p,Injective (fun j=>c j p))→Local (fun p=>range (fun j=>c j p))

theorem verified :Claims :=⟨fun A c k=>local_ A c k⟩
end SharpPeriods.PureMoving
