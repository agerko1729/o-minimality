module

public import PeriodRelativeBettiMotion.Match
public import PeriodRelativeBettiLocal.Stable
public import PeriodMarkedLine.Basic

@[expose] public section

/-!
# Moving poles and marks over an arbitrary topological base
-/

noncomputable section

namespace SharpPeriods.MarkedMotion

open Set Function CategoryTheory Filter MarkedLine RelativeBetti
open scoped Topology
set_option autoImplicit false

variable {S : Type} [TopologicalSpace S] {n m : ℕ}


structure Family (S : Type) [TopologicalSpace S] (n m : ℕ) where
  a : S → Fin n → ℂ
  b : S → Fin (m+1) → ℂ
  poles : ∀ i,Continuous (fun x => a x i)
  marks : ∀ j,Continuous (fun x => b x j)
  distinct : ∀ x,Distinct (a x) (b x)

namespace Family
variable (F : Family S n m)

abbrev bundle : Cycles.Transport.Bundle S ℂ := ⟨fun x => domain (F.a x),fun x => {z | ∃ j,z=F.b x j}⟩
abbrev space := RelativeBetti.Family.ofBundle F.bundle

theorem pair (x : S) : F.space.pair x=MarkedLine.pair (F.a x) (F.b x) := rfl

def label (x : S) : Fin (m+1) ⊕ Fin n → ℂ := Sum.elim (F.b x) (F.a x)

theorem continuous (i : Fin (m+1) ⊕ Fin n) : Continuous (fun x => F.label x i) :=
  match i with
  | .inl j => F.marks j
  | .inr j => F.poles j

theorem injective (x : S) : Injective (F.label x) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl ((F.distinct x).marks h)
  · exact ((F.distinct x).avoids _ _ h).elim
  · exact ((F.distinct x).avoids _ _ h.symm).elim
  exact congrArg Sum.inr ((F.distinct x).poles h)

def points (x : S) := Finset.univ.image (F.label x)

theorem mem (x : S) (i : Fin (m+1) ⊕ Fin n) : F.label x i∈F.points x :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem tracks : Motion.Tracks F.points where
  upper x p h := by
    have t : ∀ᶠ y in 𝓝 x,∀ i,p (F.label y i) :=
      eventually_all.mpr fun i => (F.continuous i).continuousAt.eventually (h _ (F.mem x i))
    filter_upwards [t] with y hy z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact hy i
  lower x z hz p h := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact ((F.continuous i).continuousAt.eventually h).mono fun y t => ⟨_,F.mem y i,t⟩

end Family


end SharpPeriods.MarkedMotion
