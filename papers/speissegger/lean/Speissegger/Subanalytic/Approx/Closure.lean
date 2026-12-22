module

public import Speissegger.Subanalytic.Approx.Superpose
public import Speissegger.Subanalytic.Approx.Resolve
public import Speissegger.Subanalytic.Approx.Unit

/-! # Algebra closure, including possible cancellations in sums -/

@[expose] public section
noncomputable section
open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {v f g : X → ℝ}

namespace Approx
open Hilbert16.Interior


lemma Shared.add {D : Coordinate K v} (H : Shared D f) (L : Shared D g)
    (h : Approximable K v) (he : ∀ᶠ x in p.u, |L.G x| ≤ |H.G x|) :
    Represented K v (f+g) := by
  rcases K.either H.gain with hz | hn
  · have hu : Represented K v g := ⟨L.data⟩
    refine hu.congr ?_
    filter_upwards [hz,H.identity] with x hz he
    simp [he,hz]
  obtain ⟨a,ha⟩ := K.divided H.gain L.gain he
  let B := Kernel.base K D.y (K.div L.gain H.gain) ha
  let A := H.A.add (B.mul L.A)
  refine ((Kernel.resolve D A h).gain H.gain).congr ?_
  filter_upwards [hn,H.identity,L.identity] with x hn hf hg
  change H.G x * (H.A.eval D.z x + L.G x / H.G x * L.A.eval D.z x) = f x + g x
  rw [hf,hg,mul_add,← mul_assoc,mul_div_cancel₀ _ hn]

theorem Represented.add (h : Approximable K v) (hf : Represented K v f) (hg : Represented K v g) :
    Represented K v (f+g) := by
  obtain ⟨D,H,L⟩ := pair h hf hg
  let A := H.some
  let B := L.some
  by_cases he : ∀ᶠ x in p.u, |B.G x| ≤ |A.G x|
  · exact A.add B h he
  rw [add_comm]
  exact B.add A h ((Ultrafilter.eventually_not.mpr he).mono fun _ hh => le_of_not_ge hh)

theorem Represented.comp {ι : Type} [Fintype ι] (h : Approximable K v)
    {f : X → ι → ℝ} {a : ι → ℝ} {F : (ι → ℝ) → ℝ}
    (hf : ∀ i, Represented K v (fun x => f x i)) (ha : Tendsto f p.l (𝓝 a))
    (hF : AnalyticAt ℝ F a) : Represented K v (F ∘ f) := by
  obtain ⟨D,A,he⟩ := superpose h hf ha hF
  exact (Kernel.resolve D A h).congr he.symm

end Approx
end Speissegger.Subanalytic
