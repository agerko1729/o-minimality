module

public import PeriodMarkedLine.Paths
public import PeriodPuncturePeriods.Primitive

@[expose] public section

/-!
# Integral generation by the marked arcs and individual circles
-/

noncomputable section

namespace SharpPeriods.MarkedLine

open Set Function CategoryTheory
set_option autoImplicit false

variable {n m : ℕ} (a : Fin n → ℂ) (b : Fin (m+1) → ℂ)

open PathCocycles (Arc)
open PuncturePeriods (Radius turn)
variable {a b} (h : Distinct a b)
namespace Cuts
variable {h} (s : Cuts h)

theorem detects : PathHomology.Detects (pair a b) s.arc := by
  intro G _ u hu e
  obtain ⟨v,hv⟩ := PuncturePeriods.primitive hu.closed h.poles s.radius (fun i => e (.inr i))
  have q (j : Fin (m+1)) : v (h.mark j)=v (h.mark 0) := by
    refine Fin.cases rfl (fun k => ?_) j
    have p := (hv (s.arc (.inl k))).symm.trans (e (.inl k))
    change v (s.rays k 1)-v (s.rays k 0)=0 at p
    rw [(s.rays k).target,(s.rays k).source] at p
    exact sub_eq_zero.mp p
  refine ⟨fun x => v x-v (h.mark 0),fun p => ?_,?_⟩
  · exact (hv p).trans (sub_sub_sub_cancel_right _ _ _).symm
  rw [marked,← h.range]
  rintro _ ⟨j,rfl⟩
  exact sub_eq_zero.mpr (q j)

theorem spans (R : Type) [CommRing R] : Submodule.span R (range (s.cycle R))=⊤ :=
  PathHomology.generate (pair a b) R _ _ s.detects

theorem ext (u v : RelativeBetti.Cohomology (pair a b) 1)
    (e : ∀ i,u (s.cycle ℂ i)=v (s.cycle ℂ i)) : u=v := by
  have t : ⊤ ≤ (u-v).ker := by
    refine (s.spans ℂ).ge.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    exact sub_eq_zero.mpr (e i)
  exact LinearMap.ext fun x => sub_eq_zero.mp (t (x:=x) Submodule.mem_top)

end Cuts


end SharpPeriods.MarkedLine
