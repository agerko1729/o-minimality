module

public import PeriodCech.Differential
public import PeriodDiagram.Periods

@[expose] public section

/-!
# Cohomologous forms have the same absolute and relative periods
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN MeasureTheory Filter

variable {G : Diagram.Shape} {a k n N : ℕ} {B : Diagram.Bundle G (RealSpace a)}
  {F : Diagram.Coordinates B}

theorem differential_cycle {D : Diagram.System G} (L : D.Cochain) (x : D.cycles k) :
    ∑ n ∈ Finset.range (k+1), ∑ j, L.check n j (x.val n j) = 0 := by
  have hz : x.val (k+1) = 0 := funext (fun j => x.2.1 _ j (by omega))
  have he := L.telescope k x.val
  rw [Finset.sum_range_succ,show D.diff x.val = 0 from x.2.2,hz] at he
  simpa only [map_zero,Diagram.System.Cochain.column,Pi.zero_apply,Finset.sum_const_zero,add_zero] using he

namespace Cohomologous

variable {t : RealSpace a} {ω η θ : Diagram.Forms F}
  {V : Set (RealSpace a)} (hf : F.Maps V N) (ht : t ∈ V)
  (h : Cohomologous t k ω η θ) {j : G.Node} (hn : n+G.level j = k)
  {σ : Simp ((B.fiber t).X j) n} (hσ : σ ∈ tame (F.place t j) n)

include hf ht h in
theorem cycle (x : (B.fiber t).cycles k) (hx : F.Tame t x.val) :
    (ω.cochain t).total k x.val = (η.cochain t).total k x.val := by
  have he (l i) : ω.cochain t l i (x.val l i) - η.cochain t l i (x.val l i) =
      (θ.cochain t).check l i (x.val l i) := by
    by_cases hl : l+G.level i = k
    · exact supported_ext (fun _ hu => difference_atom hf ht h hl hu) (hx l i)
    rw [x.2.1 l i hl,map_zero,map_zero,map_zero,sub_self]
  apply sub_eq_zero.mp
  change (∑ l ∈ Finset.range (k+1), ∑ i, ω.cochain t l i (x.val l i)) -
    (∑ l ∈ Finset.range (k+1), ∑ i, η.cochain t l i (x.val l i)) = 0
  simp only [← Finset.sum_sub_distrib,he]
  exact differential_cycle (θ.cochain t) x

include hf ht h in
theorem evaluates (v : (B.fiber t).H k → ℂ) :
    ω.Evaluates t k v ↔ η.Evaluates t k v :=
  ⟨fun hv x hx => (hv x hx).trans (cycle hf ht h x hx),
   fun hv x hx => (hv x hx).trans (cycle hf ht h x hx).symm⟩

theorem equal (P : Diagram.Geometry B k N) (hp : t ∈ P.valid)
    {u v : (B.fiber t).H k → ℂ} {α β γ : Diagram.Forms P.coords}
    (hh : Cohomologous t k α β γ) (hu : α.Evaluates t k u) (hv : β.Evaluates t k v) : u = v := by
  funext y
  obtain ⟨x,hx,rfl⟩ := (P.maps.support hp).lift_class (P.cancel t hp) (P.shift t hp).some y
  have hx' := (P.maps.all_iff hp _).mp hx
  exact ((evaluates P.maps hp hh _).mp hu x hx').trans (hv x hx').symm

end Cohomologous
end SharpPeriods.Cech
