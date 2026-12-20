module

public import PeriodPureTwoRows.Model

@[expose] public section

/-! # From the four curve rows to Betti and Hodge numbers -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureTwoRows
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration
open PureGraded PureSpan AlgebraicPairs DeRham
attribute [local instance] stepsAdd stepsModule AlgebraicBundleRelative.scalar
attribute [local instance] rowGroup rowModule kernelAdd kernelModule
attribute [local instance] overlapAdd overlapModule pairAdd pairModule lowAdd lowModule

variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
  (P : Rings K G) (k n : ℕ)

theorem vanishing : RowExact P k n ↔ Subsingleton (Horizontal P k n) := by
  let V := image P k n
  have eq (x : kernel P k n) : V.mkQ x = 0 ↔ ∃ z, drow P n z = x.val := by
    rw [←LinearMap.mem_ker,Submodule.ker_mkQ];rfl
  constructor
  · intro h
    have e (x : Horizontal P k n) : x = 0 := by
      obtain ⟨z,rfl⟩ := V.mkQ_surjective x
      obtain ⟨v,hv⟩ := h (place P n z.val) (homogeneous _ _ _ z.prop.1) z.prop.2
      exact (eq _).mpr ⟨row P n v,by rw [drow_eq,hv,read_place]⟩
    exact ⟨fun x y => (e x).trans (e y).symm⟩
  intro h x hx e
  have g : row P n x ∈ kernel P k n := by
    refine ⟨fun i t => ?_,show drow P n (row P n x) = 0 by rw [drow_eq,e]⟩
    change x i n = 0;rw [←hx,Rings.part,ite_eq_right t]
  obtain ⟨v,t⟩ := (eq ⟨_,g⟩).mp (h.elim _ _)
  exact ⟨place P n v,t⟩

def bettiNumber (g k : ℕ) := if k=1 then 2*g else if k=0 ∨ k=2 then 1 else 0

structure Counts (g : ℕ) : Prop where
  finite : ∀k,FiniteDimensional ℂ (P.H k)
  rank : ∀k,Module.finrank ℂ (P.H k) = bettiNumber g k
  forms : Module.finrank ℂ (PureForms.F P 1 1) = g
  top : PureForms.F P 2 1 = ⊤
  bottom : PureForms.F P 2 2 = ⊥

structure Table (g : ℕ) : Prop where
  finite : ∀ k n,FiniteDimensional ℂ (Horizontal P k n)
  h00 : Module.finrank ℂ (Horizontal P 0 0) = 1
  h01 : Module.finrank ℂ (Horizontal P 1 0) = g
  h10 : Module.finrank ℂ (Horizontal P 1 1) = g
  h11 : Module.finrank ℂ (Horizontal P 2 1) = 1
  zero : ∀ k n,1<n ∨ (k≠n ∧ k≠n+1) → RowExact P k n

variable {P} {g : ℕ} (H : Table P g)
open PureForms

include H in
theorem Table.counts (hs : (filtration P).Strict) : Counts P g := by
  have e (k) := from_rows P k hs (H.finite k)
  have h (k n) (t : 1<n ∨ (k ≠ n ∧ k ≠ n+1)) : Module.finrank ℂ (Horizontal P k n) = 0 := by
    have := (vanishing ..).mp (H.zero _ _ t)
    exact Module.finrank_zero_of_subsingleton
  refine ⟨e,?_,?_,?_,?_⟩
  · intro k;have := e k;rw [total P k hs]
    rcases k with _ | _ | _ | k
    · simp [bettiNumber,H.h00]
    · simp [Finset.sum_range_succ,bettiNumber,H.h01,H.h10,two_mul]
    · simp [Finset.sum_range_succ,bettiNumber,H.h11,h 2 0 (by omega),h 2 2 (by omega)]
    rw [bettiNumber,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact Finset.sum_eq_zero fun i _ => h _ _ (by omega)
  · have := e 1
    have t := contribution P 1 1 hs
    rw [H.h10,separated _ _ (p:=(↑(1:ℕ):ℤ)+1) (by omega),finrank_bot,add_zero] at t
    exact t
  · have t := H.zero 2 0 (by omega)
    exact (equal_steps _ ((row_exact ..).mpr t)).symm.trans (exhaustive _ _ le_rfl)
  have t := H.zero 2 2 (by omega)
  exact (equal_steps _ ((row_exact ..).mpr t)).trans (separated _ _ (by omega))

end SharpPeriods.PureTwoRows
