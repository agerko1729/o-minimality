module

public import PeriodCech.Split
public import PeriodCech.RegularGraph

@[expose] public section

/-!
# Complex regular maps as regular maps in real coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Boxes MvPolynomial
open Sphere (read write CSpace)

def realSet {n : ℕ} (X : Set (CSpace n)) : Set (Sphere.Space n) := read ⁻¹' X

variable {n p : ℕ} {X : Set (CSpace n)} {Y : Set (CSpace p)}

structure ComplexMap (X : Set (CSpace n)) (Y : Set (CSpace p)) where
  count : ℕ
  piece : Fin count → ComplexFraction n p
  landing : ∀ i x, x ∈ X → eval x (piece i).den ≠ 0 → (piece i).value x ∈ Y
  agrees : ∀ i j x, x ∈ X → eval x (piece i).den ≠ 0 → eval x (piece j).den ≠ 0 →
    (piece i).value x = (piece j).value x

namespace ComplexMap

variable (R : ComplexMap X Y)

def identifies (x : CSpace n) (y : CSpace p) :=
  ∃ i, eval x (R.piece i).den ≠ 0 ∧ (R.piece i).value x = y

def real : RegularMap (realSet X) (realSet Y) where
  count := R.count
  piece i := (R.piece i).real
  landing i x hx hi := by
    change read ((R.piece i).real.value x) ∈ Y
    rw [ComplexFraction.evaluates,Sphere.read_write]
    exact R.landing _ _ hx ((ComplexFraction.window _ _).mp hi)
  agrees i j x hx hi hj := by
    simp only [ComplexFraction.evaluates]
    exact congrArg write (R.agrees _ _ _ hx ((ComplexFraction.window _ _).mp hi) ((ComplexFraction.window _ _).mp hj))

theorem real_iff (x : realSet X) (y : realSet Y) :
    R.real.relation x y ↔ R.identifies (read x.val) (read y.val) := by
  change (∃ i, x.val ∈ (R.piece i).real.window ∧ (R.piece i).real.value x.val = y.val) ↔ _
  simp only [identifies,ComplexFraction.window,ComplexFraction.evaluates]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  exact ⟨fun h => (Sphere.read_write _).symm.trans (congrArg read h),
    fun h => (congrArg write h).trans (Sphere.write_read _)⟩

structure Bounded (d : ℕ) : Prop where
  count : R.count ≤ d
  nums : ∀ i r, ((R.piece i).num r).totalDegree ≤ d
  dens : ∀ i, (R.piece i).den.totalDegree ≤ d

theorem Bounded.real {R : ComplexMap X Y} {d N j : ℕ} (h : R.Bounded d)
    (hd : Size.Fits N j (d+d)) : R.real.Bounded N j := by
  refine ⟨(h.count.trans (Nat.le_add_right ..)).trans hd,fun i => ?_⟩
  have he := (R.piece i).bounded (h.nums i) (h.dens i)
  exact ⟨fun r => (he.num r).trans hd,he.den.trans hd⟩

end ComplexMap
end SharpPeriods.Cech
