module

public import PeriodSpecializationCenter.Input
public import PeriodMixed.Lattice

@[expose] public section

/-!
# Reduction of a finite-dimensional differential module
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.WeylKatz

open SharpPeriods.Lattice Descent Horizontal.Principal Arithmetic SpecializationCenter AlgebraicBundleGrowth

variable {L M : Type} [Field L] [AddCommGroup M] [Module L M] {n r : ℕ}
  {D : Calculus L (Fin n)} (B : Connection D M) (E : Descent.Basis L M r)

abbrev Integral (T : Subring L) (v : M) : Prop := ∀ b, E v b ∈ T

def Divided (T : Subring L) (p : ℕ) (v : M) : Prop :=
  ∀ b, ∃ x ∈ T, E v b = (p : L) * x

def Closed (T : Subring L) : Prop :=
  ∀ i, (RowEquation.ofField D (B.matrix E) i).Closed T

theorem large_mem (v : L) : ∀ᶠ T in Spread.large L, v ∈ T :=
  Spread.include_elem v

theorem large_integral (v : M) : ∀ᶠ T in Spread.large L, Integral E T v :=
  Mixed.finite_vector E v

variable {B E} {T : Subring L} {v w : M}

theorem Integral.add (h : Integral E T v) (g : Integral E T w) : Integral E T (v + w) := by
  intro b
  rw [map_add]
  exact T.add_mem (h b) (g b)

theorem Integral.smul (h : Integral E T v) {a : L} (g : a ∈ T) : Integral E T (a • v) := by
  intro b
  rw [map_smul]
  exact T.mul_mem g (h b)

open Arithmetic.RowEquation

theorem Integral.iterate (h : Integral E T v) (s : Closed B E T) (i : Fin n) (m : ℕ) :
    Integral E T ((B.op i)^[m] v) := by
  let Y := ofField D (B.matrix E) i
  let z : Fin r → T := fun b => ⟨E v b, h b⟩
  intro b
  rw [B.eqn E i v m, show E v = send T.subtype z from rfl, ← (Y.inclusion (s i)).powers]
  exact (((Y.restrict (s i)).op ^ m) z b).property

/-- If a power of the p-curvature kills a vector, it kills any
scalar multiple for which the p-th derivative vanishes modulo p. -/
theorem divided_mul {p k : ℕ} (hp : p.Prime) (i : Fin n) (s : Closed B E T)
    (hv : Integral E T v) (h : Divided E T p ((B.op i)^[p*k] v))
    {q : Set L} {a : L} (hq : q ⊆ T) (ha : Detects D q a) :
    Divided E T p ((B.op i)^[p*k] (a • v)) := by
  let Y := ofField D (B.matrix E) i
  let z : Fin r → T := fun b => ⟨E v b, hv b⟩
  let b : T := ⟨a, (ha T hq).1⟩
  let Z := Y.restrict (s i)
  have hb := Detects.prime hq (s i).1 (x := b) ha hp
  have hz : send (residue T p) ((Z.op^(p*k)) z) = 0 := by
    have ho := (Y.inclusion (s i)).powers (p*k) z
    funext j
    obtain ⟨x,hx,ex⟩ := h j
    rw [B.eqn] at ex
    exact (residue_zero ..).mpr ⟨⟨x,hx⟩,Subtype.ext ((congrFun ho j).trans ex)⟩
  have hh : send (residue T p) ((Z.op^(p*k)) (b • z)) = 0 := by
    rw [(Z.reduction p).powers,send_smul,powers_smul hp (cast_zero T p) (Z.reduced p) hb,
      ← (Z.reduction p).powers,hz,smul_zero]
  intro j
  obtain ⟨x,hx⟩ := (residue_zero T p _).mp (congrFun hh j)
  have ho := (Y.inclusion (s i)).powers (p*k) (b • z)
  rw [send_smul] at ho
  rw [B.eqn,map_smul]
  exact ⟨x,x.2,(congrFun ho.symm j).trans (congrArg Subtype.val hx)⟩

end SharpPeriods.WeylKatz
