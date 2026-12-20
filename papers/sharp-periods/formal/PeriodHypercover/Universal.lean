module

public import PeriodHypercover.Topology

@[expose] public section

/-!
# Compact lifting of all matching maps survives base change
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes

open Schemes FiniteSpace

namespace Change

variable {N m n : ℕ} {S T : Space} (D : Truncated N) (p : D.X 0 ⟶ S) (u : T ⟶ S)


variable {k} (hk : k ≤ N) (hn : n ≤ N)

abbrev Choices := {z : Point (D.X n) × (diagram D p u).Match hk n //
  D.faces hk hn z.1 = (projection D p u).toMatch z.2}

theorem consistent (z : Choices D p u hk hn) :
    z.val.1 ≫ D.toBase p hn = parameter D p u z.val.2 ≫ u := by
  let i := Nat.zero_le k
  let q := (diagram D p u).entry z.val.2.val i (zero n)
  have e : z.val.1 ≫ D.aug hn = q ≫ first D p u (Nat.zero_le N) :=
    congrArg (fun v : D.Match hk n => D.entry v.val i (zero n)) z.property
  change z.val.1 ≫ (D.aug hn ≫ p) = (q ≫ second D p u (Nat.zero_le N)) ≫ u
  rw [← Category.assoc,e,Category.assoc,Category.assoc,← eq',D.toBase_zero]

def fill (z : Choices D p u hk hn) : Point (Y D p u n) :=
  lift D p u hn z.val.1 (parameter D p u z.val.2) (consistent D p u hk hn z)

theorem continuous_fill : Continuous (fill D p u hk hn) := by
  let q : Choices D p u hk hn → Schemes.matching (D.toBase p hn) u :=
    fun z => ⟨(z.val.1,parameter D p u z.val.2),consistent D p u hk hn z⟩
  change Continuous (combine D p u hn ∘ q)
  apply (continuous_combine D p u hn).comp
  have a : Continuous (fun z : Choices D p u hk hn => z.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have b : Continuous (fun z : Choices D p u hk hn => z.val.2) :=
    continuous_snd.comp continuous_subtype_val
  exact (a.prodMk ((continuous_parameter D p u).comp b)).subtype_mk _

theorem faces_fill (z : Choices D p u hk hn) :
    (diagram D p u).faces hk hn (fill D p u hk hn z) = z.val.2 := by
  apply Subtype.ext
  funext j g
  let hj := Nat.le_of_lt_succ j.isLt
  let v := (diagram D p u).entry z.val.2.val hj g
  change fill D p u hk hn z ≫ arrow D p u (hj.trans hk) hn g = v
  apply ext D p u (hj.trans hk)
  · rw [Category.assoc,arrow_first,← Category.assoc,fill,lift_first]
    exact congrArg (fun x : D.Match hk n => D.entry x.val hj g) z.property
  · rw [Category.assoc,arrow_second,fill,lift_second]
    exact (same D p u z.val.2 hj g).symm

theorem lifts (h : Lifts (D.faces hk hn)) : Lifts ((diagram D p u).faces hk hn) := by
  intro x b hx
  let π := projection D p u
  obtain ⟨φ,y,a,hφ,hy,ha,he⟩ := h _ _ ((π.continuous_toMatch.tendsto b).comp hx)
  let z : ℕ → Choices D p u hk hn := fun i => ⟨(y i,x (φ i)),he i⟩
  let c : Choices D p u hk hn := ⟨(a,b),ha⟩
  have hz : Tendsto z atTop (𝓝 c) := tendsto_subtype_rng.mpr (hy.prodMk_nhds (hx.comp hφ.tendsto_atTop))
  exact ⟨φ,fill D p u hk hn ∘ z,fill D p u hk hn c,hφ,
    ((continuous_fill D p u hk hn).tendsto c).comp hz,faces_fill D p u hk hn c,
    fun i => faces_fill D p u hk hn (z i)⟩

theorem covers (h : D.Covers) : (diagram D p u).Covers :=
  fun j hj => lifts D p u _ _ (h j hj)

end Change

end SharpPeriods.Hypercover
