module

public import PeriodPureDegeneration.Rows
public import PeriodFiniteHodge.TypeZero
public import PeriodMixedStrictness.Graded

@[expose] public section

/-! # Polarization and opposition for the form filtration with diagonal Hodge numbers -/

noncomputable section

open Set Function
open scoped Classical ComplexOrder
namespace SharpPeriods.PureDegeneration
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne
open Hodge.Decomposition
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {L : Set V} (h : Hodge.Full L) (k : ℕ) (G : ℤ → Submodule ℂ V)
/-- A polarized Hodge structure with prescribed weight, integral
lattice, real structure and Hodge filtration. The bilinear
form need not be unimodular. -/
structure Polarized where
  depth : ℕ
  shift : ℤ
  weight : 2 * shift + depth = k
  H : HodgeStructure V depth
  real : H.conjugate = RationalHodge.conjugate h
  integral : ∀ a ∈ L, ∀ b ∈ L, H.B a b ∈ RationalHodge.ZC
  steps : ∀ p, G p = H.pure.tail (MixedStrictness.level depth shift p)

def Opposed := ∀ p, IsCompl (G p) ((G ((k:ℤ)+1-p)).comap (RationalHodge.conjugate h))

theorem Polarized.opposed {h k G} (A : Polarized (V:=V) (L:=L) h k G) : Opposed h k G := by
  intro p
  rw [A.steps,A.steps,←A.real]
  apply MixedStrictness.opposed
  have := A.weight
  unfold MixedStrictness.level
  omega

theorem diagonal_polarized (m : ℕ) (hg : ∀ p,G p = if p ≤ m then ⊤ else ⊥) :
    Nonempty (Polarized h (2*m) G) := by
  obtain ⟨B,b⟩ := FiniteHodge.exists_form h
  refine ⟨⟨0,m,by omega,FiniteHodge.pure b,rfl,b.integral,?_⟩⟩
  intro p
  rw [hg]
  split
  · rw [show MixedStrictness.level 0 m p = 0 by unfold MixedStrictness.level; omega,
      MixedStrictness.tail_first]
  rw [show MixedStrictness.level 0 m p = 0+1 by unfold MixedStrictness.level; omega,
    MixedStrictness.tail_last]

def zero [Subsingleton V] : HodgeStructure V k where
  conjugate := RationalHodge.conjugate h
  invol := RationalHodge.involution h
  B := 0
  real _ _ := by simp
  symmetric _ _ := by simp
  H _ := ⊤
  spans := iSup_const
  conjugation _ _ _ := Submodule.mem_top
  pairs _ _ _ _ _ _ _ := rfl
  positive _ _ _ e := (e (Subsingleton.elim _ _)).elim

def empty [Subsingleton V] : Polarized h k G where
  depth := k
  shift := 0
  weight := by simp
  H := zero h k
  real := rfl
  integral _ _ _ _ := Submodule.zero_mem _
  steps _ := Subsingleton.elim _ _

variable {C : System} {P : Grade C} {F : Filtration P}

/-- Transporting a diagonal filtration through any comparison
isomorphism gives a canonical Hodge filtration of Tate type.
The polarization can be chosen integral. -/
theorem polarizable (hf : Diagonal F) (hb : F.Bounded k) (e : P.H k ≃ₗ[ℂ] V) :
    Nonempty (Polarized h k (fun p => (F.on k p).map e.toLinearMap)) := by
  obtain ⟨m,rfl | rfl⟩ : ∃ m, k = 2*m ∨ k = 2*m+1 := ⟨k/2,by omega⟩
  · apply diagonal_polarized
    intro p
    rw [diagonal_shape _ hf hb]
    simp only [show 2*p ≤ (↑(2*m):ℤ) ↔ p ≤ m by omega]
    split
    · rw [Submodule.map_top,LinearMap.range_eq_top.mpr e.surjective]
    exact Submodule.map_bot _
  have := odd _ hf hb
  have : Subsingleton V := ⟨fun v w => e.symm.injective (Subsingleton.elim _ _)⟩
  exact ⟨empty ..⟩

theorem one_piece {n : ℕ} (D : Pure V n) (i : Fin (n+1)) :
    D.H i = D.tail i.val ⊓ MixedStrictness.head D (i.val+1) := by
  have ht : D.H i ≤ D.tail i.val := le_iSup₂ (f := fun j (_ : i.val ≤ j.val) => D.H j) i le_rfl
  have hh : D.H i ≤ MixedStrictness.head D (i.val+1) :=
    le_iSup₂ (f := fun j (_ : j.val < i.val+1) => D.H j) i (by omega)
  have hg : MixedStrictness.head D (i.val+1) ≤ D.H i ⊔ MixedStrictness.head D i.val := by
    refine iSup_le fun j => iSup_le fun e => ?_
    by_cases eq : j = i
    · subst j; exact le_sup_left
    exact (le_iSup₂ (f := fun j (_ : j.val < i.val) => D.H j) j (by omega)).trans le_sup_right
  refine le_antisymm (le_inf ht hh) fun x hx => ?_
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (hg hx.2)
  have eb : b ∈ D.tail i.val := by
    simpa only [add_sub_cancel_left] using (D.tail i.val).sub_mem hx.1 (ht ha)
  rw [Submodule.disjoint_def.mp (MixedStrictness.pure_disjoint D i.val) _ eb hb,add_zero]
  exact ha

/-- The summands depend only on the filtration and integral
real structure. There may be many choices of polarization. -/
theorem Polarized.pieces {h k G} (A : Polarized (V:=V) (L:=L) h k G) (i : Fin (A.depth+1)) :
    A.H.H i = G (A.shift+i.val) ⊓ (G (k-(A.shift+i.val))).comap (RationalHodge.conjugate h) := by
  have := A.weight
  rw [A.steps,A.steps,← A.real,show MixedStrictness.level A.depth A.shift (A.shift+i.val) = i.val
    by unfold MixedStrictness.level; omega, MixedStrictness.reverse A.H (i.val+1) _ (by
      unfold MixedStrictness.level; omega)]
  exact one_piece A.H.pure i

theorem Polarized.rational {h k G} (A : Polarized (V:=V) (L:=L) h k G)
    (x : V) (hx : x ∈ RationalHodge.fractions L) (y : V) (hy : y ∈ RationalHodge.fractions L) :
    ∃ c : ℚ, A.H.B x y = c := by
  obtain ⟨m,hm,hx⟩ := hx
  obtain ⟨n,hn,hy⟩ := hy
  obtain ⟨c,hc⟩ := A.integral _ hx _ hy
  change (c:ℂ) = A.H.B (m • x) (n • y) at hc
  rw [← Nat.cast_smul_eq_nsmul ℂ,← Nat.cast_smul_eq_nsmul ℂ,map_smul A.H.B,LinearMap.smul_apply,map_smul] at hc
  refine ⟨(c:ℚ)/(m*n),?_⟩
  push_cast
  apply (eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hn.ne'))).mpr
  rw [hc]
  simp only [smul_eq_mul]
  ring

end SharpPeriods.PureDegeneration
