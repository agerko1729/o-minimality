module

public import PeriodTateVariation.Pairing
public import PeriodMixedFlags

@[expose] public section

/-!
# The two cuts at which the Hodge filtration jumps on a Tate grade
-/

noncomputable section

namespace SharpPeriods.TateVariation

open Set Function Filter AlgebraicGeometry GeometricPeriods
open scoped Classical ComplexOrder Schemes Topology
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ}


open AdmissibleBetti (Filtration Weights)
open HodgeWeights (Flag)
variable {W : Filtration P l} {c : Fin l → ℤ} (w : Weights W c) (h : Bounded w)
  (F : ℤ → Flag P) (a : ℕ → ℤ)

abbrev weight (a : ℕ → ℤ) (j : ℕ) := 2*a j
def T (W : Filtration P l) (F : ℤ → Flag P) (a : ℕ → ℤ) :=
  MixedFlags.betti (fun i x => W x i) F (fun i => a i.val)

structure Cuts (W : Filtration P l) (F : ℤ → Flag P) (a : ℕ → ℤ) : Prop where
  increasing : StrictMono (fun i : Fin l => a i.val)
  decreasing : Antitone F
  fills : ∀ x (i : Fin l),W x i.castSucc ⊔ (W x i.succ ⊓ F (a i.val) x)=W x i.succ
  drops : ∀ x (i : Fin l),W x i.succ ⊓ F (a i.val+1) x ≤ W x i.castSucc

theorem induced (p : Cuts W F a) (x : Schemes.Point S) (i : Fin l) (j : ℕ)
    (hj : j≤0+1) (v : high W i x) :
    v.val∈(T W F a).H x i j ↔ (low W i x).mkQ v∈(hodge w i h x).pure.tail j := by
  change v.val∈W x i.castSucc ⊔ (W x i.succ ⊓ F (a i.val+j) x) ↔ _
  rcases (show j=0 ∨ j=0+1 by omega) with rfl|rfl
  · rw [Nat.cast_zero,add_zero,p.fills,MixedStrictness.tail_first]
    exact iff_of_true v.property Submodule.mem_top
  rw [MixedStrictness.tail_last,Submodule.mem_bot]
  change v.val∈W x i.castSucc ⊔ (W x i.succ ⊓ F (a i.val+1) x) ↔ _
  rw [sup_eq_left.mpr (p.drops x i)]
  exact (Submodule.Quotient.mk_eq_zero (low W i x)).symm

theorem cls {x y : Schemes.Point S} (γ : Path x y) (i : Fin l) (v : MixedComparison.V P x)
    (hv : v∈high W i x) :
    (T W F a).cls y i (RelativeBetti.Monodromy.forms P γ v)=act w i γ ((T W F a).cls x i v) := by
  have e : RelativeBetti.Monodromy.forms P γ v∈(T W F a).high y i := (w.transport γ i.succ v).mpr hv
  rw [MixedComparison.Flags.cls,MixedComparison.Flags.cls,dite_eq_left e,
    dite_eq_left (show v∈(T W F a).high x i from hv)]
  rfl


end SharpPeriods.TateVariation
