module

public import PeriodKashiwaraNumbers.Original
public import PeriodFiniteHodge.TypeZero
public import PeriodFiniteHodge.Lattice
public import PeriodMixedFlags.Dimension

@[expose] public section

/-!
# Recovering numerical symmetry from the integral real structure
-/

noncomputable section

namespace SharpPeriods.KashiwaraNumbers

open Set Function DeligneGeometry
open Deligne (Flags)
open scoped Classical
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V]
open KashiwaraLimit (Shift Horizontal grade restrict flags)
open Module (finrank)
variable [FiniteDimensional ℂ V]


open RationalHodge (Rational conjugate)
variable {K : Set V} (h : Hodge.Full K) (U A : Submodule ℂ V)

omit [FiniteDimensional ℂ V] in
theorem real (q : Rational K U) : U.comap (conjugate h)=U := by
  have f (x : V) (hx : x∈U) : conjugate h x∈U := by
    rw [RationalHodge.restricts h U q ⟨x,hx⟩]
    exact Subtype.prop _
  exact le_antisymm (fun x hx => (RationalHodge.involution h x) ▸ f _ hx) (fun x hx => f x hx)

theorem bar_dim (q : Rational K U) : dim (A.comap (conjugate h) ⊓ U)=dim (A ⊓ U) := by
  obtain ⟨B,t⟩ := FiniteHodge.exists_form h
  have j := MixedFlags.conjugate_rank (FiniteHodge.pure t) (A ⊓ U)
  change finrank ℂ ((A ⊓ U).comap (conjugate h))=finrank ℂ ↥(A ⊓ U) at j
  rw [Submodule.comap_inf,real h _ q] at j
  exact congrArg Int.ofNat j

def Balanced (F : ℤ → Submodule ℂ V) (L U : Submodule ℂ V) (c : ℤ) :=
  ∀ p,jump L U (F p)+jump L U (F (c+1-p))=dim U-dim L

theorem balance {F : ℤ → Submodule ℂ V} {a : Antitone F} {L : Submodule ℂ V} {c : ℤ}
    (q : Rational K U) (v : Rational K L)
    (b : Symmetric ((Deligne.Conjugation.lattice h).flags F a) L U c) : Balanced F L U c := by
  intro p
  have g := b false p
  change jump L U (F p)+(dim ((F (c+1-p)).comap (conjugate h) ⊓ U)-
    dim ((F (c+1-p)).comap (conjugate h) ⊓ L))=dim U-dim L at g
  rw [bar_dim h _ _ q,bar_dim h _ _ v] at g
  exact g


end SharpPeriods.KashiwaraNumbers
