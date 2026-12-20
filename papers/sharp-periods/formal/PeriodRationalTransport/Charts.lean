module

public import PeriodRationalTransport.Monodromy

@[expose] public section

/-!
# Simultaneous coordinate charts for two locally free sheaves
-/

namespace SharpPeriods.RationalTransport

open Set Function Filter AlgebraicBundle AlgebraicGeometry

set_option autoImplicit false

noncomputable section

open scoped Classical Topology Schemes AlgebraicGeometry
variable {X : Schemes.Space} {M N : X.left.Modules}

structure Patch (M N : X.left.Modules) where
  C : Chart M
  basis : Frame.Basis N C.U.val

def Patch.D (P : Patch M N) : Chart N :=
  ⟨P.C.U,P.basis,P.C.n,P.C.t,P.C.d,P.C.coordinates,P.C.Q⟩

def Patch.flip (P : Patch M N) : Patch N M := ⟨P.D,P.C.basis⟩

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]

theorem patch (O : X.left.Opens) (x : X.left) (hx : x ∈ O) :
    ∃ P : Patch M N, x ∈ P.C.U.val ∧ P.C.U.val ≤ O := by
  obtain ⟨W,hw,⟨b⟩⟩ := Frame.local_basis N x
  obtain ⟨C,hc,hs⟩ := shrink M (O ⊓ W) x ⟨hx,hw⟩
  exact ⟨⟨C,b.restrict (hs.trans inf_le_right)⟩,hc,hs.trans inf_le_left⟩

variable {F : Connection M} {G : Connection N} {e : Family M N}

theorem test_patches (h : ∀ P : Patch M N, CurveTest.Test P.C.t (P.C.matrix F)) : Rational F := by
  intro R L _ _ _ _ _ _ _ _ _ T p
  obtain ⟨P,hx,_⟩ := patch (M := M) (N := N) ⊤ p.center (by trivial)
  exact (Valuation.rational_iff _ (p.euler_map F T P.C hx)).mpr (h P R L T (p.onRing P.C.U hx))

theorem Preserves.sub (h : Preserves F G e) (hi : ∀ x, Injective (e x)) (hg : Rational G)
    (hf : RegularSingular F) : Rational F := by
  apply test_patches (N := N)
  intro P
  apply ((singular_iff F).mp hf P.C).test
  intro c γ A
  obtain ⟨B⟩ := γ.solution P.D.t (P.D.matrix G)
  let a := Arc.transport P.C F γ A
  let b := Arc.transport P.D G γ B
  obtain ⟨_,hw,_,hv⟩ := deck h a b rfl
  exact hw.sub (hv (hi _)) (((rational_iff G).mp hg P.D).monodromy _ γ B)

theorem Preserves.quotient (h : Preserves F G e) (hi : ∀ x, Surjective (e x)) (hf : Rational F)
    (hg : RegularSingular G) : Rational G := by
  apply test_patches (N := M)
  intro P
  apply ((singular_iff G).mp hg P.C).test
  intro c γ B
  obtain ⟨A⟩ := γ.solution P.D.t (P.D.matrix F)
  let a := Arc.transport P.D F γ A
  let b := Arc.transport P.C G γ B
  obtain ⟨_,hw,hv,_⟩ := deck h a b rfl
  exact hw.quotient (hv (hi _)) (((rational_iff F).mp hf P.D).monodromy _ γ A)

theorem Iso.rational (u : Iso F G) (hf : Rational F) (hg : RegularSingular G) : Rational G :=
  u.flat.quotient (fun x => (u.equiv x).surjective) hf hg

theorem Iso.frames (u : Iso F G) (hf : Rational F) (hg : RegularSingular G) : DefinableFrames G :=
  (u.rational hf hg).frames G

end
end SharpPeriods.RationalTransport
