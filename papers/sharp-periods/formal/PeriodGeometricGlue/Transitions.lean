module

public import PeriodGeometricGlue.Regions

@[expose] public section

/-!
# Algebraicity of the changes between cycle coordinates
-/

namespace SharpPeriods.GeometricGlue

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods ApparentPeriods

set_option autoImplicit false

noncomputable section

/-!
## The comparison of two realizations of the same cycles
-/

section gMatch

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

variable {P}
theorem through (x : Schemes.Point S) (c : P.cycles x) :
    ∃ (U : Set (Schemes.Point S)) (s : ApparentPeriods.Cycles P),
      IsOpen U ∧ x ∈ U ∧ ApparentPeriods.Flat P U s ∧ s x = c := by
  obtain ⟨D,h⟩ := betti P x
  obtain ⟨b,rfl⟩ := (D.basis x h).surjective c
  exact ⟨D.O,D.family b,D.opened,h,D.flat b,(D.eqn x h b).symm⟩

variable {X : Schemes.Space} [Smooth X.hom] {i : Schemes.Point X → Schemes.Point S}
variable {M N : X.left.Modules} [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
variable {F : Connection M} {G : Connection N} (e : Link P i F) (d : Link P i G)

def compare : RationalTransport.Iso F G where
  equiv x := (e.cycle x).symm.trans (d.cycle x)
  flat O hO w hw := RationalTransport.localized fun x hx => by
    obtain ⟨U,s,ho,hu,hs,hx'⟩ := through (i x) ((e.cycle x).symm (w x))
    have he := AlgebraicBundle.unique F x (hO.mem_nhds hx) ((ho.preimage e.cont).mem_nhds hu)
      hw (e.flat U ho s hs) (by rw [hx',LinearEquiv.apply_symm_apply])
    refine ⟨i ⁻¹' U,hu,_,d.flat U ho s hs,?_⟩
    filter_upwards [he] with y hy
    change d.cycle y ((e.cycle y).symm (w y)) = _
    rw [hy,LinearEquiv.symm_apply_apply]

variable [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
theorem transition (hf : DefinableFrames F) (hg : DefinableFrames G)
    (U : X.left.Opens) (v : Γ(M,U)) : ∃ w : Γ(N,U), ∀ x, Schemes.origin x ∈ U →
      ∀ c : P.cycles (i x), (e.cycle x c).eval v = (d.cycle x c).eval w := by
  obtain ⟨A,⟨he,_⟩,_⟩ := RationalMorphism.iso (compare d e) hg hf
  refine ⟨A.hom.app U v,fun x hx c => ?_⟩
  rw [he.1 U v x hx]
  change _ = (e.cycle x ((d.cycle x).symm (d.cycle x c))).eval v
  rw [LinearEquiv.symm_apply_apply]

end gMatch

/-!
## Algebraicity of the changes between cycle coordinates
-/

section gOverlap

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

open scoped AffineArithmetic
variable {P}

theorem section_onto {A : Type} [CommRing A] [Algebra ℂ A] (r : ℕ) :
    Surjective (FreeConnection.section_ (A := A) (r := r)) := by
  let _ := Op.instAlgebraComplexCarrierRing (FreeConnection.full A)
  let b := FreeConnection.localFrame (FreeConnection.full A) r
  intro w
  choose v hv using fun i => FreeConnection.fromRing_bijective.2 (b.repr w i)
  refine ⟨v,b.repr.injective ?_⟩
  ext i
  exact (FreeConnection.copy_repr (FreeConnection.fromRing (FreeConnection.full A)) b v i).trans (hv i)

theorem Tile.overlap (T T' : Tile P) (V : Region S) (h : V.U.val ≤ T.O) (h' : V.U.val ≤ T'.O)
    (a : Fin T.r → V.ring) : ∃ b : Fin T'.r → V.ring, ∀ x ∈ Op.locus V.U, ∀ c : P.cycles x,
      ∑ i, Op.value V.U (a i) x * T.coord x c i = ∑ i, Op.value V.U (b i) x * T'.coord x c i := by
  obtain ⟨w,hw⟩ := transition (X := V.base) (T.localLink V h) (T'.localLink V h') ((T.global V h).frames _)
    ((T'.global V h').frames _) ⊤ (FreeConnection.section_ a)
  obtain ⟨b,rfl⟩ := section_onto T'.r w
  refine ⟨b,fun x hx => ?_⟩
  obtain ⟨y,rfl⟩ := V.onto hx
  intro c
  have he := hw y trivial c
  erw [FreeConnection.section_eval,FreeConnection.section_eval,T.row_eq,T'.row_eq] at he
  let _ := Op.instAlgebraComplexCarrierRing V.U
  have ev (t : Tile P) (u : Fin t.r → V.ring) :
      ∑ i, Op.value V.U (u i) (V.place y) * t.coord (V.place y) c i =
        @FreeConnection.value V.ring _ (Op.instAlgebraComplexCarrierRing V.U) _ y (t.coord (V.place y) c) u :=
    Finset.sum_congr rfl fun i _ => congrArg (· * t.coord _ c i) (V.value y _)
  exact (ev T a).trans (he.trans (ev T' b).symm)

end gOverlap

end
end SharpPeriods.GeometricGlue
