module

public import PeriodPurePlane.Equation

@[expose] public section

/-! # Polarized integral Hodge structures of all smooth complex plane curves -/

noncomputable section
open Set Function
open scoped Classical
namespace SharpPeriods.PurePlane
open MvPolynomial
variable {A B:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {n:ℕ}

open Koszul PureProj
variable {R:Type} [CommRing R] [Algebra ℂ R] {p:V R} {F:Poly}
open CategoryTheory AlgebraicGeometry Schemes
variable {m:ℕ}

attribute [local instance] PureAtlas.smooth PureFibers.smooth PureFibers.compact PureFibers.joint_smooth

abbrev genus (m:ℕ):=PureLaurent.genus m 1

theorem formula (m:ℕ) : 2*genus m=m*(m-1) := by
  have k:=PureLaurent.formula m 1 one_pos
  cases m with
  | zero=>simp only [Nat.cast_zero,zero_mul] at k ⊢;exact_mod_cast k
  | succ m=>
    rw [Nat.succ_sub_one]
    have u:2*(genus (m+1):ℤ)=(m+1)*m:=by
      simp only [Nat.cast_add,Nat.cast_one,mul_one] at k
      linear_combination k
    exact_mod_cast u

variable (D:Equation m) {U V:Space} (f:U⟶affine ℂ) (b:V⟶U)
    [IsClosedImmersion b.left] [Smooth f.left] [Smooth (b ≫ f).left] [IsSeparated f.left]
    [CompactSpace U.left] [IsEmpty V.left]

theorem transport (𝒜:ℕ→Submodule ℂ R) [GradedRing 𝒜] (s:Proj.Standard ℂ p 𝒜) (h:Presentation p D.F)
    (e:space 𝒜≅U) : PurePolar.Realized f (DeligneCech.empty b) ∧ PureHyperHodge.Curve f b (genus m):=by
  have:=PureCompact.projective 𝒜 p (homogeneous 𝒜 s) h.onto
  have:=PureCompact.subspace e.inv
  obtain ⟨H,⟨Z⟩⟩:=presented 𝒜 s h D.degree D.nonzero
  exact H.curve (Z.ofIso e) f b

theorem isomorphic (e:D.scheme≅U) :
    PurePolar.Realized f (DeligneCech.empty b) ∧ PureHyperHodge.Curve f b (genus m):=
  transport D f b D.grading D.normal D.presents e

theorem curve [Smooth D.morphism.left] :
    PurePolar.Realized D.morphism (DeligneCech.empty D.mark) ∧ PureHyperHodge.Curve D.morphism D.mark (genus m):=
  isomorphic D _ _ (Iso.refl _)

variable {T:Space} [Smooth T.hom] (P:GeometricPeriods.Pair T) (z:Point T)
    [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left] [IsEmpty (pull (P.i ≫ P.p) z).left]

theorem fiber (v:D.scheme ≅ pull P.p z) : PureFibers.Conclusion P z := by
  have k:=(isomorphic D (pr₂ P.p z) (pullMap P.p z P.i) v).2
  exact PureTransfer.pure P z k.strict (k.purity _).1

structure Claims : Prop where
  genus : ∀m,2*genus m=m*(m-1)
  models : ∀{m}(D:Equation m),Proj.Standard ℂ D.axes D.grading ∧ IsProper D.morphism.left ∧
    ∃H:PureMonic.Data m 1,Nonempty (PureDuo.Two D.scheme H.u H.v)
  hodge : ∀{m}(D:Equation m) [Smooth D.morphism.left],
    PurePolar.Realized D.morphism (DeligneCech.empty D.mark) ∧ PureHyperHodge.Curve D.morphism D.mark (PurePlane.genus m)
  presented : ∀{m}(D:Equation m) {R:Type} [CommRing R] [Algebra ℂ R] (p:Fin 3→R)
    (𝒜:ℕ→Submodule ℂ R) [GradedRing 𝒜] {U V:Space} (f:U⟶affine ℂ) (b:V⟶U)
    [IsClosedImmersion b.left] [Smooth f.left] [Smooth (b ≫ f).left] [IsSeparated f.left]
    [CompactSpace U.left] [IsEmpty V.left], Proj.Standard ℂ p 𝒜 → Presentation p D.F → (space 𝒜≅U) →
    PurePolar.Realized f (DeligneCech.empty b) ∧ PureHyperHodge.Curve f b (PurePlane.genus m)
  fiber : ∀ {m}(D:Equation m) {T:Space} [Smooth T.hom] (P:GeometricPeriods.Pair T) (z:Point T)
    [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left] [IsEmpty (pull (P.i ≫ P.p) z).left],
    (D.scheme≅pull P.p z) → PureFibers.Conclusion P z

theorem verified : Claims where
  genus:=formula
  models D:=⟨D.normal,D.proper,D.hasAtlas⟩
  hodge:=@curve
  presented D _ _ _ _ 𝒜 _ _ _ f b _ _ _ _ _ _ s h e:=transport D f b 𝒜 s h e
  fiber:=@fiber

end SharpPeriods.PurePlane
