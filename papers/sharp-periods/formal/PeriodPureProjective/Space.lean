module

public import PeriodPureProjective.Isomorphism
public import PeriodPureProjective.Rows
public import PeriodPureProj.Proper
public import PeriodClosedProjective.ProjectiveSpace
public import PeriodPureAtlas

@[expose] public section

/-! # Hodge structures and Betti numbers of every complex projective space. -/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureProjective
open Schemes Koszul SmoothProj
variable {m : ℕ}

open PureCech
attribute [local instance] ring alg tower
variable {X Y : Space} (p : X ⟶ affine ℂ) (b : Y ⟶ X)
  [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
  [IsSeparated p.left] [CompactSpace X.left]

abbrev Realized (X : Space) (m : ℕ) := ∃ C : Cover X m,
  Nonempty (PureCoordinates.Atlas (chart (axes m)) (restrict (axes m)) C)

structure Result (m : ℕ) : Prop where
  hodge : PureAtlas.TateType p b
  betti : ∀k,Module.finrank ℂ (Dual (b:=b) p k idPoint) = number m k

theorem compute [IsEmpty Y.left] (h : Realized X m) : Result p b m := by
  have := locallyFinite p
  have := separated p
  obtain ⟨C,⟨A⟩⟩ := h
  let T := C.regions b
  let G := A.presentation T p
  let E := PureFibers.layout p b T
  exact ⟨PureAtlas.tate p b T E (tate _ G),fun k =>
    (integration T p E k).finrank_eq.symm.trans (counts _ G k).rank⟩

open MvPolynomial
attribute [local instance] gradedAlgebra PureAtlas.smooth

abbrev grading (m : ℕ) := homogeneousSubmodule (Fin m) ℂ
abbrev scheme (m : ℕ) : Space := PureProj.space (grading m)
abbrev morphism (m : ℕ) := PureAtlas.structureMap (scheme m)

theorem homogeneous (m : ℕ) (i : Fin m) : axes m i∈grading m 1 := isHomogeneous_X ℂ i

theorem generate (m : ℕ) : Surjective (aeval (axes m) : MvPolynomial (Fin m) ℂ →ₐ[ℂ] _) := by
  change Surjective (aeval (MvPolynomial.X : Fin m → MvPolynomial (Fin m) ℂ) :
    MvPolynomial (Fin m) ℂ →ₐ[ℂ] _)
  rw [aeval_X_left]
  exact Function.surjective_id

theorem standard (m : ℕ) : Proj.Standard ℂ (axes m) (grading m) :=
  Proj.standard ℂ _ _ (homogeneous m) (generate m)

instance smooth (m : ℕ) : Smooth (morphism m).left := SmoothProj.Closed.projective_space
instance proper (m : ℕ) : IsProper (morphism m).left := PureProj.proper _ _ (standard m)
instance compact (m : ℕ) : CompactSpace (scheme m).left := PureProj.compact _ _ (standard m)

theorem realized (m : ℕ) : Realized (scheme m) m :=
  ⟨_,⟨atlas (axes m) (grading m) (standard m) (homogeneous m) (generate m)⟩⟩

theorem isomorphic {D : Space} (e : scheme m ≅ D) : Realized D m := by
  obtain ⟨C,⟨A⟩⟩ := realized m
  exact ⟨_,⟨ofIso e A⟩⟩

theorem projective (d : ℕ) : Result (morphism (d+1)) (PureAtlas.mark (scheme (d+1))) (d+1) :=
  compute _ _ (realized _)

end SharpPeriods.PureProjective
