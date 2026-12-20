module

public import PeriodRelativeBettiDisc.Pairs

@[expose] public section

/-!
# Local monodromy over a locally finite-type base and through singular compactifications
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.DiscMonodromy

open scoped BigOperators

open Set Filter Function CategoryTheory AlgebraicGeometry AlgebraicBundle Monodromy
open scoped Classical Topology Schemes RelativeBetti.Geometric

variable {S T : Schemes.Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom]
  {J : Type*} [Finite J] (V W : J → Schemes.Space) (q : ∀ j, V j ⟶ S) (b : ∀ j, W j ⟶ V j)
  [∀ j, LocallyOfFiniteType (q j).left] [∀ j, QuasiCompact (q j).left]
  [∀ j, IsClosedImmersion (b j).left] (u : S ⟶ T) [IsImmersion u.left]
  (g : ℂ → Schemes.Point T)

theorem families (h : MeromorphicMap g) (hv : Visits g u) : Simultaneous V W q b u g := by
  obtain ⟨U,A,hA⟩ := nearby g u h hv
  let _ : Algebra.FiniteType ℂ (Op.ring U) := inferInstanceAs (Algebra.FiniteType ℂ (Op.chart U).ring)
  let e := enter U
  let _ : LocallyOfFiniteType (Schemes.affine (Op.ring U)).hom := e.w ▸ inferInstanceAs (LocallyOfFiniteType (e.left ≫ S.hom))
  let _ : CompactSpace (Schemes.affine (Op.ring U)).left := inferInstanceAs (CompactSpace (PrimeSpectrum (Op.ring U)))
  let X j := Schemes.pull (q j) e
  let Y j := Schemes.pull (b j ≫ q j) e
  let p j := Schemes.pr₂ (q j) e
  let i j := Schemes.pullMap (q j) e (b j)
  let _ (j : J) : QuasiCompact (p j).left :=
    inferInstanceAs (QuasiCompact (CategoryTheory.Limits.pullback.snd (q j).left e.left))
  let _ (j : J) : LocallyOfFiniteType (p j).left :=
    inferInstanceAs (LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd (q j).left e.left))
  let _ (j : J) : LocallyOfFiniteType (X j).hom := (p j).w ▸ inferInstanceAs (LocallyOfFiniteType ((p j).left ≫ _))
  let _ (j : J) : CompactSpace (X j).left := QuasiCompact.compactSpace_of_compactSpace (p j).left
  let _ : IsImmersion (e ≫ u).left := inferInstanceAs (IsImmersion (e.left ≫ u.left))
  have he : Visits g (e ≫ u) := hA.frequently.mono fun z hz =>
    ⟨Schemes.origin (Schemes.specMap (A.point z)),congrArg Schemes.origin hz.symm⟩
  filter_upwards [simultaneous X Y p i (e ≫ u) g h he] with c hc
  obtain ⟨f,⟨hf,hi⟩,_⟩ := hc
  let a := (points e).comp f
  have hh (z : punctured c) : points u (a z) = g z := (Category.assoc (f z) e u).trans (hf z)
  refine ⟨a,⟨hh,fun j => controls_rebase (q j) (b j) e f (hi j)⟩,fun y hy => ?_⟩
  exact ContinuousMap.ext fun z => Schemes.along_inj u ((hy.1 z).trans (hh z).symm)

theorem holomorphic (h : HodgeComparison.Curve g 0) (hv : Visits g u) : Simultaneous V W q b u g :=
  families V W q b u g (at_boundary g h) hv

end SharpPeriods.RelativeBetti.DiscMonodromy
