module

public import PeriodPureReality.Compact

@[expose] public section

/-! # Disjointness of the first Hodge step and its integral-lattice conjugate in degree one. -/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureReality
open AlgebraicBundleCech Schemes Cycles.Transport Deligne
open scoped AffineRings
variable {X Y : Space} (p : X ⟶ affine ℂ) (b : Y ⟶ X)
  [IsClosedImmersion b.left] [AlgebraicGeometry.Smooth p.left] [AlgebraicGeometry.Smooth (b ≫ p).left]
  [IsSeparated p.left] [CompactSpace X.left] [CompactSpace (Point X)]

theorem transport {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
    (C : Conjugation V) (D : Conjugation W) (g : V ≃ₗ[ℂ] W) (hg : C.Real D g.toLinearMap)
    (M : Submodule ℂ V) (h : Disjoint M (M.comap C.bar)) :
    Disjoint (M.map g.toLinearMap) ((M.map g.toLinearMap).comap D.bar) := by
  apply disjoint_of_real
  rintro _ ⟨v,hv,rfl⟩ he
  have e := g.injective ((hg v).trans he)
  have a : v∈M.comap C.bar := by rw [Submodule.mem_comap,e]; exact hv
  rw [Submodule.disjoint_def.mp h v hv a,map_zero]

theorem cover {m : ℕ} {U : Cover X m} (T : Regions U b) (E : AffineRings.Layout (T.covering p).cochains) :
    Disjoint (PureFibers.canonical p b 1 1)
    ((PureFibers.canonical p b 1 1).comap (RationalHodge.conjugate (PureAtlas.full p b 1))) := by
  let V := range (along b)
  have e : range (along b)=V := rfl
  have : Module.Finite ℤ (RelativeBetti.HZ (pair V) 1) := DeligneCech.finite p e 1
  let S := diagram T p
  let l := RelativeBetti.full (pair V) 1
  let u := DeligneCech.compare T p e 1
  let a := DeligneCech.backward p e 1
  let M := step S (DeligneCech.frames T p E)
  have q : (real S).Real (Conjugation.lattice l) u.toLinearMap :=
    DeligneRational.real S.square (DeligneCech.resolves (DeligneCech.atlas T p e) 1) (DeligneCech.defined m)
  have t : (Conjugation.lattice l).Real (Conjugation.lattice (PureAtlas.full p b 1)) a.toLinearMap :=
    fun x => (PureTransfer.compatible l (PureAtlas.full p b 1) a
      (fun _ => (DeligneCech.integral p e 1 _).symm) x).symm
  have : CompactSpace (DeligneCech.points X) := inferInstanceAs (CompactSpace (Point X))
  have h := disjoint S (DeligneCech.frames T p E) (DeligneCech.atlas T p e)
    (fun i _ => PureCech.complex_smooth T p i)
  have hy := transport _ _ a t _ (transport _ _ u q M h)
  have eq : (M.map u.toLinearMap).map a.toLinearMap = PureFibers.canonical p b 1 1 := by
    unfold M step
    rw [←Submodule.map_comp _ u.toLinearMap]
    rw [PureFibers.computes p b T E]
    exact DeligneCech.orth T p e E 1 1
  rw [eq] at hy
  exact hy


theorem canonical : Disjoint (PureFibers.canonical p b 1 1)
    ((PureFibers.canonical p b 1 1).comap (RationalHodge.conjugate (PureAtlas.full p b 1))) :=
  cover p b (PureFibers.regions p b) (PureFibers.layout p b (PureFibers.regions p b))

structure Claims : Prop where
  detect : ∀ {m : ℕ} (S : AlgebraicBundleDiagram.Rings ℂ (Cech.shape m)) (E : S.Presentation)
    {Y : Type} [TopologicalSpace Y] {U : Cech.Cover Y m} {A : Set Y}
    (_T : U.Atlas A S.space) [CompactSpace Y], Smooth S → ∀z : S.absolute.Z,
    S.abs.grade.part 1 z.val=z.val → z.val∈PureForms.forms S.abs 1 →
    ∀x : S.abs.H 1, S.absolute.cls z=x.val → (real S).bar (S.graded E 1 x)=S.graded E 1 x → z=0
  canonical : ∀ {X Y : Space} (p : X ⟶ affine ℂ) (b : Y ⟶ X)
    [IsClosedImmersion b.left] [AlgebraicGeometry.Smooth p.left] [AlgebraicGeometry.Smooth (b ≫ p).left]
    [IsSeparated p.left] [CompactSpace X.left] [CompactSpace (Point X)],
    Disjoint (PureFibers.canonical p b 1 1)
      ((PureFibers.canonical p b 1 1).comap (RationalHodge.conjugate (PureAtlas.full p b 1)))

theorem verified : Claims := ⟨@detect,@canonical⟩

end SharpPeriods.PureReality
