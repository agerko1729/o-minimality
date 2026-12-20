module

public import PeriodLogarithmicFlags.Coordinates

@[expose] public section

/-!
# The generic subspace associated with a portion of a logarithmic frame
-/

noncomputable section

namespace SharpPeriods.LogarithmicFlags

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open RegularSections (Sect)
open RelativeBetti.Monodromy (forms)
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n : ℕ}
open LogarithmicRows
open MarkedLattice (band)
open CurveTest.DiscGerm (K O)
open scoped CurveTest CurveTest.DiscGerm
variable {r : ℕ}


variable (A : Frame P m n) (D : Image P) (C : Chart D.M) (e : LogarithmicRows.Slots C.r m n)
open RelativeBetti.DiscMonodromy (Germ)
variable (s : Set (Fin m ⊕ Fin n))

theorem fiber (q : RationalEtale.Pt C.ring) :
    BoundaryMixed.atFiber D C q (A.sub s)=(band ℂ (e ⁻¹' s)).map (A.matrix D C e q).vecMulLinear := by
  rw [rows,BoundaryMixed.atFiber,Frame.sub,Submodule.map_span,← image_comp]
  congr 1
  ext v
  constructor
  · rintro ⟨i,h,rfl⟩
    refine ⟨e.symm i,by simpa,?_⟩
    change BoundaryMixed.read _ _ _ (A.b _ (e (e.symm i)))=_
    rw [e.apply_symm_apply]
    rfl
  rintro ⟨i,h,rfl⟩
  exact ⟨e i,h,rfl⟩

theorem generic (t : AlgebraicBundle.Rational D.F) (g : Germ C.ring) (V : A.Lattice D C e g) :
    BoundaryMixed.generic D C g.germ (A.sub s)=(band K (e ⁻¹' s)).map V.X.vecMulLinear :=
  ((BoundaryMixed.realizes D C g (A.part D t s)).eq_iff (realizes _ V.rep)).mpr
    (.of_forall fun z => fiber A D C e s (g.point z))


end SharpPeriods.LogarithmicFlags
