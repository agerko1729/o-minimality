module

public import PeriodMixedComparison.Cohomology

@[expose] public section

/-!
# Weight, Hodge and induced filtrations under comparison
-/

namespace SharpPeriods.MixedComparison

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods GeometricComparison HodgeBundles HodgeComparison

set_option autoImplicit false

noncomputable section

/-!
## Transport of a split algebraic subbundle
-/

section cPart

open scoped Classical Topology AlgebraicGeometry Schemes
variable {S : Schemes.Space} {M N L : S.left.Modules} {U : S.left.Opens}
variable (A : M ≅ N) (X Y : Part M)

def move : Part N where
  N := X.N
  i := X.i ≫ A.hom
  split x := by
    obtain ⟨r,hr⟩ := X.split x
    exact ⟨r.comp (Map.stalk A.inv x),fun v => by
      rw [LinearMap.comp_apply,stalk_comp,stalk_inv,hr]⟩

theorem moved (U : S.left.Opens) :
    (Map.app (move A X).i U).range = (Map.app X.i U).range.map (Map.app A.hom U) := by
  change ((Map.app A.hom U).comp (Map.app X.i U)).range = _
  exact LinearMap.range_comp ..

theorem maps (U : Op S) : (move A X).sections U = (X.sections U).map (Map.app A.hom U.val) :=
  moved A X U.val

theorem ordered (h : X ≤ Y) : move A X ≤ move A Y := by
  intro U
  rw [maps,maps]
  exact Submodule.map_mono (h U)

theorem lowers {F : Connection M} {G : Connection N} (h : RationalMorphism.Flat G F A.hom)
    (e : X.Lowers Y F) : (move A X).Lowers (move A Y) G := by
  intro U D a
  change (G.affine U).apply D (Map.app A.hom _ (Map.app X.i _ a)) ∈ (move A Y).sections U
  rw [maps]
  exact ⟨_,e U D a,(h U D _).symm⟩

end cPart

/-!
## Weight, Hodge and induced filtrations under comparison
-/

section cTransport

open scoped Classical Topology AlgebraicGeometry Schemes
variable {S : Schemes.Space} {M N L : S.left.Modules} {U : S.left.Opens}
variable [Smooth S.hom] {P : Pair S} {D E : Image P} {A : D.M ≅ E.M}
variable (h : IsComparison E D A) {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth)

def transport : Bifiltered E.F depth where
  W i := move A (B.W i)
  G p := move A (B.G p)
  H i j := move A (B.H i j)
  shift := B.shift
  induced i j hj U := by
    rw [maps,maps,maps,maps,B.induced i j hj U,Submodule.map_sup,
      Submodule.map_inf (Map.app A.hom U.val) (sections A U.val).injective]
  increases i := ordered A _ _ (B.increases i)
  decreases p := ordered A _ _ (B.decreases p)
  stable i := lowers A _ _ h.2.1 (B.stable i)
  griffiths p := lowers A _ _ h.2.1 (B.griffiths p)

include h in
theorem same_space (X : Part D.M) (x : Schemes.Point S) :
    (move A X).space E.identify x = X.space D.identify x := by
  have e : Map.betti (X.i ≫ A.hom) x E.identify = Map.betti X.i x D.identify := by
    refine LinearMap.ext fun v => ?_
    change (E.identify.toDR x).symm (Map.fiber (X.i ≫ A.hom) x v) = _
    rw [fiber_comp,betti h.1.1]
    rfl
  exact congrArg LinearMap.range e

theorem weight (x : Schemes.Point S) (i : Fin (l+1)) :
    ((transport h B).W i).space E.identify x = (B.W i).space D.identify x := same_space h _ x

theorem hodge (x : Schemes.Point S) (j : ℤ) :
    ((transport h B).G j).space E.identify x = (B.G j).space D.identify x := same_space h _ x

theorem induced (x : Schemes.Point S) (i : Fin l) (j : ℕ) :
    ((transport h B).H i j).space E.identify x = (B.H i j).space D.identify x := same_space h _ x

end cTransport

end
end SharpPeriods.MixedComparison
