module

public import PeriodRelativeBettiRational.Category
public import PeriodRelativeBettiScalar.Cochains
public import PeriodRelativeBettiImage.Opens

@[expose] public section

/-!
# Relative rational cochains on the opens of a space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Rational

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open HomologicalComplex
abbrev sh := ComplexShape.up ℕ

variable {A : Type} [SmallCategory A] (D : A ⥤ CochainComplex ModQ ℕ)

def transpose : CochainComplex (A ⥤ ModQ) ℕ where
  X k := D ⋙ HomologicalComplex.eval ModQ sh k
  d i j := Functor.whiskerLeft D (HomologicalComplex.dNatTrans ModQ sh i j)
  shape i j h := NatTrans.ext (funext fun a => (D.obj a).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun a => (D.obj a).d_comp_d i j k)

def pointwise (k : ℕ) :
    D ⋙ homologyFunctor ModQ sh k ≅ (transpose D).homology k :=
  NatIso.ofComponents (fun a => ((transpose D).sc k).mapHomologyIso ((CategoryTheory.evaluation A ModQ).obj a)) (by
    intro x y g
    exact Families.natural ((transpose D).sc k) _ _ ((CategoryTheory.evaluation A ModQ).map g)
      ((shortComplexFunctor ModQ sh k).map (D.map g)) rfl)

variable (X : TopCat.{0})

instance : (sheaf X).Additive := (sheaf X).additive_of_preserves_binary_products
instance : (preRes X).Additive := ⟨rfl⟩
abbrev sheafN := (sheaf X).mapHomologicalComplex sh
abbrev preResN := (preRes X).mapHomologicalComplex sh

variable {X} (Z : Set X)

abbrev localComplex := (Image.pairs Z).op ⋙ cochainFunctor ℚ
abbrev pre := transpose (localComplex Z)
abbrev resolved := (sheafN X).obj (pre Z)

def linear {U W : ModQ} (r : U →+ W) : U ⟶ W := ModuleCat.ofHom r.toRatLinearMap

def inclusion : pre Z ⟶ (preResN X).obj (Image.pre Z) where
  f k := {
    app U := linear (Scalar.onCo (Image.atOpen Z U.unop) k Scalar.castQ)
    naturality U W g := by
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun x => Scalar.onCo_map (Image.atOpen Z W.unop) k Scalar.castQ
        ((Image.pairs Z).map g.unop) x }
  comm' i j _ := NatTrans.ext (funext fun U => ModuleCat.hom_ext (LinearMap.ext fun x =>
    (Scalar.onCo_d (Image.atOpen Z U.unop) i Scalar.castQ j x).symm))

def projection : (preResN X).obj (Image.pre Z) ⟶ pre Z where
  f k := {
    app U := linear (Scalar.onCo (Image.atOpen Z U.unop) k Scalar.projectQ.toAddMonoidHom)
    naturality U W g := by
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun x => Scalar.onCo_map (Image.atOpen Z W.unop) k Scalar.projectQ.toAddMonoidHom
        ((Image.pairs Z).map g.unop) x }
  comm' i j _ := NatTrans.ext (funext fun U => ModuleCat.hom_ext (LinearMap.ext fun x =>
    (Scalar.onCo_d (Image.atOpen Z U.unop) i Scalar.projectQ.toAddMonoidHom j x).symm))

theorem retract : inclusion Z ≫ projection Z = 𝟙 _ := by
  refine HomologicalComplex.Hom.ext (funext fun k => NatTrans.ext (funext fun U => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)))
  exact Scalar.onCo_left (Image.atOpen Z U.unop) k Scalar.castQ Scalar.projectQ.toAddMonoidHom Scalar.projectQ_cast x

end SharpPeriods.RelativeBetti.Rational
