module

public import PeriodSchemes.PathChange
public import PeriodSchemes.PullMap
public import PeriodSchemes.Pullback

@[expose] public section

/-!
# Relative complex points commute with arbitrary change of base
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open Cycles.Transport

variable {X Y S T : Space} (p : X ⟶ S) (f : Y ⟶ X)

def points : Bundle (Point S) (Point X) :=
  ⟨fun s => {x | along p x = s},fun _ => range (along f)⟩

variable (u : T ⟶ S)

/-- Base change of a relative complex scheme in the ordinary
complex topology. -/
def geometric : BaseChange (points (pr₂ p u) (pullMap p u f)) (points p f) (along u) where
  base := continuous_along u
  proj := ⟨along (pr₁ p u),continuous_along _⟩
  maps _ x hx := (square_apply p u x).trans (congrArg (along u) hx)
  relative _ x _ := pull_mem p u f x
  lift := ⟨fun z => join p u z.val.2 z.val.1 z.2,by
    let h : C({z : Point T × Point X // z.2 ∈ (points p f).locus (along u z.1)},matching p u) :=
      ⟨fun z => ⟨(z.val.2,z.val.1),z.2⟩,((continuous_snd.prodMk continuous_fst).comp continuous_subtype_val).subtype_mk _⟩
    exact (pullHomeo p u).symm.continuous.comp h.continuous⟩
  into z := join_snd _ _ _ _ z.2
  after z := join_fst _ _ _ _ z.2
  unique _ _ hx _ hy he := pull_ext _ _ he (hx.trans hy.symm)

instance [IsOpenImmersion u.left] : IsOpenImmersion (pr₁ p u).left :=
  inferInstanceAs (IsOpenImmersion (CategoryTheory.Limits.pullback.fst p.left u.left))

instance [LocallyOfFiniteType p.left] : LocallyOfFiniteType (pr₂ p u).left :=
  inferInstanceAs (LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd p.left u.left))

instance [QuasiCompact p.left] : QuasiCompact (pr₂ p u).left :=
  inferInstanceAs (QuasiCompact (CategoryTheory.Limits.pullback.snd p.left u.left))

instance [IsSeparated p.left] : IsSeparated (pr₂ p u).left :=
  inferInstanceAs (IsSeparated (CategoryTheory.Limits.pullback.snd p.left u.left))
end SharpPeriods.Schemes
