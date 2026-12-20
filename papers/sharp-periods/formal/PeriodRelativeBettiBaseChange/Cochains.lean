module

public import PeriodRelativeBettiBaseChange.Scheme
public import PeriodRelativeBettiBaseChange.Computation
public import PeriodRelativeBettiBaseChange.Resolutions
public import PeriodRelativeBettiExact.Derived

@[expose] public section

/-!
# The base change morphism of the singular resolutions of a closed scheme pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry LongExact Schemes HomologicalComplex
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

variable {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
    (A : Node S) (u : T ⟶ S)

abbrev pos (n : ℕ) : Position S := ⟨A,n⟩
abbrev data : Transfer.Data (Image.space S) := A.space.tubes.op ⋙ cochainFunctor ℚ
abbrev pullQ : ShQ S ⥤ ShQ T := Transfer.ret (Image.map u)
instance : (pullQ u).Additive := Transfer.instAdditiveSObjRet _
instance : PreservesFiniteLimits (pullQ u) := Transfer.instPreservesFiniteLimitsSObjRet _
instance : PreservesFiniteColimits (pullQ u) := Transfer.instPreservesFiniteColimitsSObjRet _

def raw : data A ⟶ (Opens.map (Image.map u)).op ⋙ data (A.change u) where
  app U := (cochainFunctor ℚ).map (tube (pos A 0) u U.unop).op
  naturality _ _ i := by
    have h := monotone (pos A 0) u (leOfHom i.unop)
    exact ((cochainFunctor ℚ).map_comp _ _).symm.trans
      (((cochainFunctor ℚ).congr_map (congrArg Quiver.Hom.op h)).trans ((cochainFunctor ℚ).map_comp _ _))

def chain : (Snake.lifted (pullQ u)).obj A.singular ⟶ (A.change u).singular :=
  Transfer.pullMap (Image.map u) (raw A u)

theorem chain_computes (n : ℕ) :
    homologyMap (chain A u) n ≫ (LocalSystem.neighborhood (A.change u).space n).hom =
      (Snake.via (pullQ u) A.singular n).hom ≫ (pullQ u).map (LocalSystem.neighborhood A.space n).hom ≫
        Transfer.change (Image.map u) (classify (pos A n) u) :=
  Transfer.sheaf_groups (Image.map u) (raw A u) n

def Computes := ∀ n x, IsIso (change (pos A n) u x)

theorem chain_quasi (h : Computes A u) : QuasiIso (chain A u) := by
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let I := Snake.via (pullQ u) A.singular n
  let J := (pullQ u).mapIso (LocalSystem.neighborhood A.space n)
  let H := LocalSystem.neighborhood (A.change u).space n
  let m := Transfer.change (Image.map u) (classify (pos A n) u)
  have hm : IsIso m := Transfer.iso _ _ (h n)
  have eq : homologyMap (chain A u) n ≫ H.hom = (I ≪≫ J ≪≫ (@asIso _ _ _ _ m hm)).hom := chain_computes A u n
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ H.isIso_hom (I ≪≫ J ≪≫ @asIso _ _ _ _ m hm).isIso_hom eq

theorem proper_computes [IsProper A.p.left] : Computes A u :=
  fun n x => scheme_change (pos A n) u x

theorem opened_computes (h : Topology.IsOpenEmbedding (along u)) : Computes A u :=
  fun n x => open_iso (pos A n) u h x

theorem analytic_computes [T2Space (Point A.X)] [T2Space (Point T)] (hp : IsProperMap (along A.p)) : Computes A u := by
  intro n x
  have : T2Space (Point (target (pos A n) u).X) := pull_t2 A.p u
  exact change_iso _ _ _ (closed _ _ hp.isClosedMap) (closed _ _ (proper_pull A.p u hp).isClosedMap)

end SharpPeriods.RelativeBetti.BaseChange
