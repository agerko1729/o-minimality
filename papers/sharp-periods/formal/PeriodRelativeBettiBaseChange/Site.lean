module

public import PeriodRelativeBettiBaseChange.Transfer
public import PeriodRelativeBettiExact.Natural
public import PeriodRelativeBettiExact.Strata
public import PeriodSchemes.Identification

@[expose] public section

/-!
# Restriction of singular cochains under scheme-theoretic base change
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite LongExact Schemes Set
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

variable {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
  (A : Position S) (u : T ⟶ S)

def target : Position T := ⟨A.toNode.change u,A.k⟩

abbrev inverse (U : Opens (Point S)) := (Opens.map (Image.map u)).obj U

abbrev comparison (x : Point T) : (target A u).space.pair x ≅ A.space.pair (along u x) :=
  Canonical.comparison A.p A.i u x

def total (V : Set (Point T)) (U : Set (Point S)) (h : MapsTo (along u) V U) :
    (target A u).space.tube V ⟶ A.space.tube U := by
  let L := geometric A.p A.i u
  let H : (target A u).space.bundle.total V → A.space.bundle.total U := fun x =>
    ⟨(along u x.val.1,L.proj x.val.2),h x.2.1,L.maps _ x.2.2⟩
  have hc : Continuous H := ((L.base.prodMap L.proj.continuous).comp continuous_subtype_val).subtype_mk _
  exact Cycles.Transport.ofMap ⟨H,hc⟩ (fun x hx => (L.relative _ _ x.2.2).mp hx)

def tube (U : Opens (Point S)) := total A u (inverse u U) U fun _ hx => hx

theorem enters {U : Opens (Point S)} (x : Point T) (h : along u x ∈ U) :
    (target A u).space.insert (U := inverse u U) (x := x) h ≫ tube A u U =
      (comparison A u x).hom ≫ A.space.insert h := by
  apply Cycles.Transport.pair_ext
  refine ConcreteCategory.hom_ext _ _ fun y => Subtype.ext ?_
  exact Prod.ext rfl (Canonical.point_fac A.p u x y).symm

theorem monotone {U V : Opens (Point S)} (h : U ≤ V) :
    tube A u U ≫ A.space.enlarge h =
      (target A u).space.enlarge (show inverse u U ≤ inverse u V from fun _ hx => h hx) ≫ tube A u V :=
  Cycles.Transport.pair_ext (ConcreteCategory.hom_ext _ _ fun _ => rfl)

abbrev groups (x : Point T) : A.fiber (along u x) ≅ (target A u).fiber x :=
  (contra A.k).mapIso (comparison A u x).op

def classify : pre A ⟶ (Transfer.out (Image.map u)).obj (pre (target A u)) where
  app U := (contra A.k).map (tube A u U.unop).op
  naturality _ _ a := equivariant _ _ _ _ (monotone A u (leOfHom a.unop)) A.k

abbrev change (x : Point T) : before A (along u x) ⟶ before (target A u) x :=
  Transfer.germ (Image.map u) (classify A u) x

theorem compatible_fiber (x : Point T) :
    change A u x ≫ read (target A u) x = read A (along u x) ≫ (groups A u x).hom := by
  ext a
  obtain ⟨U,hx,v,rfl⟩ := (pre A).exists_germ_eq a
  have he := Transfer.evaluate (Image.map u) (classify A u) x U hx v
  have ht := equivariant _ _ _ _ (enters A u x hx) A.k
  exact ((congrArg (read (target A u) x) he).trans (read_germ _ (U := inverse u U) (x := x) hx _)).trans
    ((ConcreteCategory.congr_hom ht v).trans (congrArg (groups A u x).hom (read_germ A hx v).symm))

theorem change_iso (x : Point T) (h : Good A (along u x)) (k : Good (target A u) x) :
    IsIso (change A u x) := by
  let _ := (iff_before _ _).mp h
  let _ := (iff_before _ _).mp k
  have ht : IsIso (read A (along u x) ≫ (groups A u x).hom) := by infer_instance
  exact IsIso.of_isIso_fac_right (hh := ht)
    (compatible_fiber A u x)

end SharpPeriods.RelativeBetti.BaseChange
