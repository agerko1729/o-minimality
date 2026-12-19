module

public import PeriodRestriction.Naturality
public import PeriodLocalPeriods.Value

@[expose] public section

/-!
# Functorial restriction to arbitrary affine parameter schemes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

/-! ## Regular maps of affine parameters -/

section Transition

namespace Patch.Map

open CategoryTheory.Limits

variable {S X : Space} {W V U : Patch S} (g : Map W V) (h : Map V U)

def id (U : Patch S) : Map U U := ⟨AlgHom.id ℂ U.ring,by rw [spec_id,Category.id_comp]⟩

def comp : Map W U := ⟨g.hom.comp h.hom,by rw [spec_comp,Category.assoc,h.overBase,g.overBase]⟩

instance [IsOpenImmersion U.enter.left] : Subsingleton (Map V U) where
  allEq a b := by
    have he : specMap a.hom = specMap b.hom := by
      apply Over.OverMorphism.ext
      exact (cancel_mono U.enter.left).mp (congrArg Over.Hom.left (a.overBase.trans b.overBase.symm))
    cases a
    cases b
    cases spec_inj he
    rfl

variable (p : X ⟶ S)

theorem morphism_id : (id U).morphism p = 𝟙 _ := by
  apply pull_ext
  · rw [left,Category.id_comp]
  change (id U).morphism p ≫ U.projection p = _
  rw [right,id,spec_id,Category.comp_id,Category.id_comp]

theorem morphism_comp : g.morphism p ≫ h.morphism p = (g.comp h).morphism p := by
  apply pull_ext
  · rw [Category.assoc,left,left,left]
  change (g.morphism p ≫ h.morphism p) ≫ U.projection p = (g.comp h).morphism p ≫ U.projection p
  rw [Category.assoc,right,← Category.assoc,right,right,comp,spec_comp,Category.assoc]

end Patch.Map

end Transition

/-! ## Independence of all choices of affine covers -/

section Covers

namespace Reindex

open CoverIndependence CategoryTheory.Limits

variable {l m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {X Y Z W : Space}
  {p : X ⟶ affine K} {f : Y ⟶ X} {C : Cover X l} {C' : Cover X m}
  {q : Z ⟶ affine L} {g : W ⟶ Z} {D : Cover Z l} {D' : Cover Z m} {u : K →ₐ[ℂ] L}
  (a : CoverMap p f C q g D u) (b : CoverMap p f C' q g D' u)
  (A : Regions C f) (A' : Regions C' f) (B : Regions D g) (B' : Regions D' g)
  (eqn : a.proj = b.proj)

def union : CoverMap p f (both C C') q g (both D D') u where
  proj := a.proj
  rel := a.rel
  slot := a.slot
  pair := a.pair
  inside i := by
    refine Fin.addCases (fun x => ?_) (fun y => ?_) i
    · simpa only [both,Fin.append_left] using a.inside x
    simpa only [both,Fin.append_right,eqn] using b.inside y

variable [LocallyOfFiniteType X.hom] [IsAffineHom (pullback.diagonal X.hom)] [IsClosedImmersion f.left]
  [LocallyOfFiniteType Z.hom] [IsAffineHom (pullback.diagonal Z.hom)] [IsClosedImmersion g.left]

include eqn in
/-- On actual schemes, only the map of total spaces matters.
There is no subordination requirement between the covers. -/
theorem independent {k : ℕ} (z : A.Cohomology p k) :
    b.change A' B' (CoverIndependence.compare A A' p k z) =
      CoverIndependence.compare B B' q k (a.change A B z) := by
  let H := (both C C').regions f
  let T := (both D D').regions g
  let w := union a b eqn
  let r := (first C C').refines
  let s := (second C C').refines
  let t := (first D D').refines
  let v := (second D D').refines
  obtain ⟨x,rfl⟩ := (r.bijective H A p k).2 z
  rw [compare_from r s,scheme w a H A T B r t rfl,scheme w b H A' T B' s v eqn,compare_from t v]

end Reindex

end Covers

/-! ## Restriction to another presentation -/

section Direct

namespace Atlas

open CategoryTheory.Limits

variable {S X Y : Space} {p : X ⟶ S} {f : Y ⟶ X} {U : Patch S} (A B C : Atlas p f U)
  [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left] {k : ℕ} (x : A.Classes k)

theorem change_self : A.change A k x = x := by
  let _ := locallyFinite (U.projection p)
  let _ := separated (U.projection p)
  unfold change
  rw [CoverIndependence.compare_self]
  rfl

theorem change_twice : B.change C k (A.change B k x) = A.change C k x := by
  let _ := locallyFinite (U.projection p)
  let _ := separated (U.projection p)
  unfold change
  rw [← LinearEquiv.trans_apply,CoverIndependence.compose]

end Atlas

namespace Patch.Map

variable {S X Y : Space} {p : X ⟶ S} {f : Y ⟶ X} {V U : Patch S} (h : Map V U)
  [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  (A A' : Atlas p f U) (B B' : Atlas p f V) (k : ℕ)

/-- Restriction to an arbitrarily presented family on the
smaller affine test scheme. -/
def pull : A.Classes k →ₛₗ[h.hom.toRingHom] B.Classes k :=
  ((h.atlas A B.coordinates).change B k).toLinearMap.comp (h.change A B.coordinates k)

variable {k} (z : A.Classes k)

theorem pull_eq (E : AffineRings.Affine V.ring) :
    h.pull A B k z = (h.atlas A E).change B k (h.change A E k z) := by
  unfold pull
  rw [LinearMap.comp_apply]
  simp only [Atlas.Classes,Atlas.change,Patch.Map.change,Patch.Map.atlas]
  rfl

theorem pull_target : B.change B' k (h.pull A B k z) = h.pull A B' k z := by
  simp only [pull_eq _ _ _ _ B.coordinates,Atlas.change_twice]

attribute [local irreducible] CoverIndependence.compare CoverMap.change Schemes.Regions.covering Embeddings.generators

theorem pull_source : h.pull A' B k (A.change A' k z) = h.pull A B k z := by
  let _ := locallyFinite (U.projection p)
  let _ := separated (U.projection p)
  let _ := locallyFinite (V.projection p)
  let _ := separated (V.projection p)
  let E := B.coordinates
  have he := Reindex.independent (h.covered p A.cover f) (h.covered p A'.cover f) A.regions A'.regions
    (h.regions A) (h.regions A') rfl z
  have hh : h.change A' E k (A.change A' k z) = (h.atlas A E).change (h.atlas A' E) k (h.change A E k z) := by
    simp only [Atlas.Classes,Atlas.change,Patch.Map.change,Patch.Map.atlas]
    exact he
  rw [h.pull_eq _ _ _ E,hh,Atlas.change_twice,h.pull_eq _ _ _ E]

theorem pull_atlas (E : AffineRings.Affine V.ring) :
    h.pull A (h.atlas A E) k z = h.change A E k z := by rw [h.pull_eq _ _ _ E,Atlas.change_self]

end Patch.Map

end Direct

/-! ## Identity and composition -/

section Functorial

namespace Reindex

variable {m : ℕ} {K L M : Type}
  [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {X Y Z W R T : Space}
  {p : X ⟶ affine K} {f : Y ⟶ X} {C : Cover X m}
  {q : Z ⟶ affine L} {g : W ⟶ Z} {D : Cover Z m}
  {r : R ⟶ affine M} {e : T ⟶ R} {E : Cover R m} {u : K →ₐ[ℂ] L} {v : L →ₐ[ℂ] M}
  (a : CoverMap p f C q g D u) (b : CoverMap q g D r e E v)

def composite : CoverMap p f C r e E (v.comp u) where
  proj := b.proj ≫ a.proj
  rel := b.rel ≫ a.rel
  slot := by rw [Category.assoc,a.slot,← Category.assoc,b.slot,spec_comp,Category.assoc]
  pair := by rw [← Category.assoc,b.pair,Category.assoc,a.pair,Category.assoc]
  inside i _ hx := a.inside i (b.inside i hx)

def identity (p : X ⟶ affine K) (f : Y ⟶ X) (C : Cover X m) : CoverMap p f C p f C (AlgHom.id ℂ K) where
  proj := 𝟙 _
  rel := 𝟙 _
  slot := by rw [spec_id,Category.id_comp,Category.comp_id]
  pair := by rw [Category.id_comp,Category.comp_id]
  inside _ _ hx := hx

theorem action_id (A : Regions C f) {k : ℕ} (z : A.Cohomology p k) :
    (identity p f C).change A A z = z := by
  have he (i : Cech.Index m) : (identity p f C).ring A A i = AlgHom.id ℂ _ := by
    apply spec_inj
    rw [CoverMap.ring,spec_recover,spec_id]
    exact A.inject _ (by rw [CoverMap.lift_fac,identity,Category.comp_id,Category.id_comp])
  let w := RelativeBase.Arrow.identity (A.covering p)
  have hh := ((identity p f C).algebraic A A).change_agrees k w
    (fun i x => sub_eq_zero.mpr (DFunLike.congr_fun (he i) x))
  exact (DFunLike.congr_fun hh z).trans (RelativeBase.Arrow.change_id k z)

end Reindex

namespace Patch.Map

variable {S X Y : Space} {p : X ⟶ S} {f : Y ⟶ X} {W V U : Patch S} (g : Map W V) (h : Map V U)
  [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  (A : Atlas p f U) (B : Atlas p f V) (C : Atlas p f W) {k : ℕ} (z : A.Classes k)

attribute [local irreducible] CoverIndependence.compare CoverMap.change Schemes.Regions.covering Embeddings.generators

theorem pull_id : (id U).pull A A k z = z := by
  let _ := locallyFinite (U.projection p)
  let _ := separated (U.projection p)
  let a := (id U).covered p A.cover f
  let b := Reindex.identity (U.projection p) (U.mark p f) A.cover
  have he := Reindex.independent (X := U.total p) (Z := U.total p) a b A.regions A.regions ((id U).regions A) A.regions (morphism_id p) z
  rw [CoverIndependence.compare_self,LinearEquiv.refl_apply] at he
  rw [pull_eq _ _ _ _ A.coordinates]
  simp only [Atlas.Classes,Atlas.change,Patch.Map.change,Patch.Map.atlas]
  exact he.symm.trans (Reindex.action_id A.regions z)

/-- Consecutive restrictions agree with direct restriction,
including arbitrary new choices of the intermediate cover. -/
theorem pull_comp : g.pull B C k (h.pull A B k z) = (g.comp h).pull A C k z := by
  let _ := locallyFinite (U.projection p)
  let _ := separated (U.projection p)
  let _ := locallyFinite (W.projection p)
  let _ := separated (W.projection p)
  let P := h.atlas A B.coordinates
  let Q := g.atlas P C.coordinates
  let T := (g.comp h).atlas A C.coordinates
  let a := h.covered p A.cover f
  let b := g.covered p P.cover f
  let d := (g.comp h).covered p A.cover f
  let c := Reindex.composite a b
  have he := Reindex.independent (X := U.total p) (Z := W.total p) c d A.regions A.regions Q.regions T.regions (g.morphism_comp h p) z
  rw [CoverIndependence.compare_self,LinearEquiv.refl_apply] at he
  have hg := Reindex.compose a A.regions P.regions b c rfl Q.regions z
  have hx : (g.comp h).change A C.coordinates k z =
      Q.change T k (g.change P C.coordinates k (h.change A B.coordinates k z)) := by
    rw [← hg] at he
    simp only [Q,T,Atlas.Classes,Atlas.change,Patch.Map.change,Patch.Map.atlas]
    exact he
  rw [h.pull_eq _ _ _ B.coordinates,g.pull_source,(g.comp h).pull_eq _ _ _ C.coordinates,hx,Atlas.change_twice]
  rw [g.pull_eq _ _ _ C.coordinates]

end Patch.Map

end Functorial
end SharpPeriods.LocalPeriods
