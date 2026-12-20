module

public import PeriodAlgebraicBundleSheaf.Source
public import PeriodFormalConnection
public import PeriodConnecting

@[expose] public section

/-! # Prolonging vector fields from an affine open to any smaller site -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheaf
open CategoryTheory AlgebraicGeometry LocalPeriods LocalPeriods.LocalClass AlgebraicBundle
open scoped Topology Schemes AlgebraicGeometry
open AlgebraicBundleAction (Vec)
open FormalConnection (Related)
variable {S X Y : Schemes.Space} {p : X ⟶ S} {f : Y ⟶ X}

namespace Site
variable (U : Op S) (B : Patch S) (h : range B.enter.left ⊆ U.val)
theorem regular : Spec.map (B.regular h) ≫ U.property.fromSpec = B.enter.left := by
  let t := isAffineOpen_top (Spec B.ring)
  have e := IsAffineOpen.SpecMap_appLE_fromSpec B.enter.left U.property t (B.above h)
  unfold Patch.regular
  rw [Spec.map_comp,Category.assoc,e,IsAffineOpen.fromSpec_top,← Scheme.isoSpec_Spec_hom]
  exact (Spec B.ring).isoSpec.hom_inv_id_assoc B.enter.left

def hom : Op.ring U →ₐ[ℂ] B.ring where
  __ := (B.regular h).hom
  commutes' z := by
    have e : CommRingCat.ofHom (algebraMap ℂ (Op.ring U)) ≫ B.regular h = CommRingCat.ofHom (algebraMap ℂ B.ring) := by
      apply Spec.map_injective
      rw [Spec.map_comp,Op.maps,← Category.assoc,regular]
      exact B.enter.w
    exact ConcreteCategory.congr_hom e z

theorem etale [IsOpenImmersion B.enter.left] : (hom U B h).toRingHom.Etale := by
  let g := Spec.map (B.regular h)
  have : IsOpenImmersion (g ≫ U.property.fromSpec) := (regular U B h).symm ▸ inferInstanceAs (IsOpenImmersion B.enter.left)
  let hU : IsAffineOpen U.val := U.property
  have := IsOpenImmersion.of_comp g hU.fromSpec
  exact (HasRingHomProperty.Spec_iff (P := @Etale) (φ := B.regular h)).mp inferInstance
end Site
end SharpPeriods.AlgebraicBundleSheaf


end

/-! ## Uniqueness, composition and bracket compatibility of restricted vector fields -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheaf
open CategoryTheory AlgebraicGeometry LocalPeriods LocalPeriods.LocalClass AlgebraicBundle
open scoped Topology Schemes AlgebraicGeometry
open AlgebraicBundleAction (Vec)
open FormalConnection (Related)
variable {S X Y : Schemes.Space} {p : X ⟶ S} {f : Y ⟶ X}

namespace Site
variable {U V : Op S} {A B : LocalClass.Site p f} (h : A.openSet≤U.val)
abbrev algebra := hom U A.patch h
abbrev Field (A : LocalClass.Site p f) := Vec A.patch.ring
abbrev Derv (U : Op S) := Vec (Op.ring U)
def slope (d : Derv U) : Field A := (AlgebraicBundleAction.Restriction.prolong _ (etale U A.patch h) d).choose
theorem relation (d : Derv U) : Related (algebra h) d (slope h d) :=
  (AlgebraicBundleAction.Restriction.prolong _ (etale U A.patch h) d).choose_spec
theorem unique {d : Derv U} {b : Field A} (e : Related (algebra h) d b) : slope h d = b := by
  apply sub_eq_zero.mp
  apply AlgebraicBundleAction.Restriction.etale _ (etale U A.patch h)
  exact fun x => sub_eq_zero.mpr ((relation h d x).trans (e x).symm)
theorem add (a b : Derv U) : slope h (a+b)=slope h a+slope h b := by
  apply unique
  intro x
  rw [Derivation.add_apply,relation h a,relation h b,Derivation.add_apply,map_add]
theorem smul (r : Op.ring U) (a : Derv U) : slope h (r • a)=algebra h r • slope h a := by
  apply unique
  intro x
  rw [Derivation.smul_apply,relation h a,Derivation.smul_apply,smul_eq_mul,smul_eq_mul,map_mul]
theorem bracket (a b c : Derv U) (e : ∀x,c x=a (b x)-b (a x)) (x : A.patch.ring) :
    slope h c x = slope h a (slope h b x) - slope h b (slope h a x) := by
  let z := Variation.Coordinates.commutator (slope h a) (slope h b)
  have hz : Related (algebra h) c z := by
    intro y
    change slope h a (slope h b (algebra h y)) - slope h b (slope h a (algebra h y)) = _
    rw [relation h b,relation h a,relation h a,relation h b,e,map_sub]
  rw [unique h hz]
  rfl

theorem extend (i : U ≤ V) {d : Derv V} {b : Derv U} (e : Related (Op.res V U i) d b) :
    slope (h.trans i) d = slope h b := by
  have t (x) : algebra h (Op.res V U i x)=algebra (h.trans i) x :=
    ConcreteCategory.congr_hom (A.patch.regular_restrict h i) x
  apply unique
  intro x
  rw [← t,relation h b,e,t]

theorem descend (i : B≤A) (d : Derv U) : Related (LocalClass.Site.arrow i).hom (slope h d)
    (slope ((show B.openSet ≤ A.openSet from i).trans h) d) := by
  let s := LocalClass.Site.arrow i
  let j := (show B.openSet ≤ A.openSet from i).trans h
  have t (x) : s.hom (algebra h x)=algebra j x :=
    ConcreteCategory.congr_hom (A.patch.regular_pull h s j) x
  have ht : s.hom.toRingHom.Etale := by
    have he : (Schemes.specMap s.hom).left ≫ A.patch.enter.left = B.patch.enter.left :=
      congrArg Over.Hom.left s.overBase
    have : IsOpenImmersion ((Schemes.specMap s.hom).left ≫ A.patch.enter.left) :=
      he.symm ▸ inferInstanceAs (IsOpenImmersion B.patch.enter.left)
    have := IsOpenImmersion.of_comp (Schemes.specMap s.hom).left A.patch.enter.left
    exact (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom s.hom.toRingHom)).mp
      (inferInstanceAs (Etale (Schemes.specMap s.hom).left))
  obtain ⟨e,he⟩ := AlgebraicBundleAction.Restriction.prolong _ ht (slope h d)
  have v : Related (algebra j) d e := by
    intro x
    rw [← t,he,relation h d,t]
  rw [unique j v]
  exact he
end Site
end SharpPeriods.AlgebraicBundleSheaf


end

/-! ## Natural Gauss–Manin differentiation on the affine sites -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheaf
open CategoryTheory AlgebraicGeometry LocalPeriods LocalPeriods.LocalClass AlgebraicBundle
open scoped Topology Schemes AlgebraicGeometry
open AlgebraicBundleAction (Vec)
open FormalConnection (Related)
variable {S X Y : Schemes.Space} {p : X ⟶ S} {f : Y ⟶ X}
open LocalClass.Site (res)
variable [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left] {k : ℕ}
namespace Site
open Schemes
attribute [local irreducible] CoverIndependence.compare Schemes.Regions.covering Embeddings.generators
variable {T W : Patch S} (A : Atlas p f T) (B : Atlas p f W) (v : W.Map T)
abbrev gauss (k : ℕ) : FormalConnection.Flat T.ring (A.Classes k) := FormalConnection.scheme A.regions (T.projection p) k

theorem pull {a b} (h : Related v.hom a b) (z : A.Classes k) :
    (gauss B k).apply b (v.pull A B k z) = v.pull A B k ((gauss A k).apply a z) := by
  let _ := locallyFinite (W.projection p)
  let _ := separated (W.projection p)
  let M := v.atlas A B.coordinates
  let w := v.change A B.coordinates k
  have he : (gauss M k).apply b (w z)=w ((gauss A k).apply a z) :=
    FormalConnection.base_change ((v.covered p A.cover f).algebraic A.regions (v.regions A))
      (Embeddings.generators _) (Embeddings.generators _) h z
  exact (FormalConnection.independent M.regions B.regions (W.projection p) k b (w z)).trans
    (congrArg (M.change B k) he)

variable {U : Op S} {I J : LocalClass.Site p f} (h : I.openSet≤U.val) (d : Derv U)
abbrev deriv := (gauss I.atlas k).apply (slope h d)
theorem smaller (i : J≤I) (z : I.Classes k) :
    deriv ((show J.openSet ≤ I.openSet from i).trans h) d (res i k z) = res i k (deriv h d z) :=
  pull I.atlas J.atlas (LocalClass.Site.arrow i) (descend h i d) z

attribute [local irreducible] FormalConnection.scheme LocalClass.Site.res LocalClass.Site.atPoint
variable [LocallyOfFiniteType S.hom] [QuasiCompact p.left] {x : S.left}
theorem coherent (j : J.openSet≤U.val) (hx : x∈I.openSet) (hy : x∈J.openSet) (z : I.Classes k) (v : J.Classes k)
    (e : I.atPoint x hx z = J.atPoint x hy v) : I.atPoint x hx (deriv h d z) = J.atPoint x hy (deriv j d v) := by
  unfold LocalClass.Site.atPoint at e
  have he := (LocalClass.equal_iff (a:=⟨I.rep z,hx⟩) (b:=⟨J.rep v,hy⟩)).mp e
  obtain ⟨B,hB,i,l,hv⟩ := he
  change B≤I at i
  change B≤J at l
  change res i k z = res l k v at hv
  rw [← LocalClass.Site.respects i _ x hB,← LocalClass.Site.respects l _ x hB,← smaller,← smaller,hv]
end Site
end SharpPeriods.AlgebraicBundleSheaf
