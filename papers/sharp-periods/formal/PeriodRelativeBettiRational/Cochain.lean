module

public import PeriodRelativeBettiRational.Opens
public import PeriodRelativeBettiScalar

@[expose] public section

/-!
# The canonical map on rational cochains after change of coefficients
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Rational

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite RelativeBetti.Kronecker

instance : exc.Additive := exc.additive_of_preserves_binary_products

abbrev extendN := exc.mapHomologicalComplex sh

def u (V : ModQ) (v : V) : exc.obj V := scalarAdj.unit.app V v

theorem u_nat {V W : ModQ} (f : V ⟶ W) (x : V) : u W (f x) = exc.map f (u V x) :=
  ConcreteCategory.congr_hom (scalarAdj.unit.naturality f) x

theorem u_ext {V : ModQ} {B : ModC} {f g : exc.obj V ⟶ B} (h : ∀ x, f (u V x) = g (u V x)) : f = g := by
  apply (scalarAdj.homEquiv V B).injective
  exact ModuleCat.hom_ext (LinearMap.ext h)

def mate {V : ModQ} {B : ModC} (f : V ⟶ res.obj B) : exc.obj V ⟶ B :=
  (scalarAdj.homEquiv V B).symm f

theorem mate_apply {V : ModQ} {B : ModC} (f : V ⟶ res.obj B) (x : V) :
    mate f (u _ x) = f x :=
  ConcreteCategory.congr_hom ((scalarAdj.homEquiv V B).apply_symm_apply f) x

variable (P : TopPair.{0}) (k : ℕ)

def coeffIn : (cochains ℚ P).X k ⟶ res.obj ((cochains ℂ P).X k) :=
  linear (Scalar.onCo P k Scalar.castQ)

def coeffMap : exc.obj ((cochains ℚ P).X k) ⟶ (cochains ℂ P).X k :=
  mate (coeffIn P k)

theorem coeff_apply (x : (cochains ℚ P).X k) :
    coeffMap P k (u _ x) = coeffIn P k x := mate_apply (coeffIn P k) x

def coef : extendN.obj (cochains ℚ P) ⟶ cochains ℂ P where
  f := coeffMap P
  comm' i j _ := by
    refine u_ext (V := (cochains ℚ P).X i) (B := (cochains ℂ P).X j) fun x => ?_
    change (cochains ℂ P).d i j (coeffMap P i (u _ x)) = coeffMap P j (exc.map ((cochains ℚ P).d i j) (u _ x))
    erw [← u_nat,coeff_apply P i,coeff_apply P j]
    exact (Scalar.onCo_d P i Scalar.castQ j x).symm

abbrev pointMap (R : Type) [CommRing R] {W : TopPair.{0}} (f : P ⟶ W) :
    (cochains R W).X k ⟶ (cochains R P).X k := ((cochainFunctor R).map f.op).f k

theorem coef_comm {W : TopPair.{0}} (f : P ⟶ W) :
    exc.map (pointMap P k ℚ f) ≫ coeffMap P k = coeffMap W k ≫ pointMap P k ℂ f := by
  refine u_ext (V := (cochains ℚ W).X k) (B := (cochains ℂ P).X k) fun x => ?_
  change coeffMap P k (exc.map (pointMap P k ℚ f) (u _ x)) = pointMap P k ℂ f (coeffMap W k (u _ x))
  rw [← u_nat,coeff_apply W k,coeff_apply P k]
  exact Scalar.onCo_map P k Scalar.castQ f x

def coefHomology : exc.obj (cohom ℚ P k) ⟶ cohom ℂ P k :=
  (((cochains ℚ P).sc k).mapHomologyIso exc).inv ≫ homologyMap (coef P) k

theorem coef_eval (x : cohom ℚ P k) :
    Scalar.identify ℂ P k (coefHomology P k (u _ x)) = Scalar.includeQ P k x := by
  obtain ⟨a,rfl⟩ := onto ((cochains ℚ P).sc k) x
  let L := (cochains ℚ P).sc k
  let y : Closed (L.map exc) := ⟨u _ a.val,by
    change exc.map L.g (u _ a.val) = 0
    rw [← u_nat,show L.g a.val = 0 from a.2]
    exact map_zero ((scalarAdj.unit.app L.X₃).hom)⟩
  let f := (shortComplexFunctor ModC sh k).map (coef P)
  have e : mapped f y = Scalar.liftCocycle P k Scalar.castQ a :=
    Subtype.ext (coeff_apply P k _)
  change Scalar.identify ℂ P k (ShortComplex.homologyMap f ((L.mapHomologyIso exc).inv (u _ (cls L a)))) = _
  erw [Scalar.map_cls exc u u_nat L a y rfl,class_map,e]
  exact (Scalar.post_cls P k Scalar.castQ a).symm

end SharpPeriods.RelativeBetti.Rational
