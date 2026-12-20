module

public import PeriodAlgebraicBundleFree.Stalks
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Topology.Sheaves.Abelian

@[expose] public section

/-! # A closed complex specialization in a smooth affine neighborhood -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundleFree

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry
variable {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]

theorem complex_quotient (I : Ideal A) [I.IsMaximal] : ∃ p : A →ₐ[ℂ] ℂ, RingHom.ker p = I := by
  let _ := Ideal.Quotient.field I
  let _ := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ I)
  let e := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ I)) (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ))
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ I),?_⟩
  ext a
  change e.symm (Ideal.Quotient.mk I a) = 0 ↔ _
  rw [map_eq_zero_iff e.symm e.symm.injective,Ideal.Quotient.eq_zero_iff_mem]

variable {X : Schemes.Space} [Smooth X.hom]

theorem specializes (x : X.left) : ∃ p : FieldPoint X ℂ, x ⤳ p.center := by
  obtain ⟨U,hx,_⟩ := Op.neighborhood (X := X) ⊤ x trivial
  let s := (U.property.primeIdealOf ⟨x,hx⟩)
  obtain ⟨I,hI,hi⟩ := s.asIdeal.exists_le_maximal s.isPrime.ne_top
  obtain ⟨g,hg⟩ := complex_quotient I
  let p := FieldPoint.ofMap U g
  have hp := FieldPoint.from_mem U g
  let r := U.property.primeIdealOf ⟨p.center,hp⟩
  have hr : r.asIdeal = I := by
    rw [show r.asIdeal = _ from p.stalk_prime U hp,FieldPoint.on_from,hg]
  have h : s ⤳ r := (PrimeSpectrum.le_iff_specializes _ _).mp (show s.asIdeal ≤ r.asIdeal from hr.symm ▸ hi)
  have hl := h.map U.property.isoSpec.inv.continuous
  change U.property.isoSpec.inv (U.property.isoSpec.hom _) ⤳ U.property.isoSpec.inv (U.property.isoSpec.hom _) at hl
  have he (z : U.val) : U.property.isoSpec.inv (U.property.isoSpec.hom z) = z :=
    congrArg (fun f : U.val.toScheme ⟶ U.val.toScheme => f z) U.property.isoSpec.hom_inv_id
  rw [he,he] at hl
  exact ⟨p,hl.map U.val.ι.continuous⟩

end SharpPeriods.AlgebraicBundleFree


end

/-! ## Lifting a local section through an epimorphism on an open -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundleFree.Site

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry
variable {X : Scheme.{0}} (U : X.Opens)

abbrev J := (Opens.grothendieckTopology X.toTopCat).over U
abbrev O := X.ringCatSheaf.over U
abbrev Obj := SheafOfModules.{0} (O U)
abbrev forget := SheafOfModules.toSheaf.{0} (O U)
abbrev sheafify := PresheafOfModules.sheafification.{0} (𝟙 (O U).obj)

set_option backward.isDefEq.respectTransparency false in
private theorem colimits : PreservesFiniteColimits (forget U) := by
  have _ : PreservesFiniteColimits (sheafify U ⋙ forget U) :=
    comp_preservesFiniteColimits (PresheafOfModules.toPresheaf (O U).obj)
      (presheafToSheaf _ AddCommGrpCat)
  refine ⟨fun J _ _ => ⟨fun {F} => ?_⟩⟩
  let K := F ⋙ SheafOfModules.forget (O U)
  let e : F ≅ K ⋙ sheafify U := Functor.isoWhiskerLeft F
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 (O U).obj)).counit).symm
  have _ : PreservesColimit (K ⋙ sheafify U) (forget U) :=
    preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves (sheafify U) (colimit.isColimit K))
      (isColimitOfPreserves (sheafify U ⋙ forget U) (colimit.isColimit K))
  exact preservesColimit_of_iso_diagram (forget U) e.symm

private theorem locally {P Q : Sheaf (J U) AddCommGrpCat.{0}} (f : P ⟶ Q) [Epi f] : Sheaf.IsLocallySurjective f := by
  let a := (sheafToPresheaf (J U) AddCommGrpCat.{0}).map f
  let L := presheafToSheaf (J U) AddCommGrpCat.{0}
  let e := (sheafificationAdjunction (J U) AddCommGrpCat.{0}).counit
  have _ : Epi (L.map a) := by
    have h : L.map a ≫ e.app Q = e.app P ≫ f := e.naturality f
    rw [show L.map a = (e.app P ≫ f) ≫ inv (e.app Q) from (IsIso.eq_comp_inv _).mpr h]
    infer_instance
  have _ : Epi (L.map (Abelian.image.ι a)) :=
    epi_of_epi_fac ((L.map_comp _ _).symm.trans (congrArg L.map (Abelian.image.fac a)))
  have _ : Mono (L.map (Abelian.image.ι a)) := L.map_mono _
  have _ := isIso_of_mono_of_epi (L.map (Abelian.image.ι a))
  have _ : Presheaf.IsLocallySurjective (J U) (Abelian.factorThruImage a) :=
    Presheaf.isLocallySurjective_of_surjective _ _ fun W =>
      (AddCommGrpCat.epi_iff_surjective _).mp inferInstance
  change Presheaf.IsLocallySurjective (J U) a
  have _ : Presheaf.IsLocallySurjective (J U) (Abelian.image.ι a) :=
    (Presheaf.isLocallySurjective_presheafToSheaf_map_iff _ _).mp inferInstance
  rw [← Abelian.image.fac a]
  infer_instance

variable {U} {P Q : Obj U} {V W : X.Opens}
abbrev arg (h : V ≤ U) := Over.mk (homOfLE h)
abbrev val (Q : Obj U) (h : V ≤ U) : ModuleCat Γ(X,V) := Q.val.obj (.op (arg h))
abbrev liftHom (h : V ≤ U) (k : W ≤ V) : arg (k.trans h) ⟶ arg h := Over.homMk (homOfLE k)
abbrev atOpen (f : P ⟶ Q) (h : V ≤ U) : val P h →ₗ[Γ(X,V)] val Q h := (f.val.app (.op (arg h))).hom
abbrev cut (Q : Obj U) (h : V ≤ U) (k : W ≤ V) : val Q h →+ val Q (k.trans h) :=
  (Q.val.presheaf.map (liftHom h k).op).hom

theorem lift (f : P ⟶ Q) [Epi f] (h : V ≤ U) (x : X) (hx : x ∈ V) (v : val Q h) :
    ∃ (W : X.Opens) (k : W ≤ V), x ∈ W ∧ ∃ z : val P (k.trans h), atOpen f (k.trans h) z = cut Q h k v := by
  let _ := colimits U
  let g := (forget U).map f
  have _ : Epi g := (forget U).map_epi f
  have _ := locally U g
  have e := Presheaf.imageSieve_mem (J U) g.hom (U := .op (arg h)) v
  obtain ⟨W,a,ha,hw⟩ := e x hx
  obtain ⟨z,hz⟩ := (Sieve.overEquiv_iff _ _).mp ha
  exact ⟨W,leOfHom a,hw,z,hz⟩

end SharpPeriods.AlgebraicBundleFree.Site


end

/-! ## Finite generating sections generate on every stalk -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundleFree.Site

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry
variable {X : Scheme.{0}} {U V W : X.Opens} {I : Type} {P Q R : Obj U}

def row (g : Frame.Free U I ⟶ Q) (i : I) := SheafOfModules.ιFree i ≫ g

def coordinate (i : I) : Frame.Free U I ⟶ Frame.One U := Sigma.desc (fun j => if j=i then 𝟙 (Frame.One U) else 0)

theorem single (i j : I) : SheafOfModules.ιFree j ≫ coordinate (U := U) i = if j=i then 𝟙 (Frame.One U) else 0 :=
  Sigma.ι_comp_desc (fun k => if k=i then 𝟙 (Frame.One U) else 0) j

theorem ext {a b : Frame.Free U I ⟶ Q} (h : ∀ i, row a i = row b i) : a = b := Sigma.hom_ext a b h

theorem total [Fintype I] (g : Frame.Free U I ⟶ Q) : ∑ i, coordinate i ≫ row g i = g := by
  apply ext
  intro i
  rw [row,Preadditive.comp_sum,Finset.sum_eq_single i]
  · simp only [← Category.assoc,single,↓reduceIte,Category.id_comp]
  · intro j _ he
    simp only [← Category.assoc,single,ite_eq_right he.symm,zero_comp]
  simp

def evaluate (h : V ≤ U) (a : val P h) : (P ⟶ Q) →+ val Q h :=
  { toFun := fun f => atOpen f h a, map_zero' := rfl, map_add' := fun _ _ => rfl }

def sectionAt (h : V ≤ U) : (Frame.One U ⟶ Q) →+ val Q h := evaluate h (1 : Γ(X,V))

theorem sectionAt_apply (h : V ≤ U) (s : Frame.One U ⟶ Q) (a : Γ(X,V)) : atOpen s h a = a • sectionAt h s := by
  let L : Γ(X,V) →ₗ[Γ(X,V)] val Q h := atOpen s h
  change L a = a • L 1
  rw [← map_smul,smul_eq_mul,mul_one]

theorem res (h : V ≤ U) (k : W ≤ V) (s : Frame.One U ⟶ Q) :
    cut Q h k (sectionAt h s) = sectionAt (k.trans h) s := by
  have e := ConcreteCategory.congr_hom (s.val.naturality (liftHom h k).op) (1 : Γ(X,V))
  change atOpen s (k.trans h) (Stalk.cutRing k 1) = _ at e
  rw [map_one] at e
  exact e.symm

theorem combination [Fintype I] (h : V ≤ U) (g : Frame.Free U I ⟶ Q) (a : val (Frame.Free U I) h) :
    atOpen g h a = ∑ i, (show Γ(X,V) from atOpen (coordinate i) h a) • sectionAt h (row g i) := by
  have e := (congrArg (evaluate h a) (total g)).symm
  rw [map_sum] at e
  exact e.trans (Finset.sum_congr rfl fun i _ => sectionAt_apply h (row g i) _)

variable {M : X.Modules} (g : Frame.Free U I ⟶ Frame.Local M U)

def generator (i : I) : Γ(M,U) := sectionAt le_rfl (row g i)

theorem gen_res (h : V ≤ U) (i : I) : Stalk.cut M h (generator g i) = sectionAt h (row g i) :=
  res le_rfl h (row g i)

variable [Fintype I] [Epi g]

theorem spans (x : X) (hx : x ∈ U) : Submodule.span (Stalk.ring x) (range (Stalk.germ M x hx ∘ generator g)) = ⊤ := by
  apply top_unique
  intro w _
  obtain ⟨V,h,hv,a,ha⟩ := Stalk.representative M x hx w
  obtain ⟨W,k,hw,b,hb⟩ := lift g h x hv a
  let c : I → Γ(X,W) := fun i => atOpen (coordinate i) (k.trans h) b
  have he : Stalk.cut M k a = ∑ i, c i • Stalk.cut M (k.trans h) (generator g i) := by
    simp_rw [gen_res]
    exact hb.symm.trans (combination _ g b)
  refine (Submodule.mem_span_range_iff_exists_fun (Stalk.ring x)).mpr ⟨fun i => Stalk.scalar x hw (c i),?_⟩
  have eqn := congrArg (Stalk.germ M x hw) he
  simpa only [Stalk.germ_cut,ha,map_sum,Stalk.germ_smul,comp_apply] using eqn.symm

theorem finite [SheafOfModules.IsFiniteType M] (x : X) : Module.Finite (Stalk.ring x) (Stalk.space M x) := by
  obtain ⟨S,hS⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  obtain ⟨i,hi⟩ := Frame.covered S x
  let _ := hS.isFiniteType i
  let _ := Fintype.ofFinite (S.generators i).I
  refine ⟨?_⟩
  rw [← spans (S.generators i).π x hi]
  exact Submodule.fg_span (finite_range _)

end SharpPeriods.AlgebraicBundleFree.Site
