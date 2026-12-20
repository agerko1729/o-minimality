module

public import PeriodAlgebraicBundleRestriction.Affine

@[expose] public section

/-! # Arbitrary algebraic base maps in local bundle charts -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRestriction

open AlgebraicBundle CategoryTheory AlgebraicGeometry
open scoped Topology AlgebraicGeometry Schemes AffineArithmetic
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
    {M : X.left.Modules} {N : Y.left.Modules}
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
    {F : Connection M} {G : Connection N}

open ArithmeticPullback
variable (f : X ⟶ Y) (e : Identifies F G id (Schemes.along f))
    {U : X.left.Opens} {V : Y.left.Opens}

def Represents (s : Γ(N,V)) (t : Γ(M,U)) :=
  ∀ x,Schemes.origin x ∈ U → ∀ b : Dual M x,b.eval t = (e.equiv x b).eval s
def Factors (D : Chart M) (C : Chart N) (q : C.ring →ₐ[ℂ] D.ring) :=
  Schemes.along f ∘ inclusion D = base C q

theorem charts (h : U ≤ f.left ⁻¹ᵁ V) (x : X.left) (hx : x∈U) :
    ∃ (D : Chart M) (C : Chart N) (q : C.ring →ₐ[ℂ] D.ring),x∈D.U.val ∧ D.U.val≤U ∧
      C.U.val≤V ∧ D.U.val ≤ f.left ⁻¹ᵁ C.U.val ∧ Factors f D C q := by
  obtain ⟨C,hc,he⟩ := shrink N V (f.left x) (h hx)
  obtain ⟨D,hd,hD⟩ := shrink M (U ⊓ f.left ⁻¹ᵁ C.U.val) x ⟨hx,hc⟩
  let j : Schemes.affine C.ring ⟶ Y := (Op.chart C.U).enter
  let i : Schemes.affine D.ring ⟶ X := (Op.chart D.U).enter
  have : IsOpenImmersion j.left := (Op.chart C.U).opened
  let k := i ≫ f
  have hk : range k.left ⊆ range j.left := by
    rw [show range j.left = C.U.val from C.U.property.range_fromSpec]
    rintro _ ⟨z,rfl⟩
    exact (hD (show i.left z ∈ D.U.val from D.U.property.range_fromSpec.subset (mem_range_self z))).2
  let q : C.ring →ₐ[ℂ] D.ring := Schemes.algebraMapOf (Schemes.lift j k hk)
  have heq : Schemes.specMap q ≫ j = k := by
    rw [show Schemes.specMap q = _ from Schemes.spec_recover _]
    exact Schemes.lift_fac j k hk
  refine ⟨D,C,q,hd,hD.trans inf_le_left,he,hD.trans inf_le_right,funext fun y => ?_⟩
  rw [Function.comp_apply,inclusion_eq,base_eq]
  change (y ≫ i) ≫ f = y ≫ (Schemes.specMap q ≫ j)
  rw [Category.assoc,heq]

omit [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] in
theorem cover (D : Chart M) {x} (hx : x∈Op.locus D.U) :
    ∃ y,inclusion D y = x := by
  refine ⟨Schemes.specMap (Op.char D.U hx),?_⟩
  unfold ArithmeticPullback.inclusion base FreeConnection.read
  rw [AlgHom.comp_id,show Schemes.algebraMapOf _ = Op.char D.U hx from Schemes.spec_inj (Schemes.spec_recover _),Op.point_char]

variable (D : Chart M) (C : Chart N) (q : C.ring →ₐ[ℂ] D.ring)
    (hF : Rational F) (hG : RegularSingular G)
include hF hG in
theorem transfer {u : Schemes.Point (FreeConnection.space D.ring) → Schemes.Point Y} (h : u=base C q)
    (b : Identifies F G (inclusion D) u) (v : C.sections) :
    ∃ s : D.sections,∀ y a,a.eval s = (b.equiv y a).eval v := by
  subst u;exact Local.realizes D C q b hF hG v
include hF hG in
theorem chart (h : Factors f D C q) (v : C.sections) :
    ∃t : D.sections,Represents f e v t := by
  let b := e.comp (inclusion D) (ArithmeticPullback.continuous D _)
  obtain ⟨s,hs⟩ := transfer D C q hF hG h b v
  refine ⟨s,fun x hx a => ?_⟩
  obtain ⟨y,rfl⟩ := cover D hx
  exact hs y a

end SharpPeriods.AlgebraicBundleRestriction


end

/-! ## Unique matching algebraic sections over the whole preimage -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRestriction

open AlgebraicBundle CategoryTheory AlgebraicGeometry
open scoped Topology AlgebraicGeometry Schemes AffineArithmetic
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
    {M : X.left.Modules} {N : Y.left.Modules}
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
    {F : Connection M} {G : Connection N}

open ArithmeticPullback
variable (f : X ⟶ Y) (e : Identifies F G id (Schemes.along f))
    {U : X.left.Opens} {V : Y.left.Opens}

variable (hF : Rational F) (hG : RegularSingular G)
include hF hG in
theorem locally (h : U ≤ f.left ⁻¹ᵁ V) (x : X.left) (hx : x∈U) :
    ∃ D : Chart M,x∈D.U.val ∧ D.U.val≤U ∧ ∀ s : Γ(N,V),∃ t : D.sections,Represents f e s t := by
  obtain ⟨D,C,q,hx,hu,hv,hi,he⟩ := charts (M := M) (N := N) f h x hx
  refine ⟨D,hx,hu,fun s => ?_⟩
  obtain ⟨t,ht⟩ := chart f e D C q hF hG he (Stalk.cut N hv s)
  exact ⟨t,fun y hy b => (ht y hy b).trans ((e.equiv y b).restrict hv (hi hy) s)⟩
omit [Smooth Y.hom] [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N] in
theorem unique {s : Γ(N,V)} {t t' : Γ(M,U)}
    (h : Represents f e s t) (h' : Represents f e s t') : t=t' :=
  RationalMorphism.separates _ _ (fun x hx a => (h x hx a).trans (h' x hx a).symm)
include hF hG in
theorem restriction (h : U ≤ f.left ⁻¹ᵁ V) (s : Γ(N,V)) : ∃! t : Γ(M,U),Represents f e s t := by
  choose D hD i g using fun x : U => locally f e hF hG h x.val x.prop
  let T := fun x => (D x).U.val
  choose w hw using fun x => g x s
  have hc : M.presheaf.IsCompatible T w := by
    intro j k
    change Stalk.cut M (show T j ⊓ T k ≤ T j from inf_le_left) (w j) =
      Stalk.cut M (show T j ⊓ T k ≤ T k from inf_le_right) (w k)
    apply RationalMorphism.separates
    intro p hp a
    rw [a.restrict _ hp,a.restrict _ hp,hw j p hp.1,hw k p hp.2]
  obtain ⟨t,ht,_⟩ := (RationalMorphism.sheaf M).existsUnique_gluing' T U (fun x => homOfLE (i x))
    (RationalMorphism.covers T hD) w hc
  have e' : Represents f e s t := by
    intro p hp a
    let x : U := ⟨Schemes.origin p,hp⟩
    have he : Stalk.cut M (i x) t = w x := ht x
    rw [← a.restrict (i x) (hD x),he]
    exact hw x p (hD x) a
  exact ⟨t,e',fun _ y => unique f e y e'⟩

end SharpPeriods.AlgebraicBundleRestriction
