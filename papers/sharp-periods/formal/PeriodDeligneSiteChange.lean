module

public import PeriodDeligneGeneric
public import PeriodAlgebraicBundleRealization.Transfer

@[expose] public section

/-! # Retaining the geometric fiber after arbitrary tensor base change -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSiteChange
open AlgebraicBundleDiagram AlgebraicBundleBase DeligneGeneric DeligneLift
open DeligneAdapted (Point)
open scoped TensorProduct AffineRings
variable {K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
    {G:Diagram.Shape} {S:Rings K G} (x:Point L)

abbrev base : K→ₐ[ℂ]L := IsScalarTower.toAlgHom ℂ K L
abbrev pre : Point K := x.comp base
variable (J:Site S (pre x))
def member (i:G.Node) : entry L S i→ₐ[ℂ]J.T.R i := by
  let B := J.T.R i
  letI : Algebra K B := ((algebraMap ℂ B).comp (pre x).toRingHom).toAlgebra
  haveI : IsScalarTower ℂ K B := .of_algebraMap_eq fun a => congrArg (algebraMap ℂ B) ((pre x).commutes a).symm
  let u : L→ₐ[K]B := ⟨(algebraMap ℂ B).comp x.toRingHom,fun _ => rfl⟩
  let v : S.R i→ₐ[K]B := ⟨(J.q.map i).toRingHom,J.q.base i⟩
  exact (Algebra.TensorProduct.lift u v (fun _ _ => Commute.all _ _)).restrictScalars ℂ

theorem applied (i:G.Node) (a:L) (b:S.R i) :
    member x J i (a ⊗ₜ[K] b)=algebraMap ℂ (J.T.R i) (x a)*J.q.map i b := by
  let B := J.T.R i
  let _ : Algebra K B := ((algebraMap ℂ B).comp (pre x).toRingHom).toAlgebra
  let u : L→ₐ[K]B := ⟨(algebraMap ℂ B).comp x.toRingHom,fun _ => rfl⟩
  let v : S.R i→ₐ[K]B := ⟨(J.q.map i).toRingHom,J.q.base i⟩
  exact Algebra.TensorProduct.lift_tmul u v (fun _ _ => Commute.all _ _) a b

theorem right (i:G.Node) (b:S.R i) : member x J i ((incl L S).map i b)=J.q.map i b := by
  change member x J i (1 ⊗ₜ[K] b)=_
  rw [applied,map_one,map_one,one_mul]

def map : Morphism x (tensor L S) J.T.abs where
  map := member x J
  base i a := by
    change member x J i (a ⊗ₜ[K] 1)=_
    rw [applied,map_one,mul_one]
  square i j e y := by
    induction y using TensorProduct.inductionOn with
    | tmul a b =>
      change member x J j (a ⊗ₜ[K] S.map i j e b)=J.T.abs.map i j e (member x J i (a ⊗ₜ[K] b))
      rw [applied,applied,map_mul,AlgHom.commutes]
      exact congrArg _ (J.q.square i j e b)
    | add a b h t => rw [map_add,map_add,h,t,map_add,map_add]

theorem comp : (incl L S).comp (map x J)=J.q := by
  have he (v w:Morphism (pre x) S J.T.abs) (e:v.map=w.map) : v=w := by
    cases v;cases w;cases e;rfl
  exact he _ _ (funext fun i => AlgHom.ext (right x J i))

end SharpPeriods.DeligneSiteChange


end

/-! ## The tensor fiber retains quotient kernels and Cartesian points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSiteChange
open AlgebraicBundleDiagram AlgebraicBundleBase DeligneGeneric DeligneLift
open DeligneAdapted (Point)
open scoped TensorProduct AffineRings
variable {K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
    {G:Diagram.Shape} {S:Rings K G} (x:Point L)

variable (J:Site S (pre x))
theorem reduce (i:G.Node) (v:entry L S i) : ∃u:S.R i,v-(incl L S).map i u∈multiples (RingHom.ker x) (entry L S i) := by
  induction v using TensorProduct.inductionOn with
  | tmul a b =>
    let t := algebraMap ℂ K (x a)
    have c : a-algebraMap K L t∈RingHom.ker x := by
      change x (a-algebraMap K L (algebraMap ℂ K (x a)))=0
      rw [map_sub,←IsScalarTower.algebraMap_apply ℂ K,x.commutes]
      exact sub_self _
    refine ⟨algebraMap K (S.R i) t*b,?_⟩
    rw [map_mul,(incl L S).base]
    have q : a ⊗ₜ[K] b=a • ((incl L S).map i b) := by
      change _=a • (1 ⊗ₜ[K] b)
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [q,←Algebra.smul_def,←sub_smul]
    exact Submodule.smul_mem_smul c Submodule.mem_top
  | add a b h d =>
    obtain ⟨a',u⟩ := h
    obtain ⟨b',v⟩ := d
    refine ⟨a'+b',?_⟩
    rw [map_add,add_sub_add_comm]
    exact Submodule.add_mem _ u v

theorem exact : DeligneSpecialize.Exact (map x J) := by
  intro i
  let I := multiples (RingHom.ker x) (entry L S i)
  have c {a} (ha:a∈I) : member x J i a=0 := by
    refine Submodule.smul_induction_on ha ?_ (fun _ _ h g => by rw [map_add,h,g,add_zero])
    intro u hu t _
    rw [Algebra.smul_def,map_mul,show member x J i (algebraMap L _ u)=_ from (map x J).base i u,
      show x u=0 from hu,map_zero,zero_mul]
  have b {v} (hv:v∈multiples (RingHom.ker (pre (K:=K) x)) (S.R i)) : (incl L S).map i v∈I := by
    refine Submodule.smul_induction_on hv ?_ (fun _ _ a d => by rw [map_add];exact I.add_mem a d)
    intro u hu t _
    rw [Algebra.smul_def,map_mul,(incl L S).base,←Algebra.smul_def]
    exact Submodule.smul_mem_smul (show base u∈RingHom.ker x from hu) Submodule.mem_top
  refine ⟨fun y => ?_,fun z => ⟨algebraMap ℂ L z,x.commutes z⟩,fun v hv => ?_⟩
  · obtain ⟨u,hu⟩ := (J.exact i).onto y
    exact ⟨(incl L S).map i u,(right x J i u).trans hu⟩
  obtain ⟨w,hw⟩ := reduce x i v
  have y := c hw
  rw [map_sub,right,sub_eq_zero] at y
  exact (sub_add_cancel v _) ▸ I.add_mem hw (b ((J.exact i).kill w (y.symm.trans hv)))

end SharpPeriods.DeligneSiteChange


end

/-! ## Integration is unchanged on a fixed geometric fiber -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSiteChange
open AlgebraicBundleDiagram AlgebraicBundleBase DeligneGeneric DeligneLift
open DeligneAdapted (Point)
open scoped TensorProduct AffineRings
variable {K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
    {G:Diagram.Shape} {S:Rings K G} (x:Point L)

omit [Algebra K L] [IsScalarTower ℂ K L] in
theorem cancel {M:Type} [CommRing M] [Algebra ℂ M] {p:K→ₐ[ℂ]L} {u:L→ₐ[ℂ]M}
    {U:Rings L G} {V:Rings M G} (v:Morphism p S U) (g:Morphism u U V)
    (a:v.Cartesian) (b:(v.comp g).Cartesian) : g.Cartesian where
  unique i y z h e := b.unique _ _ _ h (congrArg (v.point i) e)
  joins i _ _ y z h := by
    obtain ⟨q,hq,gq⟩ := b.joins i y ((v.point i).comp z) (fun t => by
      change S.projection i (v.point i (z t))=_
      rw [v.projection,h];rfl)
    exact ⟨q,hq,fun t => a.unique i _ _ (by rw [g.projection,hq,h]) (gq t)⟩

variable (J:Site S (pre x))
abbrev shift : Site (tensor L S) x where
  T := J.T
  E := J.E
  q := map x J
  cartesian := cancel (incl L S) _ (cartesian L S) (by rw [comp];exact J.cartesian)
  exact := exact x J

variable (k:ℕ)
abbrev transform := (J.integrate k).symm.trans ((shift x J).integrate k)

theorem reads [Algebra.FiniteType ℂ K] [Algebra.FiniteType ℂ L] (E:S.Presentation)
    (U:(tensor L S).Presentation) (z:S.H k) :
    transform x J k (AlgebraicBundlePeriod.period S E (pre x) k z)=
      AlgebraicBundlePeriod.period (tensor L S) U x k ((incl L S).coho k z) := by
  rw [←Site.reads J,←Site.reads (shift x J),transform,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  change _=(shift x J).integrate k ((map x J).coho k ((incl L S).coho k z))
  rw [←Morphism.homology,comp]

variable {k} {B:DeligneRelative.Levels G} (D:Input S B k (pre x))
def comparison := (transform x D.site k).symm.trans D.cmp
theorem agrees : ((shift x D.site).integrate k).trans (comparison x D)=D.identify := by
  apply LinearEquiv.ext
  intro u
  change D.cmp (D.site.integrate k (((shift x D.site).integrate k).symm ((shift x D.site).integrate k u)))=_
  rw [LinearEquiv.symm_apply_apply];rfl
abbrev input : Input (tensor L S) B k x where
  site := shift x D.site
  V := D.V
  L := D.L
  M := D.M
  cmp := comparison x D
  w j := by rw [agrees];exact D.w j
  f p := by rw [agrees];exact D.f p

end SharpPeriods.DeligneSiteChange


end

/-! ## Base change on the actual Betti functional -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSiteChange
open AlgebraicBundleDiagram AlgebraicBundleBase DeligneGeneric DeligneLift
open DeligneAdapted (Point)
open scoped TensorProduct AffineRings
variable {K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
    {G:Diagram.Shape} {S:Rings K G} (x:Point L)

variable (J:Site S (pre x)) (k:ℕ)
theorem point_square : ((incl L S).fiber x).comp (map x J).place=J.q.place := by
  rw [←comp x J]
  rfl

theorem cycle (b:J.T.space.Betti k) :
    ((incl L S).fiber x).betti k ((shift x J).order k b)=J.order k b := by
  let u := (map x J).place
  let v := (incl L S).fiber x
  have a : v.betti k (u.betti k b)=(v.comp u).betti k b := by
    obtain ⟨z,rfl⟩ := (J.T.abs.space.identify k).surjective b
    rw [u.betti_apply,v.betti_apply,Diagram.System.Morphism.betti_apply,Diagram.System.Morphism.classes_comp]
  rw [show v.comp u=J.q.place from point_square x J] at a
  exact a

theorem betti : (transform x J k).toLinearMap=(((incl L S).fiber x).betti k).dualMap := by
  apply LinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := (J.integrate k).surjective v
  apply LinearMap.ext
  intro b
  obtain ⟨t,rfl⟩ := ((shift x J).order k).surjective b
  change (transform x J k (J.integrate k z)) ((shift x J).order k t)=
    (J.integrate k z) (((incl L S).fiber x).betti k ((shift x J).order k t))
  rw [cycle x J k t,transform,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  change J.T.pair J.E k z (((shift x J).order k).symm ((shift x J).order k t))=
    J.T.pair J.E k z ((J.order k).symm (J.order k t))
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

structure Claims : Prop where
  ordinary : ∀{K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
    {G:Diagram.Shape} {S:Rings K G} (x:Point L) (J:Site S (pre x)) (k:ℕ),
    (transform x J k).toLinearMap=(((incl L S).fiber x).betti k).dualMap
  compatible : ∀{K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
    {G:Diagram.Shape} {S:Rings K G} (x:Point L) {k:ℕ} {B:DeligneRelative.Levels G} (D:Input S B k (pre x)),
    (input x D).identify=D.identify
theorem verified : Claims := ⟨@betti,@agrees⟩

end SharpPeriods.DeligneSiteChange
