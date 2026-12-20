module

public import PeriodAlgebraicBundleSaturated
public import PeriodAlgebraicBundleBase.Change
public import PeriodAlgebraicBundleDiagram.Rings
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient
public import PeriodAlgebraicBundleCut.Open

@[expose] public section

/-! # Completed differential forms and their scalar actions under change of base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAdic
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleSaturated AlgebraicBundleUnion DeRham
open AlgebraicBundleCut (Action Semi)
variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    {A B : Type} [CommRing A] [Algebra ℂ A] [Algebra K A] [IsScalarTower ℂ K A]
    [CommRing B] [Algebra ℂ B] [Algebra L B] [IsScalarTower ℂ L B]
    {p : K →ₐ[ℂ] L} (f : RelativeBase.Lift p.toRingHom A B) {I : Ideal A} {J : Ideal B}

attribute [local instance] Formal.scalar AlgebraicBundleRelative.scalar
variable (K I)
def action : Action K (Formal.total K I).E :=
  (Algebra.lsmul ℂ ℂ (Formal.Forms K I) (A:=A)).comp (IsScalarTower.toAlgHom ℂ K A)
abbrev complex : Data K where
  C := Formal.total K I
  act := action K I
  diff b x := funext fun n => by
    cases n with
    | zero => exact (smul_zero (algebraMap K A b)).symm
    | succ n => exact constant_scale (x n) b
variable (A)
abbrev plain : Data K where
  C := AlgebraicBundleRelative.total K A
  act := (AlgebraicBundleRelative.mult K A).comp (IsScalarTower.toAlgHom ℂ K A)
  diff b x := funext fun n => by
    cases n with
    | zero => exact (smul_zero (algebraMap K A b)).symm
    | succ n =>
      change d K A n (algebraMap K A b • x n)=algebraMap K A b • d K A n (x n)
      rw [leibniz,wedge_base,LinearMap.zero_apply,add_zero]

variable {K I A}
theorem complex_eq (a : K) (x : (complex K I).C.E) (n) :
    (complex K I).act a x n=algebraMap K A a • x n := rfl
theorem plain_eq (a : K) (x : (plain K A).C.E) (n) :
    (plain K A).act a x n=algebraMap K A a • x n := rfl
theorem complex_scalar (a : ℂ) : f.map (algebraMap ℂ A a)=algebraMap ℂ B a := by
  rw [IsScalarTower.algebraMap_apply ℂ K A,f.base,IsScalarTower.algebraMap_apply ℂ L B]
  exact congrArg _ (p.commutes _)
variable (h : I≤J.comap f.map)
def arrow : Map (complex K I).C (complex L J).C where
  f := { toFun := fun x n => f.forward h n (x n)
         map_add' := fun _ _ => funext fun n => map_add _ _ _
         map_smul' := fun b x => funext fun n => by
           change f.forward h n (b • x n)=b • f.forward h n (x n)
           rw [← IsScalarTower.algebraMap_smul A b,f.scale,complex_scalar f,IsScalarTower.algebraMap_smul] }
  chain x := funext fun n => by
    cases n with
    | zero => exact (map_zero (f.forward h 0)).symm
    | succ n => exact (f.differentiate h (x n)).symm
def ordinary : Map (plain K A).C (plain L B).C where
  f := { toFun := fun x n => f.pull n (x n)
         map_add' := fun _ _ => funext fun n => map_add _ _ _
         map_smul' := fun b x => funext fun n => by
           change f.pull n (b • x n)=b • f.pull n (x n)
           rw [← IsScalarTower.algebraMap_smul A b,f.pull_smul,complex_scalar f,IsScalarTower.algebraMap_smul] }
  chain x := funext fun n => by
    cases n with
    | zero => exact (map_zero (f.pull 0)).symm
    | succ n => exact (f.pull_d n (x n)).symm
theorem linear : (complex K I).Linear (complex L J) p (arrow f h) := by
  intro b x;funext n
  exact (f.scale h (x n) _).trans (congrArg (· • _) (f.base b))
theorem scales : (plain K A).Linear (plain L B) p (ordinary f) := by
  intro b x;funext n
  exact (f.pull_smul n _ (x n)).trans (congrArg (· • _) (f.base b))

end SharpPeriods.AlgebraicBundleAdic


end

/-! ## Naturality in the presentations and their supports -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAdic
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleSaturated AlgebraicBundleUnion DeRham
open AlgebraicBundleCut (Action Semi)
variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    {A B : Type} [CommRing A] [Algebra ℂ A] [Algebra K A] [IsScalarTower ℂ K A]
    [CommRing B] [Algebra ℂ B] [Algebra L B] [IsScalarTower ℂ L B]
    {p : K →ₐ[ℂ] L} (f : RelativeBase.Lift p.toRingHom A B) {I : Ideal A} {J : Ideal B}

variable {C D : Type} [CommRing C] [Algebra ℂ C] [Algebra K C] [IsScalarTower ℂ K C]
    [CommRing D] [Algebra ℂ D] [Algebra L D] [IsScalarTower ℂ L D]
    (u : A →ₐ[K] C) (v : B →ₐ[L] D) (g : RelativeBase.Lift p.toRingHom C D)
theorem reads (h : I ≤ Formal.killed u) :
    (complex K I).Linear (plain K C) (AlgHom.id ℂ K) (Formal.read u h) := by
  intro a x
  funext n
  have t : Adic.Lifts I 1 ((complex K I).act a x n) (algebraMap K A a • Adic.approx I 1 (x n)) :=
    (Adic.lifts I 1 (x n)).smul _
  rw [Formal.read_lift u h _ t,plain_eq,Formal.read_eq,pull_smul,u.commutes];rfl
theorem along {I' : Ideal A} (h : I≤I') :
    (complex K I).Linear (complex K I') (AlgHom.id ℂ K) (Formal.along K h) :=
  fun a x => funext fun n => transfer_scale (AlgHom.id K A) h (x n) (algebraMap K A a)
variable (he : v.toRingHom.comp f.map = g.map.comp u.toRingHom)
include he in
theorem square (h : I ≤ J.comap f.map) (hu : I≤Formal.killed u) (hv : J≤Formal.killed v) :
    (Formal.read u hu).Commutes (Formal.read v hv) (arrow f h) (ordinary g) := by
  intro x
  funext n
  let y := Adic.approx I 1 (x n)
  have e : g.pull n (DeRham.pull u n y)=DeRham.pull v n (f.pull n y) := by
    rw [← RelativeBase.Lift.fixed_pull,← RelativeBase.Lift.fixed_pull,← RelativeBase.Lift.pull_comp,
      ← RelativeBase.Lift.pull_comp]
    exact RelativeBase.Lift.pull_congr _ _ he.symm _
  exact (congrArg (g.pull n) (Formal.read_eq u hu x n)).trans (e.trans
    (Formal.read_lift v hv ((arrow f h).f x) (f.lifts h (Adic.lifts I 1 (x n)))).symm)

theorem nested {I' : Ideal A} {J' : Ideal B} (h : I≤I') (k : J≤J')
    (a : I ≤ J.comap f.map) (b : I' ≤ J'.comap f.map) :
    (Formal.along K h).Commutes (Formal.along L k) (arrow f a) (arrow f b) := by
  intro x
  funext n
  refine Adic.ext fun r => ?_
  let t := Adic.lifts I r (x n)
  exact ⟨_,f.lifts b (Thickening.forward h n t),Thickening.forward k n (f.lifts a t)⟩
variable (K)
omit [Algebra ℂ K] [Algebra ℂ A] [IsScalarTower ℂ K A] in
theorem killed (I : Ideal A) : I=Formal.killed (Ideal.Quotient.mkₐ K I) := Ideal.mk_ker.symm
abbrev quotient (I : Ideal A) := Formal.read (Ideal.Quotient.mkₐ K I) (killed K I).le
theorem smooth {ι : Type} (H : Ideal (MvPolynomial ι K)) [Algebra.Smooth K (MvPolynomial ι K ⧸ H)] :
    Bijective (quotient K H).h := by
  let v := Ideal.Quotient.mkₐ K H
  have : Algebra.FormallySmooth K (MvPolynomial ι K ⧸ H) := (show Algebra.Smooth K _ from inferInstance).1
  have e (I : Ideal (MvPolynomial ι K)) (hi : I=Formal.killed v) : Bijective (Formal.read v hi.le).h := by
    subst I
    exact Formal.smooth v Ideal.Quotient.mk_surjective
  exact e H (killed K H)

end SharpPeriods.AlgebraicBundleAdic


end

/-! ## Generic finiteness for a singular union over a smooth base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAdic
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleSaturated AlgebraicBundleUnion DeRham
open AlgebraicBundleCut (Action Semi)
variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    {A B : Type} [CommRing A] [Algebra ℂ A] [Algebra K A] [IsScalarTower ℂ K A]
    [CommRing B] [Algebra ℂ B] [Algebra L B] [IsScalarTower ℂ L B]
    {p : K →ₐ[ℂ] L} (f : RelativeBase.Lift p.toRingHom A B) {I : Ideal A} {J : Ideal B}

variable [IsDomain K] [Algebra.Smooth ℂ K] {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
include D in
theorem regular [Algebra.Smooth K A] : (plain K A).FiniteAt := by
  let h := AlgebraicBundleRelative.smooth_submersive K A D
  let F := AlgebraicBundleRelative.family A D h
  obtain ⟨t⟩ := F.framed (AlgebraicBundleDescent.regular D h)
  apply Data.supported _ (v:=t.v) t.nz
  refine ⟨?_,t.support⟩
  apply LinearMap.ker_eq_bot.mp
  exact LinearMap.ker_eq_bot'.mpr fun x hx => funext (t.independent x hx)

omit [IsDomain K] [Algebra.Smooth ℂ K] in
theorem rise [IsNoetherianRing A] :
    (complex K I).FiniteAt ↔ (complex K I.radical).FiniteAt :=
  let h := along (K:=K) (I:=I) Ideal.le_radical
  let e := Formal.thick K (I:=I) Ideal.le_radical le_rfl
  ⟨Data.finite_forward h e, Data.finite_iso h e⟩

include D in
theorem finite {ι : Type} [Finite ι] (J : Ideal (MvPolynomial ι K)) (h : Pieces K J) :
    (complex K J).FiniteAt := by
  have : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing ℂ K
  induction h with
  | @leaf J h =>
    have := h
    exact Data.finite_iso (A:=complex K J) (B:=plain K _) (reads _ _) (smooth K J) (regular D)
  | same h _ ih => exact rise.mpr (h.symm ▸ rise.mp ih)
  | @union J H _ _ _ a b c =>
    exact Data.finite_mayer (along (K:=K) inf_le_left) (along le_sup_right) (along inf_le_right)
      (along le_sup_left) (Formal.square K (I:=J) (I':=H) _ _ _ _) (Formal.mayer K _ _ _ _ rfl rfl) a b c

end SharpPeriods.AlgebraicBundleAdic


end

/-! ## Tensor models for change of base on polynomial presentations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAdic
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleSaturated AlgebraicBundleUnion DeRham
open AlgebraicBundleCut.Open (base)
open scoped TensorProduct
variable (K L : Type) [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] (ι : Type)

abbrev Poly := MvPolynomial ι K
abbrev lift : RelativeBase.Lift (base (K:=K) L).toRingHom (Poly K ι) (Poly L ι) where
  map := MvPolynomial.map (algebraMap K L)
  base x := MvPolynomial.map_C _ x
variable {K ι} (I : Ideal (Poly K ι))
abbrev ext := I.map (lift K L ι).map
theorem extends_ : I≤(ext L I).comap (lift K L ι).map := Ideal.le_comap_map
abbrev inc := Algebra.TensorProduct.includeRight (A:=L) (R:=K) (B:=Poly K ι)
abbrev iso := MvPolynomial.algebraTensorAlgEquiv K (σ:=ι) L
theorem eqn : (iso (K:=K) (ι:=ι) L).toRingEquiv.toRingHom.comp (inc L).toRingHom=(lift K L ι).map := by
  apply RingHom.ext;intro x
  change MvPolynomial.algebraTensorAlgEquiv K L (1 ⊗ₜ[K] x)=MvPolynomial.map (algebraMap K L) x
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul,one_smul]
theorem image : ext L I = (I.map (inc L)).map (iso (K:=K) (ι:=ι) L).toRingEquiv := by
  change _ = (I.map (inc L).toRingHom).map (iso (K:=K) (ι:=ι) L).toRingEquiv.toRingHom
  rw [Ideal.map_map,eqn]
def identify : L ⊗[K] (Poly K ι ⧸ I) ≃ₐ[L] Poly L ι ⧸ ext L I :=
  (Algebra.TensorProduct.tensorQuotientEquiv L _ L I).trans
    (Ideal.quotientEquivAlg _ _ (iso (K:=K) (ι:=ι) L) (image L I))
theorem eval (x : Poly K ι) :
    identify L I (1 ⊗ₜ[K] Ideal.Quotient.mk I x)=Ideal.Quotient.mk (ext L I) ((lift K L ι).map x) := by
  unfold identify
  rw [AlgEquiv.trans_apply,Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul]
  exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun (eqn L) x)
theorem smooth_ext [Algebra.Smooth K (Poly K ι ⧸ I)] : Algebra.Smooth L (Poly L ι ⧸ ext L I) :=
  Algebra.Smooth.of_equiv (A:=L ⊗[K] (Poly K ι ⧸ I)) (identify L I)
variable (J : Ideal (Poly K ι))
theorem rad : (ext L I.radical).radical=(ext L I).radical :=
  le_antisymm (Ideal.radical_le_radical_iff.mpr (Ideal.map_radical_le _))
    (Ideal.radical_mono (Ideal.map_mono Ideal.le_radical))
theorem inter : (ext L (I⊓J)).radical=(ext L I ⊓ ext L J).radical := by
  refine le_antisymm (Ideal.radical_mono (Ideal.map_inf_le _)) ?_
  rw [Ideal.radical_inf,← Ideal.radical_mul]
  apply Ideal.radical_mono
  change I.map _ * J.map _ ≤ _
  rw [← Ideal.map_mul]
  exact Ideal.map_mono Ideal.mul_le_inf
theorem pieces (h : Pieces K I) : Pieces L (ext L I) := by
  induction h with
  | leaf h => have := h;exact .leaf (smooth_ext _ _)
  | same h _ ih => exact .same (by rw [← rad L _,h,rad]) ih
  | @union U V _ _ _ a b c =>
    have e : ext L (U⊔V)=ext L U⊔ext L V := Ideal.map_sup _ _ _
    exact .same (inter L _ _) (.union a b (e ▸ c))

end SharpPeriods.AlgebraicBundleAdic


end

/-! ## Clearing denominators on one smooth affine term -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAdic
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleSaturated AlgebraicBundleUnion DeRham
open AlgebraicBundleCut (Action Semi)
variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    {A B : Type} [CommRing A] [Algebra ℂ A] [Algebra K A] [IsScalarTower ℂ K A]
    [CommRing B] [Algebra ℂ B] [Algebra L B] [IsScalarTower ℂ L B]
    {p : K →ₐ[ℂ] L} (f : RelativeBase.Lift p.toRingHom A B) {I : Ideal A} {J : Ideal B}

open AlgebraicBundleBase AlgebraicBundleDiagram
open scoped TensorProduct
namespace Single
abbrev shape : Diagram.Shape where
  count := 1
  level _ := 0
  edges _ _ := 0
  weight _ _ e := Fin.elim0 e
  order _ _ e := Fin.elim0 e
variable (K A)
abbrev rings : Rings K shape where
  R _ := A
  map _ _ e := Fin.elim0 e
  cancel _ _ := by simp [shape]
variable {K A} (S : Rings K shape)
abbrev data : Data K where
  C := S.rel
  act := AlgebraicBundleBase.act S
  diff b x := (times S b).chain x
attribute [local instance] AlgebraicBundleCut.terms AlgebraicBundleRelative.scalar
def head : Map (data S).C (plain K (S.R 0)).C where
  f := S.block.layers.at' 0
  chain x := by
    change (S.block.X 0).d (x 0) = S.block.d x 0 + S.block.h x 0
    rw [Block.vert,Block.horiz];simp [Diagram.Shape.sign,shape]
theorem strong : Bijective (head S).h := by
  apply Map.bijective
  constructor
  · intro x y e
    funext i
    have hi : i=0 := Fin.eq_zero i
    subst i;exact e
  exact fun x => ⟨S.block.layers.lift 0 x,S.block.layers.lift_eq 0 x⟩
theorem lin : (data S).Linear (plain K (S.R 0)) (AlgHom.id ℂ K) (head S) := fun _ _ => rfl
variable (L) [Algebra K L] [IsScalarTower ℂ K L] (a : K) [IsLocalization.Away a L]
include a in
theorem one [∀i,Algebra.Smooth K (S.R i)] :
    (plain K (S.R 0)).Test (plain L ((tensor L S).R 0)) (ordinary ((incl L S).lift 0)) L := by
  let f := incl L S
  have h : (data S).Test (data (tensor L S)) f.rel L :=
    (Data.away (data S) (data (tensor L S)) f.rel a f.scale).mpr (AlgebraicBundleCut.Open.extend L S a)
  exact Data.forward (A:=data S) (A':=data (tensor L S)) (f:=head S) (f':=head (tensor L S)) (a:=f.rel) (fun _ => rfl)
    (lin S) (lin _) (strong S) (strong _) h
end Single

theorem pull_bijective {C : Type} [CommRing C] [Algebra ℂ C] [Algebra K C] [IsScalarTower ℂ K C]
    (f : A ≃ₐ[K] C) : Bijective (AlgebraicBundleRelative.morph f.toAlgHom).h := by
  let p := AlgebraicBundleRelative.morph f.toAlgHom
  let q := AlgebraicBundleRelative.morph f.symm.toAlgHom
  apply p.bijective
  have l (x) : q.f (p.f x)=x := by
    funext n
    change pull f.symm.toAlgHom n (pull f.toAlgHom n _)=_
    rw [← pull_comp,show f.symm.toAlgHom.comp f.toAlgHom=AlgHom.id _ _ from AlgHom.ext f.symm_apply_apply,pull_id]
  have r (x) : p.f (q.f x)=x := by
    funext n
    change pull f.toAlgHom n (pull f.symm.toAlgHom n _)=_
    rw [← pull_comp,show f.toAlgHom.comp f.symm.toAlgHom=AlgHom.id _ _ from AlgHom.ext f.apply_symm_apply,pull_id]
  exact ⟨LeftInverse.injective l,RightInverse.surjective r⟩

end SharpPeriods.AlgebraicBundleAdic


end

/-! ## Transport along an isomorphism of the new coefficient algebra -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAdic
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleSaturated AlgebraicBundleUnion DeRham
open AlgebraicBundleCut (Action Semi)
variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    {A B : Type} [CommRing A] [Algebra ℂ A] [Algebra K A] [IsScalarTower ℂ K A]
    [CommRing B] [Algebra ℂ B] [Algebra L B] [IsScalarTower ℂ L B]
    {p : K →ₐ[ℂ] L} (f : RelativeBase.Lift p.toRingHom A B) {I : Ideal A} {J : Ideal B}

attribute [local instance] AlgebraicBundleRelative.scalar
variable {D : Type} [CommRing D] [Algebra ℂ D] [Algebra L D] [IsScalarTower ℂ L D]
    (e : B ≃ₐ[L] D) (g : RelativeBase.Lift p.toRingHom A D)
theorem post [Algebra K L] (hi : e.toRingEquiv.toRingHom.comp f.map=g.map)
    (h : (plain K A).Test (plain L B) (ordinary f) L) : (plain K A).Test (plain L D) (ordinary g) L := by
  let q := AlgebraicBundleRelative.morph e.toAlgHom
  let X := plain K A
  let Y := plain L B
  let Z := plain L D
  have eq : (q.comp (ordinary f)).f=(ordinary g).f := by
    apply LinearMap.ext
    intro x;funext n
    change DeRham.pull e.toAlgHom n (f.pull n (x n)) = g.pull n (x n)
    rw [← RelativeBase.Lift.fixed_pull,← RelativeBase.Lift.pull_comp]
    exact RelativeBase.Lift.pull_congr _ _ hi _
  have he : q.comp (ordinary f)=ordinary g := by
    have aux {T U : System} (m n : Map T U) (hx : m.f=n.f) : m=n := by cases m;cases n;cases hx;rfl
    exact aux _ _ eq
  have hq : Y.Linear Z (AlgHom.id ℂ L) q := by
    intro b x;funext n
    change DeRham.pull e.toAlgHom n (algebraMap L B b • x n)=algebraMap L D b • DeRham.pull e.toAlgHom n (x n)
    rw [pull_smul,AlgHom.commutes]
  rw [← he]
  exact X.composition Y _ Z q h (Y.strong Z q hq (pull_bijective e))

end SharpPeriods.AlgebraicBundleAdic


end

/-! ## Localization of cohomology on smooth supports -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAdic
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleSaturated AlgebraicBundleUnion DeRham
open AlgebraicBundleCut.Open (base)
open scoped TensorProduct
variable (K L : Type) [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] (ι : Type)

open AlgebraicBundleBase (incl)
variable {K ι} (I : Ideal (Poly K ι))
abbrev src := Single.rings K (Poly K ι ⧸ I)
abbrev first := (incl L (src I)).lift 0
def change : RelativeBase.Lift (base (K:=K) L).toRingHom (Poly K ι ⧸ I) (Poly L ι ⧸ ext L I) where
  map := (identify L I).toRingEquiv.toRingHom.comp (first L I).map
  base x := (congrArg (identify L I) ((first L I).base x)).trans ((identify L I).commutes _)
theorem change_eq (x : Poly K ι) :
    (change L I).map (Ideal.Quotient.mk I x)=Ideal.Quotient.mk (ext L I) ((lift K L ι).map x) :=
  eval L I x
theorem change_square : (quotient K I).Commutes (quotient L (ext L I))
    (arrow (lift K L ι) (extends_ L I)) (ordinary (change L I)) :=
  square _ _ _ _ (RingHom.ext fun x => (change_eq L I x).symm) _ _ _
variable (a : K) [IsLocalization.Away a L]
include a in
theorem loc_leaf [Algebra.Smooth K (Poly K ι ⧸ I)] :
    (complex K I).Test (complex L (ext L I)) (arrow (lift K L ι) (extends_ L I)) L := by
  have := smooth_ext L I
  let X := plain K (Poly K ι ⧸ I)
  let Z := plain L (Poly L ι ⧸ ext L I)
  have : ∀i,Algebra.Smooth K ((src I).R i) := fun _ => inferInstanceAs (Algebra.Smooth K (Poly K ι ⧸ I))
  have hv : X.Test Z (ordinary (change L I)) L :=
    post (first L I) (D:=Poly L ι ⧸ ext L I) (identify L I) (change L I) rfl (Single.one L (src I) a)
  exact Data.change (A:=complex K I) (B:=X) (A':=complex L (ext L I)) (B':=Z)
    (change_square L I) (reads _ _) (reads _ _) (smooth K I) (smooth L _) hv
end SharpPeriods.AlgebraicBundleAdic
