module

public import PeriodAlgebraicBundleAdic
public import PeriodHomotopy.NaturalRate

@[expose] public section

/-! # Algebraic contraction of a closed support -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleMotion
open AlgebraicBundleUnion AlgebraicBundleAdic AlgebraicBundleLine SharpPeriods.Homotopy
open DeRham
variable {K A : Type} [CommRing K] [Algebra ℂ K] [CommRing A] [Algebra K A] [Algebra ℂ A]
    [IsScalarTower ℂ K A] {I J : Ideal A}
variable (K I J) in
/-- At time one the ambient map is the identity. At time zero it maps the larger
support into the smaller one. Throughout, it preserves both. -/
structure Contraction where
  small : I≤J
  F : Motion K A A
  first : F.Along I I
  second : F.Along J J
  identity : F.point 1=AlgHom.id K A
  zero : J≤I.comap (F.point 0)
theorem const (F : Motion K A A) (h : F.Along I J) :
    (Formal.morph (F.point 1) (h 1)).h=(Formal.morph (F.point 0) (h 0)).h := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (Formal.total K I).onto x
  rw [Map.cls,Map.cls]
  apply ((Formal.total K J).equality _ _).mpr
  refine ⟨fun n => F.complete h (n+1) (v.val (n+1)),funext fun n => ?_⟩
  have t := F.homotopy h (v.val n)
  have e : differentiate K I n (v.val n)=0 := congrFun v.prop (n+1)
  rw [e,map_zero,add_zero] at t
  cases n <;> exact t.symm

theorem identity (F : Motion K A A) (h : F.Along I I) (e : F.point 1 = AlgHom.id K A)
    (x : (Formal.total K I).H) : (Formal.morph (F.point 0) (h 0)).h x=x := by
  rw [← const F h]
  obtain ⟨v,rfl⟩ := (Formal.total K I).onto x
  rw [Map.cls]
  apply congrArg _;apply Subtype.ext;funext n
  have t (f : A→ₐ[K]A) (p : I≤I.comap f) (he : f=AlgHom.id K A) :
      transfer f p n (v.val n)=v.val n := by subst f;exact transfer_id _ _
  exact t _ (h 1) e

namespace Contraction
variable (T : Contraction K I J)
abbrev retract := Formal.morph (T.F.point 0) T.zero
abbrev into := Formal.along K T.small
theorem left : LeftInverse T.retract.h T.into.h := by
  intro x
  apply Eq.trans _ (AlgebraicBundleMotion.identity T.F T.first T.identity x)
  obtain ⟨w,rfl⟩ := (Formal.total K I).onto x
  exact congrArg _ (Subtype.ext (Formal.comp (AlgHom.id K A) T.small _ T.zero (T.first 0) w.val).symm)
theorem right : RightInverse T.retract.h T.into.h := by
  intro x
  apply Eq.trans _ (AlgebraicBundleMotion.identity T.F T.second T.identity x)
  obtain ⟨w,rfl⟩ := (Formal.total K J).onto x
  exact congrArg _ (Subtype.ext (Formal.comp (T.F.point 0) T.zero (AlgHom.id K A) T.small (T.second 0) w.val).symm)
theorem equivalence : Bijective T.into.h := ⟨T.left.injective,T.right.surjective⟩
end Contraction

end SharpPeriods.AlgebraicBundleMotion


end

/-! ## Moving coordinates and lifting a contraction through a presentation -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleMotion
open AlgebraicBundleUnion AlgebraicBundleAdic AlgebraicBundleLine SharpPeriods.Homotopy
open DeRham
variable {K A : Type} [CommRing K] [Algebra ℂ K] [CommRing A] [Algebra K A] [Algebra ℂ A]
    [IsScalarTower ℂ K A] {I J : Ideal A}
variable {ι : Type} (d : ℝ → ι → A) (h : ∀i,∃v,Curve (fun t => d t i) v)
variable (K) in
def motion : Motion K (Poly K ι) A where
  point t := MvPolynomial.aeval (d t)
  varies p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.aeval_C];exact ⟨_,Curve.const _⟩
    | add p q hp hq => simp only [map_add];exact ⟨_,hp.choose_spec.add hq.choose_spec⟩
    | mul_X p i hp =>
      simp only [map_mul,MvPolynomial.aeval_X]
      exact ⟨_,hp.choose_spec.bilinear (h i).choose_spec (LinearMap.mul ℂ A)⟩

namespace Contraction
variable (T : Contraction K I J) (f : Poly K ι →ₐ[K] A) (hf : Surjective f)
include T hf in
theorem present : Nonempty (Contraction K (I.comap f) (J.comap f)) := by
  let w := (f.restrictScalars ℂ).toLinearMap
  obtain ⟨s,hs⟩ := w.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have hr (x) : f (s x)=x := DFunLike.congr_fun hs x
  let X : ι→Poly K ι := MvPolynomial.X
  let y i := f (X i)
  let a i := X i-s (y i)
  let g t i := s (T.F.point t (y i))+a i
  have hg (i) : ∃v,Curve (fun t=>g t i) v := by
    obtain ⟨_,hu⟩ := T.F.varies (y i)
    exact ⟨_,(hu.map s).add (Curve.const (a i))⟩
  let q := motion K g hg
  have eqn (t) : f.comp (q.point t)=(T.F.point t).comp f := by
    apply MvPolynomial.algHom_ext;intro i
    change f (MvPolynomial.aeval (g t) (MvPolynomial.X i))=_
    rw [MvPolynomial.aeval_X]
    simp only [g,a,y,map_add,map_sub,hr,sub_self,add_zero];rfl
  have tr (t) (U V : Ideal A) (e : U≤V.comap (T.F.point t)) : U.comap f ≤(V.comap f).comap (q.point t) := by
    intro x hx
    change (f.comp (q.point t)) x∈V
    rw [eqn t]
    exact e hx
  refine ⟨⟨Ideal.comap_mono T.small,q,fun t => tr t I I (T.first t),fun t => tr t J J (T.second t),?_,
    tr 0 J I T.zero⟩⟩
  apply MvPolynomial.algHom_ext
  intro i
  change MvPolynomial.aeval (g 1) (MvPolynomial.X i) = X i
  rw [MvPolynomial.aeval_X]
  simp only [g,T.identity,AlgHom.id_apply,a]
  abel
end Contraction

end SharpPeriods.AlgebraicBundleMotion


end

/-! ## Transporting relative contractions after a change of base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleMotion
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleSaturated AlgebraicBundleUnion DeRham
open AlgebraicBundleCut.Open (base)
open scoped TensorProduct
variable (K L : Type) [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] (ι : Type)

open AlgebraicBundleAdic SharpPeriods.Homotopy
namespace Contraction
variable {K ι} {I J : Ideal (Poly K ι)} (T : Contraction K I J)
include T in
theorem extend : Nonempty (Contraction L (ext L I) (ext L J)) := by
  let f : Poly K ι →ₐ[ℂ] Poly L ι :=
    ⟨(lift K L ι).map,complex_scalar (lift K L ι)⟩
  let g t i := f (T.F.point t (MvPolynomial.X i))
  have hg (i) : ∃v,Curve (fun t=>g t i) v := by
    obtain ⟨_,hu⟩ := T.F.varies (MvPolynomial.X i)
    exact ⟨_,hu.map f.toLinearMap⟩
  let q := motion L g hg
  have ev (t) (i) : q.point t (MvPolynomial.X i)=g t i := MvPolynomial.aeval_X ..
  have eq (t) (x) : q.point t (f x)=f (T.F.point t x) := by
    induction x using MvPolynomial.induction_on with
    | C b =>
      change q.point t ((lift K L ι).map (algebraMap K _ b))=
        (lift K L ι).map (T.F.point t (algebraMap K _ b))
      rw [RelativeBase.Lift.base,AlgHom.commutes,AlgHom.commutes,RelativeBase.Lift.base]
    | add p v hp hv => simp only [map_add,hp,hv]
    | mul_X p i hp =>
      rw [map_mul,map_mul,map_mul,map_mul,hp,show f (MvPolynomial.X i)=_ from MvPolynomial.map_X _ i,ev]
  have tr (t) (U V : Ideal (Poly K ι)) (a : U≤V.comap (T.F.point t)) :
      ext L U ≤ (ext L V).comap (q.point t) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change q.point t (f x)∈ext L V
    rw [eq]
    exact extends_ L V (a hx)
  refine ⟨⟨Ideal.map_mono T.small,q,fun t => tr t _ _ (T.first t),fun t=>tr t _ _ (T.second t),
    ?_,tr 0 _ _ T.zero⟩⟩
  apply MvPolynomial.algHom_ext;intro i
  rw [ev]
  simp only [g,T.identity,AlgHom.id_apply]
  exact MvPolynomial.map_X _ _
end Contraction

end SharpPeriods.AlgebraicBundleMotion


end

/-! ## Ordinary homotopy of the complex supports -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleMotion

open AlgebraicBundleUnion AlgebraicBundleSheet SharpPeriods.Homotopy
open AffineRings (V)
open scoped AffineRings Topology
variable {A : Type} [CommRing A] [Algebra ℂ A] {I J : Ideal A}
theorem eval {v : ℝ → A} (h : Track v) : Continuous (fun p : ℝ × Pt A => p.2 (v p.1)) := by
  induction h with
  | term a b ha =>
    simp only [map_smul]
    exact (ha.comp continuous_fst).smul ((AffineRings.continuous_eval b).comp continuous_snd)
  | add _ _ a b => simp only [map_add];exact a.add b

namespace Contraction
variable (T : Contraction ℂ I J)
def path : C(ℝ × Pt A,Pt A) :=
  ⟨fun p => p.2.comp (T.F.point p.1),(AffineRings.continuous_iff _).mpr fun x =>
    eval (T.F.varies x).choose_spec.track⟩
def back : C(↥(V I),↥(V J)) where
  toFun x := ⟨T.path (0,x.val),fun _ ha => x.prop (T.zero ha)⟩
  continuous_toFun := (T.path.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
abbrev front := Cochains.inclusion (Absolute.sub T.small)
theorem step {H : Ideal A} (h : T.F.Along H H) (f : C(↥(V H),↥(V H)))
    (e : ∀x,(f x).val=T.path (0,x.val)) : f.Homotopic (.id _) := by
  refine ⟨{
    toFun := fun p => ⟨T.path (p.1,p.2.val),fun _ ha => p.2.prop (h _ ha)⟩
    continuous_toFun := (T.path.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun x => Subtype.ext (e x).symm
    map_one_left := fun x => Subtype.ext ?_ }⟩
  change x.val.comp (T.F.point 1)=x.val
  rw [T.identity,AlgHom.comp_id]
def equiv : ContinuousMap.HomotopyEquiv ↥(V J) ↥(V I) where
  toFun := T.front
  invFun := T.back
  left_inv := T.step T.second _ fun _ => rfl
  right_inv := T.step T.first _ fun _ => rfl
include T in
theorem compared [Algebra.FiniteType ℂ A] (E : Emb A) (h : Absolute.Compared E J) : Absolute.Compared E I := by
  apply SmoothDescent.two (Absolute.nested E T.small) T.equivalence _ h
  let a := (described E J).captures
  let b := (described E I).captures
  rw [← Cochains.induced_cut a b]
  exact Cochains.induced_bijective a b T.equiv
end Contraction

end SharpPeriods.AlgebraicBundleMotion


end

/-! ## Closed supports generated by smooth pieces, unions, and contractions -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleMotion
open AlgebraicBundleUnion AlgebraicBundleAdic AlgebraicBundleLine SharpPeriods.Homotopy
open DeRham
variable {K A : Type} [CommRing K] [Algebra ℂ K] [CommRing A] [Algebra K A] [Algebra ℂ A]
    [IsScalarTower ℂ K A] {I J : Ideal A}
variable (K) in
inductive Supported : Ideal A → Prop
  | pieces {I : Ideal A} : Pieces K I → Supported I
  | same {I J : Ideal A} : I.radical=J.radical → Supported J → Supported I
  | union {I J : Ideal A} : Supported I → Supported J → Supported (I⊔J) → Supported (I⊓J)
  | shrink {I J : Ideal A} : Contraction K I J → Supported J → Supported I

theorem present {ι : Type} (f : Poly K ι →ₐ[K] A) (hf : Surjective f) (s : Supported K I) :
    Supported K (I.comap f) := by
  induction s with
  | pieces e => exact .pieces (Pieces.pull f hf _ e)
  | same e _ ih => exact .same (by rw [← Ideal.comap_radical,← Ideal.comap_radical,e]) ih
  | union _ _ _ a b c => rw [join f hf] at c; exact .union a b c
  | shrink h _ ih => exact .shrink (h.present f hf).some ih

variable {ι : Type} (L : Type) [CommRing L] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
    (U : Ideal (Poly K ι))
theorem persists (s : Supported K U) : Supported L (ext L U) := by
  induction s with
  | pieces h => exact .pieces (pieces L _ h)
  | same h _ ih => exact .same (by rw [← rad L _,h,rad]) ih
  | @union U V _ _ _ a b c =>
    have e : ext L (U⊔V)=ext L U⊔ext L V := Ideal.map_sup _ _ _
    exact .same (inter L _ _) (.union a b (e ▸ c))
  | shrink h _ ih => exact .shrink (h.extend L).some ih

open AlgebraicBundleSaturated
variable [Finite ι] [IsNoetherianRing K]
theorem localize (a : K) [IsLocalization.Away a L] [IsNoetherianRing L]
    (s : Supported K U) : Loc L U := by
  induction s with
  | pieces h => exact loc L a _ h
  | same h _ ih => exact (radical L _).mpr (h.symm ▸ (radical L _).mp ih)
  | union _ _ _ i j k => exact combine L a _ _ i j k
  | @shrink I J F _ ih =>
    obtain ⟨H⟩ := F.extend L
    exact Data.change (nested (lift K L ι) F.small H.small (extends_ L I) (extends_ L J))
      (along F.small) (along H.small) F.equivalence H.equivalence ih

theorem finite [Algebra.Smooth ℂ K] [IsDomain K] {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
    (s : Supported K U) : (complex K U).FiniteAt := by
  induction s with
  | pieces h => exact AlgebraicBundleAdic.finite D _ h
  | same h _ ih => exact rise.mpr (h.symm ▸ rise.mp ih)
  | @union J H _ _ _ a b c =>
    exact Data.finite_mayer (along (K:=K) inf_le_left) (along le_sup_right) (along inf_le_right)
      (along le_sup_left) (Formal.square K (I:=J) (I':=H) _ _ _ _) (Formal.mayer K _ _ _ _ rfl rfl) a b c
  | shrink h _ ih => exact Data.finite_iso (along h.small) h.equivalence ih

theorem result (E : AlgebraicBundleSheet.Emb (Poly ℂ ι)) (H : Ideal (Poly ℂ ι)) (s : Supported ℂ H) :
    Absolute.Compared E H := by
  induction s with
  | pieces h => exact Absolute.result E _ h
  | same h _ ih => exact (Absolute.thick E _).mpr (h.symm ▸ (Absolute.thick E _).mp ih)
  | union _ _ _ i j k => exact Absolute.unions E _ _ i j k
  | shrink h _ ih => exact h.compared E ih

end SharpPeriods.AlgebraicBundleMotion


end

/-! ## Contraction of complex and formal neighborhoods -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleMotion
open AlgebraicBundleUnion AlgebraicBundleAdic AlgebraicBundleLine SharpPeriods.Homotopy
open DeRham
variable {K A : Type} [CommRing K] [Algebra ℂ K] [CommRing A] [Algebra K A] [Algebra ℂ A]
    [IsScalarTower ℂ K A] {I J : Ideal A}
structure Claims : Prop where
  contraction : ∀ {K A : Type} [CommRing K] [Algebra ℂ K] [CommRing A] [Algebra K A]
    [Algebra ℂ A] [IsScalarTower ℂ K A] {I J : Ideal A} (T : Contraction K I J),Bijective T.into.h
  comparison : ∀ {ι : Type} [Finite ι] (E : AlgebraicBundleSheet.Emb (Poly ℂ ι))
    (H : Ideal (Poly ℂ ι)), Supported ℂ H → Absolute.Compared E H
  change : ∀ {K L ι : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] (U : Ideal (Poly K ι)), Supported K U → Supported L (ext L U)
  localize : ∀ {K L ι : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] [Finite ι] [IsNoetherianRing K] [IsNoetherianRing L]
    (a : K) [IsLocalization.Away a L] (U : Ideal (Poly K ι)), Supported K U → Loc L U
theorem verified : Claims where
  contraction T := T.equivalence
  comparison := @result
  change I h := persists _ I h
  localize a _ I h := localize _ I a h

end SharpPeriods.AlgebraicBundleMotion
