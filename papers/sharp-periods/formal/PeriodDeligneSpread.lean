module

public import PeriodDeligneCoherence
public import PeriodDeligneSiteChange
public import PeriodAlgebraicBundleRealization.Dense

@[expose] public section

/-! # Integration of sections after shrinking the base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSpread
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneRelative DeligneGeneric DeligneCoherence
open DeligneAdapted (Point)
open scoped AffineRings
variable {K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
   [Algebra K L] [IsScalarTower ℂ K L] {G:Diagram.Shape}
   {S:Rings K G} {B:Levels G} {k:ℕ} (J:∀x,Input S B k x)
abbrev up (L:Type) [CommRing L] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L] (x:Point L) :=
  DeligneSiteChange.input x (J (DeligneSiteChange.pre x))
theorem reads [Algebra.Smooth ℂ K] [Algebra.Smooth ℂ L] [IsDomain K] [IsDomain L] (E:S.Presentation)
    (U:(tensor L S).Presentation) (x:Point L) (v:S.H k) :
    period (up J L) U x ((incl L S).coho k v)=period J E (DeligneSiteChange.pre x) v := by
  let D := J (DeligneSiteChange.pre x)
  change D.cmp ((DeligneSiteChange.transform x D.site k).symm
    (AlgebraicBundlePeriod.period _ U x k ((incl L S).coho k v)))=_
  rw [←DeligneSiteChange.reads x D.site k E,LinearEquiv.symm_apply_apply]
  rfl

variable (A:Ready S k) (a:K) [IsLocalization.Away a L] {n:ℕ} (D:Coframe.Coordinates ℂ L (Fin n))
abbrev change (P:Matrix (Fin A.r) (Fin A.r) K) :=
  (algebraMap K L).mapMatrix P

variable [∀i,Algebra.Smooth K (S.R i)]
theorem passes (t:DeligneSpecialize.Mask G) {v} (h:v∈moduleOf A t) :
    Open.base L ∘ v ∈ moduleOf (Shift L A a D) t := by
  change AlgebraicBundleRealization.basis (Shift L A a D) _ ∈ DeligneSpecialize.classes (tensor L S) t k
  rw [←basis_change L A a D]
  exact DeligneSpecialize.forward t (incl L S) k ⟨_,h,rfl⟩

variable [∀i,Algebra.Smooth L ((tensor L S).R i)] [Algebra.Smooth ℂ K] [Algebra.Smooth ℂ L] [IsDomain K] [IsDomain L]
   (E:S.Presentation) (U:(tensor L S).Presentation) (C:(family A J E).Frame)
theorem columns (x:Point L) :
    (family (Shift L A a D) (up J L) U).list x (change A C.P)=
    (family A J E).list (DeligneSiteChange.pre x) C.P := by
  funext i
  change ((up J L x).fiber (Shift L A a D)).eval x (Open.base L ∘ C.P.col i)=
    ((J (DeligneSiteChange.pre x)).fiber A).eval (DeligneSiteChange.pre x) (C.P.col i)
  rw [Input.periods _ _ U,Input.periods _ _ E,←basis_change L A a D]
  exact reads J E U x _

end SharpPeriods.DeligneSpread


end

/-! ## A bifiltration split by one algebraic frame after localization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSpread
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneRelative DeligneGeneric DeligneCoherence
open DeligneAdapted (Point)
open scoped AffineRings
variable {K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
   [Algebra K L] [IsScalarTower ℂ K L] {G:Diagram.Shape}
   {S:Rings K G} {B:Levels G} {k:ℕ} (J:∀x,Input S B k x)
variable (A:Ready S k) (a:K) [IsLocalization.Away a L] {n:ℕ} (D:Coframe.Coordinates ℂ L (Fin n))
   [Algebra.Smooth ℂ K] [Algebra.Smooth ℂ L] [IsDomain K] [IsDomain L]
   [∀i,Algebra.Smooth K (S.R i)] [∀i,Algebra.Smooth L ((tensor L S).R i)]
   (E:S.Presentation) (U:(tensor L S).Presentation) (C:(family A J E).Frame)
theorem split (h:C.P.det ∣ a) : Nonempty (Split (family (Shift L A a D) (up J L) U)) := by
  let Q := change (L:=L) A C.P
  have e : (algebraMap K L) C.P.det=Q.det := RingHom.map_det _ _
  have g : IsUnit Q.det := e ▸ IsLocalization.Away.isUnit_of_dvd a h
  let P : (family (Shift L A a D) (up J L) U).Frame :=
    { P := Q, w := C.w, f := C.f, nonzero := g.ne_zero
      column := fun j => ⟨passes A a D _ (C.column j).1,passes A a D _ (C.column j).2⟩
      spans := by
        intro x hx
        have u : (DeligneSiteChange.pre x) C.P.det≠0 := by
          change x ((algebraMap K L) C.P.det)≠0
          rw [e];exact hx
        obtain ⟨T,t,k₁⟩ := C.spans _ u
        exact ⟨T,t.trans (columns J A a D E U C x).symm,k₁⟩ }
  obtain ⟨T,_⟩ := DeligneCoherence.unit _ P g
  exact ⟨T⟩

end SharpPeriods.DeligneSpread


end

/-! ## Comparing the integral lattice and both filtrations on ordinary Betti cohomology -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSpread
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneRelative DeligneGeneric DeligneCoherence
open DeligneAdapted (Point)
open scoped AffineRings
variable {K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
   [Algebra K L] [IsScalarTower ℂ K L] {G:Diagram.Shape}
   {S:Rings K G} {B:Levels G} {k:ℕ} (J:∀x,Input S B k x)
variable {M:Type} [CommRing M] [Algebra ℂ M] {p:K→ₐ[ℂ]L} {q:L→ₐ[ℂ]M}
    {T:Rings L G} {U:Rings M G} (v:Morphism p S T) (z:Morphism q T U)
    (I:∀x,Input T B k x) (H:∀x,Input U B k x)
abbrev pull (x:Point L) (j:ℕ) := ((v.fiber x).betti j).dualMap

def respects : Prop := ∀(x:Point L) (u:dual S (x.comp p) k),
  let a := (J (x.comp p)).cmp u
  let b := (I x).cmp (pull v x k u)
  (a∈(J (x.comp p)).L ↔ b∈(I x).L) ∧
  (∀j,a∈(J (x.comp p)).M.W j ↔ b∈(I x).M.W j) ∧ (∀j,a∈(J (x.comp p)).M.F j ↔ b∈(I x).M.F j)

theorem initial : respects J (incl L S) (up J L) := by
  intro x u
  have h : (up J L x).cmp (pull (incl L S) x k u)=(J (DeligneSiteChange.pre x)).cmp u := by
    unfold pull;rw [←DeligneSiteChange.betti x (J _).site k]
    exact congrArg (J (DeligneSiteChange.pre x)).cmp
      ((DeligneSiteChange.transform x (J (DeligneSiteChange.pre x)).site k).symm_apply_apply u)
  rw [h];exact ⟨Iff.rfl,fun _ => Iff.rfl,fun _ => Iff.rfl⟩

omit [Algebra K L] [IsScalarTower ℂ K L] in
theorem composite (a:respects J v I) (b:respects I z H) : respects J (v.comp z) H := by
  intro x u
  have e : pull (v.comp z) x k u=pull z x k (pull v (x.comp q) k u) := by
    apply LinearMap.ext
    intro w
    change u (((v.comp z).fiber x).betti k w)=u ((v.fiber (AlgebraicBundleSheet.pre q x)).betti k ((z.fiber x).betti k w))
    apply congrArg u
    obtain ⟨y,rfl⟩ := ((U.bundle.fiber x).identify k).surjective w
    rw [Diagram.System.Morphism.betti_apply,Diagram.System.Morphism.betti_apply,Diagram.System.Morphism.betti_apply,
      ←Diagram.System.Morphism.classes_comp]
    rfl
  rw [e]
  obtain ⟨r,s,t⟩ := a (x.comp q) u
  obtain ⟨c,d,f⟩ := b x (pull v (x.comp q) k u)
  exact ⟨r.trans c,fun j => (s j).trans (d j),fun j => (t j).trans (f j)⟩

end SharpPeriods.DeligneSpread


end

/-! ## Clearing denominators on a composite of principal opens -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSpread
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneRelative DeligneGeneric DeligneCoherence
open DeligneAdapted (Point)
open scoped AffineRings
variable {K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
   [Algebra K L] [IsScalarTower ℂ K L] {G:Diagram.Shape}
   {S:Rings K G} {B:Levels G} {k:ℕ} (J:∀x,Input S B k x)
open Subcover
def Model (p:K→ₐ[ℂ]L) : Prop := ∃(T:Rings L G) (v:Morphism p S T)
  (_:IsDomain L) (_:Algebra.Smooth ℂ L) (_:∀i,Algebra.Smooth L (T.R i))
  (I:∀x,Input T B k x) (A:Ready T k) (E:T.Presentation),
  v.Cartesian ∧ respects J v I ∧ Nonempty (Split (family A I E))

variable {M:Type} [CommRing M] [Algebra ℂ M] {p:K→ₐ[ℂ]L} {q:L→ₐ[ℂ]M}
    {T:Rings L G} (v:Morphism p S T) (I:∀x,Input T B k x)

omit [Algebra K L] [IsScalarTower ℂ K L] in
theorem down (c:v.Cartesian) (d:respects J v I) (e:Model I q) : Model J (q.comp p) := by
  obtain ⟨U,z,h,g,t,H,A,E,b,r,s⟩ := e
  exact ⟨U,v.comp z,h,g,t,H,A,E,c.comp b,composite J v z I H d r,s⟩

def On (t:K) : Prop := ∀ (L:Type) [CommRing L] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
  (a:K) [IsLocalization.Away a L] [Algebra.IsStandardSmooth ℂ L] [IsDomain L],
  t∣a → Model J (IsScalarTower.toAlgHom ℂ K L)

theorem after (a:K) (_ha:a≠0) (g:∃t:Loc a,t≠0 ∧ On (up J (Loc a)) t) :
    ∃z:K,z≠0 ∧ On J (a*z) := by
  let R := Loc a
  obtain ⟨t,ht,h⟩ := g
  obtain ⟨⟨z,d⟩,hd⟩ := IsLocalization.surj (Submonoid.powers a) t
  have hz : z ≠ 0 := by
    intro e
    apply ht
    apply (IsLocalization.map_units R d).mul_left_eq_zero.mp
    exact hd.trans ((congrArg (algebraMap K R) e).trans (map_zero _))
  refine ⟨z,hz,?_⟩
  rintro U _ _ _ _ b _ _ _ ⟨y,hy⟩
  let r := z*y
  have hr : b = a*r := hy.trans (mul_assoc _ _ _)
  have hab : a ∣ b := ⟨r,hr⟩
  let f := (IsLocalization.algEquiv (Submonoid.powers b) (Loc b) U).restrictScalars ℂ
  let q := f.toAlgHom.comp (enlarge ℂ hab)
  let _ := Localization.action q
  have := Localization.tower q
  have e : t ∣ put ℂ a r := by
    rw [show r=z*y from rfl,map_mul]
    exact (show t ∣ put ℂ a z from ⟨_,hd.symm⟩).mul_right _
  have : IsLocalization.Away (put ℂ a r) U := by
    let _ := Localization.action (enlarge ℂ hab)
    have : IsLocalization.Away (put ℂ a r) (Loc b) := AlgebraicBundleDescent.away ℂ hab hr
    let v : Loc b≃ₐ[R]U := {f.toRingEquiv with commutes' := fun _ => rfl}
    exact IsLocalization.isLocalization_of_algEquiv _ v
  have c : q.comp (put ℂ a)=IsScalarTower.toAlgHom ℂ K U := by
    rw [show q.comp _=f.toAlgHom.comp ((enlarge ℂ hab).comp (put ℂ a)) from rfl,enlarge_comp]
    exact AlgHom.ext (fun w => (IsLocalization.algEquiv (Submonoid.powers b) (Loc b) U).commutes w)
  rw [←c]
  exact down J (incl R S) (up J R) (cartesian R S) (initial J) (h U _ e)

end SharpPeriods.DeligneSpread


end

/-! ## Generic freeness of the geometric mixed filtration -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSpread
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneRelative DeligneGeneric DeligneCoherence
open DeligneAdapted (Point)
open scoped AffineRings
variable {K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
   [Algebra K L] [IsScalarTower ℂ K L] {G:Diagram.Shape}
   {S:Rings K G} {B:Levels G} {k:ℕ} (J:∀x,Input S B k x)
open Subcover
variable [IsDomain K]
theorem aligned [Algebra.Smooth ℂ K] [∀i,Algebra.Smooth K (S.R i)] (A:Ready S k) :
    ∃t:K,t≠0 ∧ On J t := by
  have : ∀i,Algebra.FiniteType ℂ (S.R i) := fun i => Algebra.FiniteType.trans (S:=K) inferInstance inferInstance
  let E : S.Presentation := fun i => AffineRings.affine _
  obtain ⟨C⟩ := frame A J E
  refine ⟨C.P.det,C.nonzero,?_⟩
  intro U _ _ _ _ a _ _ _ h
  let T := tensor U S
  have : ∀i,Algebra.Smooth U (T.R i) := smooth U S
  have : ∀i,Algebra.FiniteType ℂ (T.R i) := fun i => Algebra.FiniteType.trans (S:=U) inferInstance inferInstance
  let W : T.Presentation := fun i => AffineRings.affine _
  obtain ⟨I,_,⟨Y⟩⟩ := SmoothDescent.standard ℂ U
  let D := (Y.relabel (Fintype.equivFin I).symm).frame
  exact ⟨T,incl U S,inferInstance,inferInstance,smooth U S,up J U,Shift U A a D,W,cartesian U S,initial J,split J A a D E W C h⟩

theorem framed [Algebra.IsStandardSmooth ℂ K] [∀i,Algebra.Smooth K (S.R i)] : ∃t:K,t≠0 ∧ On J t := by
  obtain ⟨I,_,⟨Y⟩⟩ := SmoothDescent.standard ℂ K
  let D := (Y.relabel (Fintype.equivFin I).symm).frame
  obtain ⟨a,ha,p⟩ := ready (S:=S) D k
  let R := Loc a
  have : IsDomain R := IsLocalization.Away.isDomain R ha
  have : Algebra.IsStandardSmooth K R := Algebra.IsStandardSmooth.localization_away a
  have : Algebra.IsStandardSmooth ℂ R := Algebra.IsStandardSmooth.trans ℂ K R
  have : ∀i,Algebra.Smooth R ((tensor R S).R i) := smooth R S
  obtain ⟨z,hz,g⟩ := after J a ha (aligned (up J R) (p R a dvd_rfl).some)
  exact ⟨a*z,mul_ne_zero ha hz,g⟩

variable [Algebra.FiniteType ℂ K] [∀i,Algebra.Smooth ℂ (S.R i)]
theorem dense : ∃a:K,a≠0 ∧ ∀b:K,b≠0 → a∣b → Algebra.IsStandardSmooth ℂ (Loc b) ∧ Model J (put ℂ b) := by
  obtain ⟨a,ha,g⟩ := AlgebraicBundleRealization.restrict S
  let R := Loc a
  have : IsDomain R := IsLocalization.Away.isDomain R ha
  have : Algebra.IsStandardSmooth ℂ R := (g a dvd_rfl).1
  have : ∀i,Algebra.Smooth R ((tensor R S).R i) := (g a dvd_rfl).2
  obtain ⟨z,hz,v⟩ := after J a ha (framed (up J R))
  refine ⟨a*z,mul_ne_zero ha hz,fun b h t => ?_⟩
  have : IsDomain (Loc b) := IsLocalization.Away.isDomain _ h
  have : Algebra.IsStandardSmooth ℂ (Loc b) := (g b ((dvd_mul_right a z).trans t)).1
  exact ⟨this,v (Loc b) b t⟩

structure Claims : Prop where
  dense : ∀{K:Type} [CommRing K] [Algebra ℂ K] {G:Diagram.Shape}
    {S:Rings K G} {B:Levels G} {k:ℕ} (J:∀x,Input S B k x) [IsDomain K]
    [Algebra.FiniteType ℂ K] [∀i,Algebra.Smooth ℂ (S.R i)],
    ∃a:K,a≠0 ∧ ∀b:K,b≠0 → a∣b → Algebra.IsStandardSmooth ℂ (Loc b) ∧ Model J (put ℂ b)
theorem verified : Claims := ⟨@dense⟩

end SharpPeriods.DeligneSpread
