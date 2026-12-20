module

public import PeriodDeligneSubquotient
public import PeriodFiniteHodge

@[expose] public section

/-! # The transverse variation in type zero -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneDegreeZero
open CategoryTheory AlgebraicGeometry Schemes GeometricPeriods
open HodgeWeights (Flag)
open DeligneStrata (Variation Structure W F)
open scoped Schemes AlgebraicGeometry
variable {S:Space} [Smooth S.hom] (P:Pair S)

abbrev flag (a:Prop) : Flag P := fun _ => if a then ⊤ else ⊥
theorem meet (a b:Prop) : flag P a⊓flag P b=flag P (a∧b) := by
  funext x;by_cases u:a <;> by_cases v:b <;> simp [flag,u,v]
theorem le {a b:Prop} (h:a→b) : flag P a≤flag P b := by
  intro x;by_cases u:a
  · simp [flag,u,h u]
  simp [flag,u]
theorem part (D:Image P) (a:Prop) : HodgeWeights.Realizes D (flag P a) (FiniteHodge.part D a) := by
  intro x
  by_cases u:a <;> simp [flag,FiniteHodge.part,u,FiniteHodge.empty_space,FiniteHodge.whole_space]
theorem step (D:Image P) (a:Prop) : HodgeFlags.Step D (flag P a) :=
  (HodgeFlags.criterion _ _).mpr ⟨_,part P D a⟩
theorem transverse (D:Image P) {a b:Prop} (q:a→b) : HodgeFlags.Transverse D (flag P a) (flag P b) :=
  HodgeFlags.transverse D _ _ _ _ (part P D a) (part P D b) (le P q) (FiniteHodge.part_lowers D q)
def zero : Structure P := fun x => DeligneCurveDegrees.trivialStructure (P.lattice.full x)
theorem weight (n:ℤ) : W (zero P) n=flag P (0≤n) := by
  funext x
  by_cases a:0≤n <;> simp [W,zero,flag,(DeligneCurveDegrees.step _ _).2,a,lt_iff_not_ge]
theorem hodge (p:ℤ) : F (zero P) p=flag P (p≤0) := by
  funext x
  by_cases a:p≤0 <;> simp [F,zero,flag,(DeligneCurveDegrees.step _ _).1,a]
theorem variation : Variation (zero P) where
  effective x := ⟨(congrFun (weight P (-1)) x).trans (ite_eq_right (by decide)),
    (congrFun (hodge P 0) x).trans (ite_eq_left le_rfl)⟩
  top x := (congrFun (weight P P.degree) x).trans (ite_eq_left (by omega))
  joint d N j t := by
    rw [weight,hodge,hodge,meet,meet]
    exact ⟨step P N.image _,transverse P _ (by omega)⟩
  accepted d N l w hw := by
    refine ⟨fun i x => (zero P x).up (hw (by change i.val ≤ i.val+1;omega)),fun i => ?_,
      fun p x => (zero P x).down (by omega),fun p => ?_,fun p => ?_⟩
    · rw [Function.comp_apply,weight]
      exact DeligneVariation.parallel _ _ (step P N.image _) (transverse P _ id)
    · rw [hodge];exact step P _ _
    rw [hodge,hodge];exact transverse P _ (by omega)

end SharpPeriods.DeligneDegreeZero


end

/-! ## Transporting the integral form of the finite system -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneDegreeZero
open CategoryTheory AlgebraicGeometry Schemes GeometricPeriods
open HodgeWeights (Flag)
open DeligneStrata (Variation Structure W F)
open scoped Schemes AlgebraicGeometry
variable {S:Space} [Smooth S.hom] (P:Pair S)

abbrev flags := DeligneSystems.flags (zero P) 0 1
theorem same (D:Image P) : MixedComparison.flags (FiniteHodge.filtration D 0)=flags P := by
  have w (x:Point S) (i:Fin 2) : (flags P).W x i=flag P (i.val≠0) x := by
    change W (zero P) (DeligneSystems.slot 0 1 i) x=_
    rw [weight]
    have : (0≤DeligneSystems.slot 0 1 i) = (i.val≠0) := propext (by
      unfold DeligneSystems.slot DeligneSystems.index;omega)
    rw [this]
  have t (X Y:MixedComparison.Flags P 1) : X.W=Y.W → X.G=Y.G → X.H=Y.H → X=Y := by
    cases X;cases Y;intro a b c;cases a;cases b;cases c;rfl
  apply t
  · funext x i
    rw [w]
    exact part P D _ x
  · funext x j
    change _=F (zero P) j x
    rw [hodge]
    exact part P D _ x
  funext x i j
  change (FiniteHodge.part D (j=0)).space D.identify x=(flags P).W x i.castSucc⊔(flags P).W x i.succ⊓F (zero P) (0+j) x
  rw [w,w,hodge,part]
  fin_cases i
  by_cases h:j=0 <;> simp [flag,h]

theorem realized (e:FiniteHodge.Form P) : DeligneSystems.Realized (zero P) 0 1 := by
  let D := (PerversePeriods.canonical P 0).image
  have q : ∃T:(flags P).Polarization (DeligneSystems.depth 0 1),RationalHodge.RationalData ⟨flags P,T⟩ := by
    rw [←same P D,show DeligneSystems.depth 0 1=FiniteHodge.depth by funext i;fin_cases i;rfl]
    exact ⟨(MixedComparison.data (FiniteHodge.graded D 0 e)).2,FiniteHodge.rational D 0 e⟩
  obtain ⟨T,r⟩ := q
  exact (DeligneIntegralSystem.criterion (variation P)).mpr (DeligneIntegralSystem.fromData (variation P) T r)

end SharpPeriods.DeligneDegreeZero


end

/-! ## Universal degree-zero admissibility on every supported stratum -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneDegreeZero
open CategoryTheory AlgebraicGeometry Schemes GeometricPeriods
open HodgeWeights (Flag)
open DeligneStrata (Variation Structure W F)
open scoped Schemes AlgebraicGeometry
variable {S:Space} [Smooth S.hom] (P:Pair S)

open DeligneSubquotient (Both)
theorem degree (h:P.degree=0) : Both (zero P) 0 1 :=
  ⟨variation P,DeligneSystems.one (realized P (RelativeBetti.Zero.form P h))⟩
theorem identifies (M:Structure P) (v:∀x,DeligneEffective.Effective (M x))
    (u:∀x,(M x).W 0=⊤) : M=zero P :=
  funext fun x => DeligneExceptional.zero_type _ (v x) (u x)
theorem arbitrary (h:P.degree=0) (M:Structure P) (v:∀x,DeligneEffective.Effective (M x))
    (u:∀x,(M x).W 0=⊤) : Both M 0 1 := by
  rw [identifies P M v u];exact degree P h
structure Claims : Prop where
  degree : ∀{S:Space} [Smooth S.hom] (P:Pair S),P.degree=0 → Both (zero P) 0 1
  arbitrary : ∀{S:Space} [Smooth S.hom] (P:Pair S),P.degree=0 → ∀M:Structure P,
    (∀x,DeligneEffective.Effective (M x)) → (∀x,(M x).W 0=⊤) → Both M 0 1
theorem verified : Claims := ⟨@degree,@arbitrary⟩
end SharpPeriods.DeligneDegreeZero
