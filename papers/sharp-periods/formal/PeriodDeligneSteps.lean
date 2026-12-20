module

public import PeriodDeligneImages
public import PeriodDeligneVariation

@[expose] public section

/-! # The two intrinsic filtrations under the geometric comparison -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSteps
open CategoryTheory AlgebraicGeometry Schemes
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneGeneric DeligneGeometry DeligneCoherence DeligneRelative DeligneBasis
open DeligneAdapted (Column)
open GeometricDiagram GeometricStrata
open scoped AffineRings Schemes
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  [IsDomain L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
  {G:Diagram.Shape} {S:Rings K G} {B:Levels G} {k:ℕ} {J:∀x,Input S B k x}
  {u:K→ₐ[ℂ]L} (P:Frame J u)
  {T X Y:Space} [LocallyOfFiniteType T.hom] [CompactSpace T.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left] {p:X⟶T} {i:Y⟶X} [IsClosedImmersion i.left]
  {f:C(DeligneAdapted.Point K,Schemes.Point T)} (Q:Link S k p i f univ)
  {g:affine L⟶T} (e:∀x:DeligneAdapted.Point L,f (x.comp u)=points g x)
  (h:RelativeBetti.Geometric.Supports p i (range g.left))
open DeligneImages
open HodgeWeights (Flag)
open AlgebraicBundle (Op)
open scoped AlgebraicGeometry
local notation "D" => DeligneImages.image P Q e h
local notation "A" => change p i k g h
local notation "E" => DeligneImages.identifies P Q e h
local notation "M" => fun x => Input.M (J (old (u:=u) x))

abbrev weight (j:ℤ) : Flag A := fun x => ((M x).W j).map (E x).toLinearMap
abbrev hodge (t:ℤ) : Flag A := fun x => ((M x).F t).map (E x).toLinearMap
abbrev joint (j t:ℤ) : Flag A := weight P Q e h j⊓hodge P Q e h t
theorem mapped (j t:ℤ) (x:Schemes.Point (affine L)) :
    joint P Q e h j t x=((M x).W j⊓(M x).F t).map (E x).toLinearMap :=
  (Submodule.map_inf _ (E x).injective).symm

theorem first (j:ℤ) {t:ℤ} (ht:t≤0) : joint P Q e h j t=weight P Q e h j := by
  funext x
  have a : (M x).F t=⊤ := (J _).effective.flag _ false ht
  rw [mapped,a,inf_top_eq]
  rfl

theorem second (t:ℤ) : joint P Q e h k t=hodge P Q e h t := by
  funext x
  have a : (M x).W k=⊤ := (J _).top
  rw [mapped,a,top_inf_eq]
  rfl

theorem rising : Monotone (weight P Q e h) :=
  fun _ _ a _ => Submodule.map_mono ((J _).M.up a)
theorem falling : Antitone (hodge P Q e h) :=
  fun _ _ a _ => Submodule.map_mono ((J _).M.down a)

variable (j t:ℤ)
abbrev labels := DeligneBiflag.pick P.split.w P.split.f j t
def index := (Fintype.equivFin ↥(labels P j t)).symm
abbrev pointIndex (a:Fin (Fintype.card ↥(labels P j t))) := (index P j t a).val
abbrev column (a:Fin (Fintype.card ↥(labels P j t))) : Column L P.A.r := P.split.B (pointIndex P j t a)
abbrev section_ (a:Fin (Fintype.card ↥(labels P j t))) : Γ((D).M,⊤) := FreeConnection.section_ (column P j t a)
theorem frame : DeligneVariation.Frame D (section_ P Q e h j t) ∧
    DeligneVariation.span D (section_ P Q e h j t)=joint P Q e h j t := by
  have b (x:Schemes.Point (affine L)) :
      LinearIndependent ℂ (DeligneVariation.values D (section_ P Q e h j t) x) ∧
      DeligneVariation.span D (section_ P Q e h j t) x=joint P Q e h j t x := by
    obtain ⟨C,hC,c⟩ := P.fiber (FreeConnection.read x)
    let a := C.map (E x)
    have v : DeligneVariation.values D (section_ P Q e h j t) x=a ∘ pointIndex P j t := by
      funext l
      exact (class_eq P Q e h x (column P j t l)).trans
        ((congrArg (E x) (hC _).symm).trans (Module.Basis.map_apply ..).symm)
    refine ⟨v.symm ▸ a.linearIndependent.comp _ (Subtype.val_injective.comp (index P j t).injective),?_⟩
    have p' : (M x).W j⊓(M x).F t=Submodule.span ℂ (C '' labels P j t) := c j t
    have q : range (pointIndex P j t)=labels P j t := by
      ext l
      exact ⟨fun ⟨b,hb⟩ => hb ▸ (index P j t b).property,
        fun hl => ⟨(index P j t).symm ⟨l,hl⟩,congrArg Subtype.val ((index P j t).apply_symm_apply _)⟩⟩
    erw [mapped,p',Submodule.map_span,←image_comp,DeligneVariation.span,v,range_comp,q,
      show (E x).toLinearMap ∘ C=a from funext fun _ => (Module.Basis.map_apply ..).symm]
    rfl
  exact ⟨fun x => (b x).1,funext fun x => (b x).2⟩

end SharpPeriods.DeligneSteps


end

/-! ## Local Griffiths transversality from Gauss–Manin differentiation -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSteps
open CategoryTheory AlgebraicGeometry Schemes
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneGeneric DeligneGeometry DeligneCoherence DeligneRelative DeligneBasis
open DeligneAdapted (Column)
open GeometricDiagram GeometricStrata
open scoped AffineRings Schemes
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  [IsDomain L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
  {G:Diagram.Shape} {S:Rings K G} {B:Levels G} {k:ℕ} {J:∀x,Input S B k x}
  {u:K→ₐ[ℂ]L} (P:Frame J u)
  {T X Y:Space} [LocallyOfFiniteType T.hom] [CompactSpace T.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left] {p:X⟶T} {i:Y⟶X} [IsClosedImmersion i.left]
  {f:C(DeligneAdapted.Point K,Schemes.Point T)} (Q:Link S k p i f univ)
  {g:affine L⟶T} (e:∀x:DeligneAdapted.Point L,f (x.comp u)=points g x)
  (h:RelativeBetti.Geometric.Supports p i (range g.left))
open DeligneImages
open HodgeWeights (Flag)
open AlgebraicBundle (Op)
open scoped AlgebraicGeometry
local notation "D" => DeligneImages.image P Q e h
local notation "A" => change p i k g h
local notation "E" => DeligneImages.identifies P Q e h
local notation "M" => fun x => Input.M (J (old (u:=u) x))

variable (j t:ℤ)
omit [Smooth (affine L).hom] in
theorem picked (a:Fin (Fintype.card ↥(labels P j t))) : column P j t a∈P.split.joint j t := by
  apply (P.membership j t _).mpr
  intro x
  obtain ⟨C,hC,w⟩ := P.fiber x
  rw [w,show P.eval x (column P j t a)=C (pointIndex P j t a) from (hC _).symm]
  exact Submodule.subset_span ⟨_,(index P j t a).property,rfl⟩

theorem joins (U:Op (affine L)) (w:Column L P.A.r) (hw:w∈P.split.joint j t) :
    FreeConnection.lift U w∈MixedFlags.sections D (joint P Q e h j t) U.val := by
  have b : FreeConnection.section_ w∈MixedFlags.sections D (joint P Q e h j t) ⊤ := by
    apply (MixedFlags.mem D _).mpr
    intro x hx
    erw [MixedFlags.value D hx (FreeConnection.section_ w),mapped]
    exact ⟨_,(P.membership j t _).mp hw (FreeConnection.read x),(class_eq P Q e h x w).symm⟩
  have q := MixedFlags.restrict D _ (show U.val≤⊤ from le_top) b
  exact (FreeConnection.lift_cut (FreeConnection.full L) U (show U.val≤⊤ from le_top) w) ▸ q

theorem lowers : DeligneVariation.Lowers D (section_ P Q e h j t) (joint P Q e h j (t-1)) := by
  intro U δ a
  let w := column P j t a
  have b : DeligneVariation.atOpen D (section_ P Q e h j t) U a=FreeConnection.lift U w :=
    FreeConnection.lift_cut (FreeConnection.full L) U (show U.val≤⊤ from le_top) w
  rw [b]
  have c := FreeConnection.formula P.A.D (connection P.A) U δ w
  change ((D).F.affine U).apply δ (FreeConnection.lift U w)=_ at c
  rw [c]
  apply Submodule.sum_mem
  intro l _
  apply Submodule.smul_mem
  exact joins P Q e h j (t-1) U _ (P.derivative _ j t (picked P j t a))

theorem step : HodgeFlags.Step D (joint P Q e h j t) := by
  obtain ⟨a,b⟩ := frame P Q e h j t
  rw [←b]
  exact DeligneVariation.step D _ a

theorem transverse : HodgeFlags.Transverse D (joint P Q e h j t) (joint P Q e h j (t-1)) := by
  obtain ⟨a,b⟩ := frame P Q e h j t
  rw [←b]
  apply DeligneVariation.transverse D _ _ a _ (lowers P Q e h j t)
  rw [b]
  exact inf_le_inf_left _ (falling P Q e h (show t-1≤t by omega))

theorem parallel : Hodge.Parallel (A).germs (fun x v => v∈weight P Q e h j x) := by
  have b := step P Q e h j 0
  have c := transverse P Q e h j 0
  rw [first P Q e h j le_rfl] at b c
  rw [first P Q e h j (show (0:ℤ)-1≤0 by omega)] at c
  exact DeligneVariation.parallel D _ b c

end SharpPeriods.DeligneSteps


end

/-! ## Compatibility with every regular perverse realization on the stratum -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSteps
open CategoryTheory AlgebraicGeometry Schemes
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneGeneric DeligneGeometry DeligneCoherence DeligneRelative DeligneBasis
open DeligneAdapted (Column)
open GeometricDiagram GeometricStrata
open scoped AffineRings Schemes
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  [IsDomain L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
  {G:Diagram.Shape} {S:Rings K G} {B:Levels G} {k:ℕ} {J:∀x,Input S B k x}
  {u:K→ₐ[ℂ]L} (P:Frame J u)
  {T X Y:Space} [LocallyOfFiniteType T.hom] [CompactSpace T.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left] {p:X⟶T} {i:Y⟶X} [IsClosedImmersion i.left]
  {f:C(DeligneAdapted.Point K,Schemes.Point T)} (Q:Link S k p i f univ)
  {g:affine L⟶T} (e:∀x:DeligneAdapted.Point L,f (x.comp u)=points g x)
  (h:RelativeBetti.Geometric.Supports p i (range g.left))
open DeligneImages
open HodgeWeights (Flag)
open AlgebraicBundle (Op)
open scoped AlgebraicGeometry
local notation "D" => DeligneImages.image P Q e h
local notation "A" => change p i k g h
local notation "E" => DeligneImages.identifies P Q e h
local notation "M" => fun x => Input.M (J (old (u:=u) x))

variable {d:ℤ} (N:PerversePeriods.Realization (change p i k g h) d)
attribute [local irreducible] GeometricStrata.change

theorem realizes (j t:ℤ) : HodgeFlags.Step N.image (joint P Q e h j t) ∧
    HodgeFlags.Transverse N.image (joint P Q e h j t) (joint P Q e h j (t-1)) := by
  let Z := joint P Q e h j
  obtain ⟨m,hm,_⟩ := GeometricComparison.unique N.image D N.rational
    (AlgebraicBundle.Rational.singular _ (IntegralTraits.rational _ (arithmetic P Q e h)))
  let X' := fun v => HodgeFlags.part D _ (step P Q e h j v)
  have o (v) : HodgeWeights.Realizes D (Z v) (X' v) := HodgeFlags.realizes D _ (step P Q e h j v)
  let Y' := fun v => MixedComparison.move m (X' v)
  have a (v) : HodgeWeights.Realizes N.image (Z v) (Y' v) := fun x =>
    (MixedComparison.same_space hm _ x).trans (o v x)
  have b : Z t≤Z (t-1) := inf_le_inf_left _ (falling P Q e h (show t-1≤t by omega))
  exact ⟨(HodgeFlags.criterion _ _).mpr ⟨_,a t⟩,
    HodgeFlags.transverse _ _ _ _ _ (a t) (a (t-1)) b
      (MixedComparison.lowers m _ _ hm.2.1
        (HodgeFlags.lowers _ _ _ _ _ (transverse P Q e h j t) (o _) (o _)))⟩

theorem variation : HodgeFlags.Variation N (hodge P Q e h) where
  decreasing t := falling P Q e h (by omega)
  step t := by rw [←second P Q e h];exact (realizes P Q e h N k t).1
  transverse t := by
    have a := (realizes P Q e h N k (t+1)).2
    rwa [add_sub_cancel_right,second,second] at a

theorem conditions {l:ℕ} (w:Fin (l+1)→ℤ) (hw:Monotone w) :
    MixedFlags.Conditions (weight P Q e h ∘ w) (hodge P Q e h) N :=
  ⟨fun a => rising P Q e h (hw (by exact_mod_cast Nat.le_succ a.val)),fun a => parallel P Q e h (w a),
    variation P Q e h N⟩

def Result : Prop :=
  (∀j t,HodgeFlags.Step N.image (joint P Q e h j t) ∧
    HodgeFlags.Transverse N.image (joint P Q e h j t) (joint P Q e h j (t-1))) ∧
  ∀l (w:Fin (l+1)→ℤ),Monotone w → MixedFlags.Conditions (weight P Q e h ∘ w) (hodge P Q e h) N

theorem result : Result P Q e h N := ⟨realizes P Q e h N,fun _ => conditions P Q e h N⟩

structure Claims : Prop where
  comparison : ∀{K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [IsDomain L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    {G:Diagram.Shape} {S:Rings K G} {B:Levels G} {k:ℕ} {J:∀x,Input S B k x}
    {u:K→ₐ[ℂ]L} (P:Frame J u)
    {T X Y:Space} [LocallyOfFiniteType T.hom] [CompactSpace T.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] {p:X⟶T} {i:Y⟶X} [IsClosedImmersion i.left]
    {f:C(DeligneAdapted.Point K,Schemes.Point T)} (Q:Link S k p i f univ)
    {g:affine L⟶T} (e:∀x:DeligneAdapted.Point L,f (x.comp u)=points g x)
    (h:RelativeBetti.Geometric.Supports p i (range g.left))
    {d:ℤ} (N:PerversePeriods.Realization (change p i k g h) d),Result P Q e h N
theorem verified : Claims := ⟨@result⟩

end SharpPeriods.DeligneSteps
