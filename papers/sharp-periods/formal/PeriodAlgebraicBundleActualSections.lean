module

public import PeriodAlgebraicBundleActualSections.Transfer

@[expose] public section

/-! # Horizontal pullbacks of classes across singular strata -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualSections
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleActualBase (family Matches extend evaluates)
open AlgebraicBundleSheaf (source read)
open AlgebraicBundleRestriction (forward)
variable {X Y S T:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left] (k:ℕ) [Smooth T.hom] [CompactSpace T.left]
    (u:T⟶S) (g:RelativeBetti.Local.Stable (RelativeBetti.family (pr₂ p u) (pullMap p u i)))
variable {p i k u g}
attribute [local instance] AlgebraicBundleActualBase.loc AlgebraicBundleActualBase.sep compact
variable [LocallyOfFiniteType p.left] [IsSeparated p.left] (D:Image (family p i k u g))

variable (r:RegularSingular D.F)
open AlgebraicBundleSheaf.Site (Derv deriv)
open AlgebraicBundle (Op)
variable {V:Op S} {W:Op T} (e:W.val≤u.left ⁻¹ᵁ V.val) {d:Derv V} {b:Derv W} (rel:Related e d b)

abbrev periodSection (v:Γ(source p i k,V.val)) := extend D (read p i k V.val v) e r
variable (v:Γ(source p i k,V.val)) (E:LocalClass.Site p i) (s:E.Classes k)
    (hs:Presents (read p i k V.val v) (E.rep s))
    {B:Patch T} [IsOpenImmersion B.enter.left] {f:E.patch.ring→ₐ[ℂ]B.ring}
    (h:Adapted p i u E.patch B f) (l:(target E h).openSet≤W.val)
include rel hs in
theorem localize :
    AlgebraicBundle.Stalk.cut D.M l ((D.F.affine W).apply b (periodSection D r e v)) =
    AlgebraicBundle.Stalk.cut D.M l (periodSection D r e (((AlgebraicBundleSheaf.connection p i k).affine V).apply d v)) := by
  let J := target E h
  have hj : E.openSet≤V.val := hs.choose
  let z := h.change E.atlas k s
  let t := deriv hj d s
  let y := ((AlgebraicBundleSheaf.connection p i k).affine V).apply d v
  have hy : Presents (read p i k V.val y) (E.rep t) :=
    AlgebraicBundleSheaf.actual p i k V d v E s hj hs
  have h₁ : AlgebraicBundle.Stalk.cut D.M l (periodSection D r e v)=sectionAt D r J z :=
    AlgebraicBundleActualBase.reads D _ e (E.rep s) h r hs l
  have h₂ : AlgebraicBundle.Stalk.cut D.M l (periodSection D r e y)=sectionAt D r J (h.change E.atlas k t) :=
    AlgebraicBundleActualBase.reads D _ e (E.rep t) h r hy l
  have hd : deriv l b z=h.change E.atlas k t := derivative E h e d b rel hj l s
  exact (atSite D r J l b _ z h₁).trans ((congrArg (sectionAt D r J) hd).trans h₂.symm)

end SharpPeriods.AlgebraicBundleActualSections


end

/-! ## A horizontal morphism to the pushforward of the regular Betti realization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualSections
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleActualBase (family Matches extend evaluates)
open AlgebraicBundleSheaf (source read)
open AlgebraicBundleRestriction (forward)
variable {X Y S T:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left] (k:ℕ) [Smooth T.hom] [CompactSpace T.left]
    (u:T⟶S) (g:RelativeBetti.Local.Stable (RelativeBetti.family (pr₂ p u) (pullMap p u i)))
variable {p i k u g}
attribute [local instance] AlgebraicBundleActualBase.loc AlgebraicBundleActualBase.sep compact
variable [LocallyOfFiniteType p.left] [IsSeparated p.left] (D:Image (family p i k u g))

variable (r:RegularSingular D.F)
open AlgebraicBundleSheaf.Site (Derv deriv)
open AlgebraicBundle (Op)
variable {V:Op S} {W:Op T} (e:W.val≤u.left ⁻¹ᵁ V.val) {d:Derv V} {b:Derv W} (rel:Related e d b)

include rel in
theorem differentiate (v:Γ(source p i k,V.val)) :
    (D.F.affine W).apply b (periodSection D r e v)=
      periodSection D r e (((AlgebraicBundleSheaf.connection p i k).affine V).apply d v) := by
  apply RationalMorphism.separates
  intro x hx t
  obtain ⟨a,ha,B,hB,f,h,hx',hi⟩ := AlgebraicBundleActualChange.around (read p i k V.val v) e _ hx
  let E : LocalClass.Site p i := ⟨a.patch,a.chart⟩
  have q := localize D r e rel v E a.z ha h hi
  exact (t.restrict hi hx' _).symm.trans ((congrArg t.eval q).trans (t.restrict hi hx' _))

open AlgebraicBundleInverse (at')
def Parallel (m:source p i k ⟶ forward (M:=D.M) u) :=
  ∀ (V:Op S) (W:Op T) (e:W.val≤u.left ⁻¹ᵁ V.val) (d:Derv V) (b:Derv W), Related e d b →
  ∀v:Γ(source p i k,V.val),
    (D.F.affine W).apply b (at' m e v)=at' m e (((AlgebraicBundleSheaf.connection p i k).affine V).apply d v)
theorem equality (m:source p i k ⟶ forward (M:=D.M) u) (hm:Identifies D m)
    (v:Γ(source p i k,V.val)) : at' m e v=periodSection D r e v :=
  AlgebraicBundleActualBase.unique D _ (AlgebraicBundleActualBase.cut D _ (hm V.val v) e)
    (evaluates D _ e r)
include r in
theorem horizontal {m:source p i k ⟶ forward (M:=D.M) u} (hm:Identifies D m) : Parallel D m := by
  intro V W e d b rel v
  rw [equality D r e m hm,equality D r e m hm]
  exact differentiate D r e rel v
def Correct := ∃!m,Identifies D m ∧ Parallel D m
include r in
theorem correct : Correct D := by
  obtain ⟨m,hm,hu⟩ := comparison D r
  exact ⟨m,⟨hm,horizontal D r hm⟩,fun n hn =>hu n hn.1⟩

end SharpPeriods.AlgebraicBundleActualSections


end

/-! ## A simultaneous, horizontal comparison from the unreduced original scheme -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualSections
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleActualBase (family)
open RelativeBetti.Geometric (Supports Partition)
variable {X Y S T:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left] (k:ℕ) [Smooth T.hom] [CompactSpace T.left]
    (u:T⟶S) (g:RelativeBetti.Local.Stable (RelativeBetti.family (pr₂ p u) (pullMap p u i)))

variable [LocallyOfFiniteType p.left] [IsSeparated p.left]
def On (R:Set S.left) := ∀(T:Space) [Smooth T.hom] [CompactSpace T.left]
  (u:T⟶S), range u.left⊆R → ∃g:RelativeBetti.Local.Stable (RelativeBetti.family (pr₂ p u) (pullMap p u i)),
    ∀k, (∀d:ℤ,Correct (GeometricGlobal.image (family p i k u g) d)) ∧
        ∀D:Image (family p i k u g),RegularSingular D.F → Correct D
theorem overSet {R:Set S.left} (h:Supports p i R) : On p i R := by
  intro T _ _ u a
  let g := (RelativeBetti.Local.invariant _ _ (h.restricted p i u a)).stable
  exact ⟨g,fun k=>⟨fun d=>correct _ (GeometricGlobal.regular (family p i k u g) d),fun D hr=>correct D hr⟩⟩
def Stratified := ∃U:Partition S univ,∀T∈U.pieces, Supports p i T.support ∧ On p i T.support
theorem all : Stratified p i := by
  obtain ⟨D,hD⟩ := RelativeBetti.Geometric.partition ⊤ (RelativeBetti.Geometric.selectable p i)
  exact ⟨D,fun T hT=>⟨hD T hT,overSet p i (hD T hT)⟩⟩

end SharpPeriods.AlgebraicBundleActualSections


end

/-! ## The scheme module result -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualSections
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleActualBase (family)
structure Claims : Prop where
  base : ∀{X Y S T:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    {p:X⟶S} {i:Y⟶X} [IsClosedImmersion i.left] {k:ℕ} [Smooth T.hom] [CompactSpace T.left]
    {u:T⟶S} {g:RelativeBetti.Local.Stable (RelativeBetti.family (pr₂ p u) (pullMap p u i))}
    [LocallyOfFiniteType p.left] [IsSeparated p.left] (D:Image (family p i k u g)), RegularSingular D.F → Correct D
  strata : ∀{X Y S:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left] [LocallyOfFiniteType p.left] [IsSeparated p.left],Stratified p i
theorem verified : Claims where
  base := @correct
  strata := @all

end SharpPeriods.AlgebraicBundleActualSections
