module

public import PeriodAlgebraicBundleActualSections

@[expose] public section

/-! # Characterizing a scheme pullback on actual representatives -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualPairing
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleActualBase (family)
open AlgebraicBundleActualChange (restrict)
open AlgebraicBundleSheaf (intrinsic source read gauss)
open AlgebraicBundleRestriction (forward)
open AlgebraicBundleInverse (at' sections Inverse)
attribute [local instance] AlgebraicBundleActualBase.loc AlgebraicBundleActualBase.sep AlgebraicBundleActualSections.compact
variable {X Y S T:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left] (k:ℕ) [Smooth T.hom] [CompactSpace T.left]
    (u:T⟶S) (g:RelativeBetti.Local.Stable (RelativeBetti.family (pr₂ p u) (pullMap p u i)))
variable [LocallyOfFiniteType p.left] [IsSeparated p.left]

abbrev Src := source p i k
abbrev Dst := source (pr₂ p u) (pullMap p u i) k
abbrev Map := Src p i k ⟶ forward (M:=Dst p i k u) u
variable {p i k u}
def Termwise (m:Map p i k u) :=
  ∀ (V:S.left.Opens) (s:Γ(Src p i k,V)) (a:Representative p i k),
    Presents (read p i k V s) a →
    ∀(B:Patch T) [IsOpenImmersion B.enter.left] (f:a.patch.ring→ₐ[ℂ]B.ring)
      (h:Adapted p i u a.patch B f) (j:(restrict a h).openSet≤u.left ⁻¹ᵁ V),
      read (pr₂ p u) (pullMap p u i) k (restrict a h).openSet (at' m j s)=(restrict a h).asSection
def Evaluates (m:Map p i k u) := ∀(V:S.left.Opens) (s:Γ(Src p i k,V))
    (x:Point T),origin x∈u.left ⁻¹ᵁ V → ∀b:betti (pr₂ p u) (pullMap p u i) x k,
    values (read (pr₂ p u) (pullMap p u i) k (u.left ⁻¹ᵁ V) (m.app V s)) x b=
      values (read p i k V s) (along u x) (rebase p i k u x b)

omit [CompactSpace S.left] [CompactSpace T.left] in
theorem cut (m:Map p i k u) {V:S.left.Opens} {W:T.left.Opens} (e:W≤u.left ⁻¹ᵁ V)
    (s:Γ(Src p i k,V)) (x:Point T) (hx:origin x∈W) :
    values (read (pr₂ p u) (pullMap p u i) k W (at' m e s)) x=
      values (read (pr₂ p u) (pullMap p u i) k (u.left ⁻¹ᵁ V) (m.app V s)) x := by
  let y : Γ(Dst p i k u,u.left ⁻¹ᵁ V) := m.app V s
  have t := AlgebraicBundleSheaf.cut (pr₂ p u) (pullMap p u i) k e y
  exact (congrArg (fun z=>values z x) t).trans (LocalClass.restrict_value _ e x hx)
omit [CompactSpace S.left] [CompactSpace T.left] in
theorem computes (m:Map p i k u) (h:Termwise m) : Evaluates m := by
  intro V s x hx b
  obtain ⟨a,ha,B,hB,f,t,hx',j⟩ := AlgebraicBundleActualChange.around (read p i k V s) le_rfl _ hx
  rw [←cut m j s x hx',h V s a ha B f t j]
  exact AlgebraicBundleActualChange.periods a t _ ha x hx' b

end SharpPeriods.AlgebraicBundleActualPairing


end

/-! ## An intrinsic horizontal morphism without stability of the original family -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualPairing
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleActualBase (family)
open AlgebraicBundleActualChange (restrict)
open AlgebraicBundleSheaf (intrinsic source read gauss)
open AlgebraicBundleRestriction (forward)
open AlgebraicBundleInverse (at' sections Inverse)
attribute [local instance] AlgebraicBundleActualBase.loc AlgebraicBundleActualBase.sep AlgebraicBundleActualSections.compact
variable {X Y S T:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left] (k:ℕ) [Smooth T.hom] [CompactSpace T.left]
    (u:T⟶S) (g:RelativeBetti.Local.Stable (RelativeBetti.family (pr₂ p u) (pullMap p u i)))
variable [LocallyOfFiniteType p.left] [IsSeparated p.left]

variable {p i k u g} (h:Computed (family p i k u g))
abbrev system := AlgebraicBundleActual.image _ h 0
theorem period {W:T.left.Opens} (s:Γ(Dst p i k u,W)) (x:Point T) (hx:origin x∈W)
    (b:betti (pr₂ p u) (pullMap p u i) x k) :
    (system h).period s x b=values (read (pr₂ p u) (pullMap p u i) k W s) x b :=
  AlgebraicBundleActual.identity _ h 0 W s x hx b
theorem equivalent (m:Map p i k u) : Evaluates m ↔ AlgebraicBundleActualSections.Identifies (system h) m :=
  ⟨fun a V s x hx b=>(period h _ x hx b).trans (a V s x hx b),
   fun a V s x hx b=>(period h _ x hx b).symm.trans (a V s x hx b)⟩

include h in
theorem faithful (m:Map p i k u) (a:Evaluates m) : Termwise m := by
  intro V s b hs B hB f t j
  let E := restrict b t
  let r := read (pr₂ p u) (pullMap p u i) k E.openSet
  let v := r.symm E.asSection
  have hv : r v=E.asSection := r.apply_symm_apply _
  have e : at' m j s=v := by
    apply AlgebraicBundleActualBase.unique (system h) (read p i k V s)
    · intro x hx c
      exact (period h _ x hx c).trans ((DFunLike.congr_fun (cut m j s x hx) c).trans (a V s x (j hx) c))
    intro x hx c
    refine (period h _ x hx c).trans ?_
    change values (r v) x c=_
    rw [hv]
    exact AlgebraicBundleActualChange.periods b t _ hs x hx c
  exact (congrArg r e).trans hv

def Parallel (m:Map p i k u) :=
  ∀(V:AlgebraicBundle.Op S) (W:AlgebraicBundle.Op T) (e:W.val≤u.left ⁻¹ᵁ V.val)
    (d:AlgebraicBundleSheaf.Site.Derv V) (b:AlgebraicBundleSheaf.Site.Derv W),
    AlgebraicBundleActualSections.Related e d b → ∀v:Γ(Src p i k,V.val),
      ((AlgebraicBundleSheaf.connection (pr₂ p u) (pullMap p u i) k).affine W).apply b (at' m e v)=
      at' m e (((AlgebraicBundleSheaf.connection p i k).affine V).apply d v)
def Correct (m:Map p i k u) := Termwise m ∧ Evaluates m ∧ Parallel m
include h in
theorem comparison : ∃!m:Map p i k u,Correct m := by
  obtain ⟨m,hm,he⟩ := AlgebraicBundleActualSections.correct (system h) (AlgebraicBundleActual.logarithmic _ h 0)
  have a : Evaluates (show Map p i k u from m) := (equivalent h m).mpr hm.1
  exact ⟨m,⟨faithful h m a,a,hm.2⟩,fun v hv=>he v ⟨(equivalent h v).mp hv.2.1,hv.2.2⟩⟩

end SharpPeriods.AlgebraicBundleActualPairing


end

/-! ## The pullback isomorphism computed by termwise changes of every representative -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualPairing
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleActualBase (family)
open AlgebraicBundleActualChange (restrict)
open AlgebraicBundleSheaf (intrinsic source read gauss)
open AlgebraicBundleRestriction (forward)
open AlgebraicBundleInverse (at' sections Inverse)
attribute [local instance] AlgebraicBundleActualBase.loc AlgebraicBundleActualBase.sep AlgebraicBundleActualSections.compact

attribute [local instance] AlgebraicBundleIntrinsic.compact
variable {S T:Space} [Smooth S.hom] [CompactSpace S.left] [Smooth T.hom] [CompactSpace T.left]
    (P:Pair S) [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] (u:T⟶S)
    (g:RelativeBetti.Local.Stable (RelativeBetti.family (pr₂ P.p u) (pullMap P.p u P.i)))

abbrev changed := family P.p P.i P.degree u g
local instance loc : LocallyOfFiniteType (changed P u g).p.left :=
  inferInstanceAs (LocallyOfFiniteType (Schemes.pr₂ P.p u).left)
local instance sep : IsSeparated (changed P u g).p.left := inferInstanceAs (IsSeparated (Schemes.pr₂ P.p u).left)
def cycles : GeometricComparison.Compatible P (changed P u g) u where
  toCycle := GeometricStrata.lin P.p P.i P.degree u
  along γ _ _ h := (Schemes.base_travels P.p P.i P.degree u γ _ _).mp h
def Pulls := ∃!e:Inverse u (intrinsic P) ≅ intrinsic (changed P u g),
    Correct (p:=P.p) (i:=P.i) (k:=P.degree) (u:=u) (sections u e) ∧
    AlgebraicBundleInverse.Parallel u (gauss (changed P u g)) (gauss P) e
theorem compatible (e:Inverse u (intrinsic P) ≅ intrinsic (changed P u g)) :
    Evaluates (p:=P.p) (i:=P.i) (k:=P.degree) (u:=u) (sections u e) ↔
    AlgebraicBundleActualPull.Periods (cycles P u g) e := by
  let m:Map P.p P.i P.degree u := sections u e
  constructor
  · intro h V W i s x hx b
    exact (DFunLike.congr_fun (cut m i s x hx) b).trans (h W s x (i hx) b)
  intro h V s x hx b
  exact (DFunLike.congr_fun (cut m le_rfl s x hx) b).symm.trans (h _ V le_rfl s x hx b)
theorem pulls (p:Computed P) (q:Computed (changed P u g)) : Pulls P u g := by
  obtain ⟨e,he,ue⟩ := AlgebraicBundleActualPull.inverse (cycles P u g) p q
  let m:Map P.p P.i P.degree u := sections u e
  have a:Evaluates m := (compatible P u g e).mpr he.1
  have b:Parallel m := AlgebraicBundleActualSections.horizontal (system q) (AlgebraicBundleActual.logarithmic _ q 0)
    ((equivalent q m).mp a)
  exact ⟨e,⟨⟨faithful q m a,a,b⟩,he.2⟩,fun t ht=>ue t ⟨(compatible P u g t).mp ht.1.2.1,ht.2⟩⟩

end SharpPeriods.AlgebraicBundleActualPairing
