module

public import PeriodDeligneComparison
public import PeriodDelignePairWeights

@[expose] public section

/-! # A cover on the marked scheme by exact inverse images of affine opens -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIntrinsic
open CategoryTheory AlgebraicGeometry Topology Schemes
open DeligneTerms DeligneMarkedFaces DeligneUnpack DelignePairs
open DeligneLine (G edge)
open scoped Schemes AffineRings
variable {X Y:Space} {i:Y⟶X} {m:ℕ} {L:(objects i).Layout m}

theorem names (j:Cech.Index m) : Schemes.names (raise j)=Schemes.names j := by
  ext v
  simp [Schemes.mem_names,up]
def Exact (L:(objects i).Layout m) :=
  ∀j,((L.C 1).chart j).support=i.left ⁻¹' ((L.C 0).chart j).support
theorem sections (e:Exact L) (j:Cech.Index m) (x:Y.left) :
    x∈(L.C 1).sectionAt (Schemes.names j) ↔ i.left x∈(L.C 0).sectionAt (Schemes.names (raise j)) := by
  rw [names,Cover.mem_section,Cover.mem_section]
  exact forall_congr' fun l => imp_congr_right fun _ => Set.ext_iff.mp (e l) x

theorem exact_cover (i:Y⟶X) [IsClosedImmersion i.left] (S:Cover X m) :
    ∃L:(objects i).Layout m,Exact L ∧ L.C 0=S := by
  have n (j:Fin m) : ∃c:Chart Y,c.support=i.left ⁻¹' (S.chart j).support := by
    let V := (S.chart j).enter.left.opensRange
    exact PureActions.supporting (i.left ⁻¹ᵁ V) ((isAffineOpen_opensRange _).preimage _)
  choose c hc using n
  let T : Cover Y m := ⟨c,fun x => by
    obtain ⟨j,hj⟩ := S.covers (i.left x)
    exact ⟨j,(hc j).superset hj⟩⟩
  let a := DelignePairs.layout i S T (fun j => (hc j).subset)
  exact ⟨a,hc,rfl⟩

abbrev Main (L:(objects i).Layout m) := Regions (L.C 0) i
abbrev S (R:Main L) := AlgebraicBundleCech.diagram R (PureAtlas.structureMap X)
abbrev T (A:SchemesAt L) := grid A (cancel i)

def into (i:Y⟶X) (j:G.Node) : (objects i).X j⟶X :=
  Fin.cases (𝟙 X) (fun t => (Fin.eq_zero t).symm ▸ i) j
theorem at_zero : into i 0=𝟙 X := rfl
theorem at_one : into i 1=i := rfl

variable (R:Main L) (A:SchemesAt L)
theorem void (j:G.Node) (l:Cech.Index m) (h:¬Plain l) : IsEmpty (Schemes.affine (A j l).ring).left := by
  obtain ⟨v,_⟩ := (A j l).factors (not_not.mp h)
  exact ⟨fun x => isEmptyElim (v.left x)⟩
theorem vanishes (j:G.Node) (l:Cech.Index m) (h:¬Plain l) : Subsingleton (A j l).ring := by
  have z := void A j l h
  by_contra! e
  have := e
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum (A j l).ring) := PrimeSpectrum.nonempty_iff_nontrivial.mpr e
  exact z.false x

end SharpPeriods.DeligneIntrinsic


end

/-! ## Isomorphisms of the rings on each nonempty chart -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIntrinsic
open CategoryTheory AlgebraicGeometry Topology Schemes
open DeligneTerms DeligneMarkedFaces DeligneUnpack DelignePairs
open DeligneLine (G edge)
open scoped Schemes AffineRings
variable {X Y:Space} {i:Y⟶X} {m:ℕ} {L:(objects i).Layout m}

variable (R:Main L) (A:SchemesAt L) (e:Exact L)
include e in
theorem forward (j:G.Node) (l:Cech.Index m) :
    ∃g:Schemes.affine (A j l).ring⟶Schemes.affine (R (atNode j l)).ring,
      g ≫ (R (atNode j l)).into=(A j l).into ≫ into i j := by
  by_cases q:Plain l
  swap
  · have := void A j l q
    exact ⟨vacuous,PureActions.unmarked _ _⟩
  fin_cases j
  · obtain ⟨s,hs⟩ := (R l).universal _ (A 0 l).into (A 0 l).inside (fun h => (q h).elim)
    exact ⟨s,hs.trans (Category.comp_id _).symm⟩
  have t : range ((A 1 l).into ≫ i).left ⊆ ((L.C 0).sectionAt (Schemes.names (raise l)) : Set ((objects i).X 0).left) := by
    rintro _ ⟨x,rfl⟩
    exact (sections e l _).mp ((A 1 l).inside (mem_range_self x))
  exact (R (raise l)).universal _ _ t (fun _ => ⟨(A 1 l).into,rfl⟩)

include e in
theorem backward (j:G.Node) (l:Cech.Index m) (q:Plain l) :
    ∃g:Schemes.affine (R (atNode j l)).ring⟶Schemes.affine (A j l).ring,
      g ≫ ((A j l).into ≫ into i j)=(R (atNode j l)).into := by
  fin_cases j
  · obtain ⟨s,hs⟩ := (A 0 l).universal _ (R l).into (R l).inside (fun h => (q h).elim)
    exact ⟨s,(congrArg (s ≫ ·) (Category.comp_id _)).trans hs⟩
  obtain ⟨s,hs⟩ := (R (raise l)).factors (not_not.mp (marked l))
  have t : range s.left ⊆ ((L.C 1).sectionAt (Schemes.names l) : Set ((objects i).X 1).left) := by
    rintro _ ⟨x,rfl⟩
    refine (sections e l _).mpr ?_
    change (s ≫ i).left x ∈ _
    rw [hs]
    exact (R (raise l)).inside (mem_range_self x)
  obtain ⟨v,hv⟩ := (A 1 l).universal _ s t (fun h => (q h).elim)
  exact ⟨v,(Category.assoc v _ i).symm.trans ((congrArg (· ≫ i) hv).trans hs)⟩

def f (j:G.Node) (l:Cech.Index m) : (R (atNode j l)).ring →ₐ[ℂ] (A j l).ring :=
  algebraMapOf (forward R A e j l).choose
theorem law (j:G.Node) (l:Cech.Index m) :
    specMap (f R A e j l) ≫ (R (atNode j l)).into=(A j l).into ≫ into i j := by
  rw [f,spec_recover]
  exact (forward R A e j l).choose_spec

end SharpPeriods.DeligneIntrinsic


end

/-! ## The map of rings and its inverse on active terms -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIntrinsic
open CategoryTheory AlgebraicGeometry Topology Schemes
open DeligneTerms DeligneMarkedFaces DeligneUnpack DelignePairs
open DeligneLine (G edge)
open scoped Schemes AffineRings
variable {X Y:Space} {i:Y⟶X} {m:ℕ} {L:(objects i).Layout m}

variable (R:Main L) (A:SchemesAt L) (e:Exact L)
theorem bijective [IsClosedImmersion i.left] (j:G.Node) (l:Cech.Index m) (h:Plain l) :
    Bijective (f R A e j l) := by
  have : Mono (into i j).left := by
    fin_cases j
    · exact inferInstanceAs (Mono (𝟙 X.left))
    exact inferInstanceAs (Mono i.left)
  obtain ⟨b,hb⟩ := backward R A e j l h
  let a := (forward R A e j l).choose
  have ha : a ≫ (R (atNode j l)).into=(A j l).into ≫ into i j := (forward R A e j l).choose_spec
  have u : a ≫ b=𝟙 _ := by
    apply (A j).inject l
    apply Over.OverMorphism.ext
    apply (cancel_mono (into i j).left).mp
    have x : ((a ≫ b) ≫ (A j l).into) ≫ into i j=(𝟙 _ ≫ (A j l).into) ≫ into i j := by
      rw [Category.id_comp,Category.assoc,Category.assoc,hb,ha]
    exact congrArg Over.Hom.left x
  have v : b ≫ a=𝟙 _ := by
    apply R.inject (atNode j l)
    rw [Category.id_comp,Category.assoc,ha,hb]
  exact (PureAtlas.algebra ⟨a,b,u,v⟩).bijective

theorem inside (j l:Cech.Index m) (g:Edge j l) :
    specMap ((S R).abs.map j l g) ≫ (R j).into=(R l).into := by
  change specMap (R.restriction j l (Cech.adj g).subset) ≫ _=_
  rw [Regions.restriction,spec_recover,Regions.arrow_fac]

theorem square (j:G.Node) (l s:Cech.Index m) (a:Edge l s) (b:Edge (atNode j l) (atNode j s)) :
    (f R A e j s).comp ((S R).abs.map _ _ b)=((charts A j).abs.map l s a).comp (f R A e j l) := by
  apply spec_inj
  apply R.inject (atNode j l)
  exact DeligneCanonical.agrees ((inside R _ _ b).trans (Category.comp_id _).symm)
    (law R A e j l) (law R A e j s) ((DeligneCanonical.inside A j l s a).trans (Category.comp_id _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

def unpack : Unpack (S R) (T A) where
  f := f R A e
  empty := vanishes A
  main j l _ a := square R A e 0 j l a a
  mark j l t a := square R A e 1 j l a (upperEdge t a)
  outer j q := by
    apply spec_inj
    apply R.inject j
    exact DeligneCanonical.agrees ((inside R j _ _).trans (Category.comp_id _).symm)
      (law R A e 0 j) (law R A e 1 j) (DeligneTerms.law A 0 1 edge j) rfl

theorem complete [IsClosedImmersion i.left] : (unpack R A e).Complete := bijective R A e

end SharpPeriods.DeligneIntrinsic


end

/-! ## The relative Čech filtration agrees with the mixed Hodge filtration -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIntrinsic
open CategoryTheory AlgebraicGeometry Topology Schemes
open DeligneTerms DeligneMarkedFaces DeligneUnpack DelignePairs
open DeligneLine (G edge)
open scoped Schemes AffineRings
variable {X Y:Space} {i:Y⟶X} {m:ℕ} {L:(objects i).Layout m}

theorem route {U:Double ℂ m} {D:Diagram.System G} {Z:TopCat.{0}} {V:Set Z} {k:ℕ}
    (O:DeligneGrid.Model U D) (c:D.Cancel) {g:∀i,C(D.X i,Z)}
    (z:Hyperdescent.Pair.Resolves D V g k) [Module.Finite ℤ (RelativeBetti.HZ (Cycles.Transport.pair V) k)]
    (E:U.Presentation) (w:U.Smooth) [DeligneGrid.Model.Finite D]
    (s:O.Criteria E) (p:ℤ) :
    (((O.resolution E w c (DeligneCech.defined m) (DeligneRational.shape 1) s).pair z).structure').F p=
      ((Unpack.F U).on k p).map (DeligneComparison.right O c z E w).toLinearMap := rfl

variable (R:Main L) (A:SchemesAt L) (e:Exact L)
abbrev map (X:Space) := PureAtlas.structureMap X
theorem compatible : DeligneComparison.Compatible (unpack R A e) (model A (cancel i))
    (DeligneCech.chart R (map X)) (dest i) := by
  intro j _ _
  apply ContinuousMap.ext
  intro x
  let y : (A 0 j).ring →ₐ[ℂ]ℂ := x
  change specMap (y.comp (f R A e 0 j)) ≫ (R j).into=specMap y ≫ (A 0 j).into
  rw [spec_comp,Category.assoc]
  exact congrArg (specMap y ≫ ·) ((law R A e 0 j).trans (Category.comp_id _))

variable [Pure X] [Pure Y] [IsClosedImmersion i.left]
attribute [local instance] DelignePairs.pure DelignePairs.finite DelignePairs.smooth
abbrev condition (i:Y⟶X) := DelignePairs.mark i
abbrev original (i:Y⟶X) [IsClosedImmersion i.left] (k:ℕ) :=
  DeligneCech.F (map X) (V:=condition i) (b:=i) rfl k

variable (E:AffineRings.Layout (R.covering (map X)).cochains)
    (P:Frames A)
include A e P in
set_option maxHeartbeats 800000 in
theorem reads (k:ℕ) (p:ℤ) :
    DeligneCech.step R (map X) (V:=condition i) rfl E k p=(DelignePairs.mixed i k).F p := by
  rw [DelignePairs.computes i k A P]
  have ht := DeligneComparison.filtration (unpack R A e) (model A (cancel i)) (cancel i).system
    (DeligneCech.resolves (DeligneCech.atlas R (map X) (V:=condition i) rfl) k) (DelignePairs.resolves i k)
    (compatible R A e) (DeligneCech.frames R (map X) E) (frames A (cancel i) P) (DeligneTerms.smooth A (cancel i))
    (complete R A e) p
  have := DeligneTerms.finite (objects i)
  exact ht.trans (route (model A (cancel i)) (cancel i).system (DelignePairs.resolves i k)
    (frames A (cancel i) P) (DeligneTerms.smooth A (cancel i)) (DeligneTerms.criteria A (cancel i) P) p).symm


include R A e P in
theorem strict : PureFibers.strict (map X) i := by
  apply (DeligneCech.strict R (map X)).mp
  exact (unpack R A e).strict (complete R A e)
    (DeligneTerms.strict A (cancel i) (DeligneRational.shape 1) P)

end SharpPeriods.DeligneIntrinsic


end

/-! ## Identification by intrinsic filtrations on the original pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIntrinsic
open CategoryTheory AlgebraicGeometry Topology Schemes
open DeligneTerms DeligneMarkedFaces DeligneUnpack DelignePairs
open DeligneLine (G edge)
open scoped Schemes AffineRings
variable {X Y:Space} {i:Y⟶X} {m:ℕ} {L:(objects i).Layout m}

variable (i:Y⟶X) [Pure X] [Pure Y] [IsClosedImmersion i.left]
attribute [local instance] DelignePairs.pure DelignePairs.smooth DelignePairs.finite
theorem identifies : PureFibers.strict (map X) i ∧ ∀k,(DelignePairs.mixed i k).F=original i k := by
  obtain ⟨_,⟨U⟩⟩ := DelignePairs.covers i
  obtain ⟨L,h,_⟩ := exact_cover i (U.C 0)
  have := locallyFinite (map X)
  have := separated (map X)
  let R : Main L := (show Cover X _ from L.C 0).regions i
  let A := DeligneTerms.regions L
  let P := reference A
  let E := PureFibers.layout (map X) i R
  refine ⟨strict R A h P,fun k => funext fun p => ?_⟩
  exact (reads R A h E P k p).symm.trans (DeligneCech.actual R (map X) (b:=i) (V:=condition i) rfl E k p)

theorem determines (k:ℕ) : ∃!M:DeligneCanonical.Mixed (condition i) k,
    M.F=original i k ∧ M.W=DelignePairWeights.W (condition i) k :=
  let z := DelignePairs.mixed i k
  let e := (identifies i).2 k
  let r := DelignePairWeights.computes i k
  ⟨z,⟨e,r⟩,fun _ h => DeligneGeometry.Mixed.independent
    (fun n => (congrFun (h.2.trans r.symm) n).le) (fun p => (congrFun (h.1.trans e.symm) p).le)⟩

theorem periods {C:Cover X m} (R:Regions C i) (E:AffineRings.Layout (R.covering (map X)).cochains)
    (k:ℕ) (p:ℤ) : (DelignePairs.mixed i k).F p=DeligneCech.step R (map X) (V:=condition i) rfl E k p :=
  (congrFun ((identifies i).2 k) p).trans (DeligneCech.actual R (map X) (b:=i) (V:=condition i) rfl E k p).symm

structure Claims : Prop where
  canonical : ∀{X Y:Space} (i:Y⟶X) [Pure X] [Pure Y] [IsClosedImmersion i.left],
    PureFibers.strict (map X) i ∧ ∀k,∃!M:DeligneCanonical.Mixed (condition i) k,
      M.F=original i k ∧ M.W=DelignePairWeights.W (condition i) k
  periods : ∀{X Y:Space} (i:Y⟶X) [Pure X] [Pure Y] [IsClosedImmersion i.left]
    {m:ℕ}{C:Cover X m} (R:Regions C i) (E:AffineRings.Layout (R.covering (map X)).cochains)
    (k:ℕ) (p:ℤ), (DelignePairs.mixed i k).F p=DeligneCech.step R (map X) (V:=condition i) rfl E k p

theorem verified : Claims := ⟨fun i _ _ _ => ⟨(identifies i).1,determines i⟩,
  fun {_ _} i _ _ _ {_ _} R E => periods i R E⟩

end SharpPeriods.DeligneIntrinsic
