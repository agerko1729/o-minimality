module

public import PeriodDeligneQuasiFinite

@[expose] public section

/-! # Disjoint integral affine sites covering a finite-type complex scheme -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedSites
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

structure Sites (X:Space) where
  count : ℕ
  site : Fin count → Site X
  apart : ∀j l,j≠l → Disjoint (site j).support (site l).support
  cover : ∀x:X.left,∃j,x∈(site j).support

variable (X:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left]
theorem sites : Nonempty (Sites X) := by
  let P (T:Piece X) := ∃A:Site X,A.support=T.support
  have a : Generic P (fun _ => True) := by
    apply GeometricStrata.generic
    intro A _
    obtain ⟨r,h,e⟩ := SpecializationStrata.generic_smooth A.R
    have : Algebra.IsStandardSmooth ℂ (Away r) := e
    have t : Smooth (affine (Away r)).hom :=
      (HasRingHomProperty.Spec_iff (P:=@Smooth)).mpr (RingHom.smooth_algebraMap.mpr inferInstance)
    exact ⟨r,h,t,A.shrink r h,rfl⟩
  obtain ⟨D,c⟩ := a.all (fun U hu => ⟨univ,isOpen_univ,by rwa [univ_inter],fun _ _ => trivial⟩)
  let E := (Fintype.equivFin D.pieces).symm
  choose F f using fun j => (c (E j).val (E j).property).1
  refine ⟨⟨_,F,?_,?_⟩⟩
  · intro j l h
    rw [f,f]
    exact D.disjoint _ (E j).property _ (E l).property (fun t => h (E.injective (Subtype.ext t)))
  intro x
  obtain ⟨T,hT,hx⟩ := D.covers x (mem_univ _)
  obtain ⟨j,hj⟩ := E.surjective ⟨T,hT⟩
  exact ⟨j,by rw [f,hj];exact hx⟩

end SharpPeriods.DeligneMarkedSites


end

/-! ## Simultaneous generic finiteness from finite fibers on complex points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedSites
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

variable {X Y:Space}
abbrev FiniteFibers (u:X⟶Y) := ∀x:Point Y,(along u ⁻¹' {x}).Finite
variable (p:X⟶affine K) (A:Site X)
abbrev base := algebraMapOf (A.enter≫p)
omit [Algebra.FiniteType ℂ K] in
theorem equation : specMap (base p A)=A.enter≫p := spec_recover _
omit [Algebra.FiniteType ℂ K] in
theorem finite (h:FiniteFibers p) : DeligneQuasiFinite.FiniteFibers (base p A) := by
  intro z
  let u (x:Character A.R) := along A.enter (specMap x)
  have a : Injective u := (along_inj A.enter).comp spec_inj
  refine ((h (specMap z)).preimage a.injOn).subset ?_
  intro x hx
  change along p (u x)=specMap z
  change specMap x≫A.enter≫p=specMap z
  rw [←equation,←spec_comp,hx]

variable [IsDomain K] (D:Sites X)
def Good (b:K) := ∀j,DeligneQuasiFinite.Step (base p (D.site j)) b
theorem common (h:FiniteFibers p) : ∃a:K,a≠0 ∧ ∀b:K,a∣b → b≠0 → Good p D b := by
  choose a ha r using fun j => DeligneQuasiFinite.existence _ (finite p (D.site j) h)
  exact ⟨∏ j,a j,Finset.prod_ne_zero_iff.mpr (fun j _ => ha j),
    fun b e q j => r j b ((Finset.dvd_prod_of_mem a (Finset.mem_univ j)).trans e) q⟩

end SharpPeriods.DeligneMarkedSites


end

/-! ## The immersion of each localized term into the restricted marking -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedSites
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

variable {X:Space} (p:X⟶affine K) (A:Site X) (b:K)
abbrev top := affine (Away (base p A b))
abbrev up : top p A b⟶X := principal (base p A b)≫A.enter
abbrev down := specMap (BoundaryFinite.restrict (base p A) b)
omit [Algebra.FiniteType ℂ K]
theorem commutes : up p A b≫p=down p A b≫principal b := by
  rw [up,Category.assoc,←equation,down,principal,principal,←spec_comp,←spec_comp]
  congr 1
  ext r
  simp [BoundaryFinite.restrict,Localization.awayMapₐ,localize,IsLocalization.Away.map,IsLocalization.map_eq]

def enter : top p A b⟶pull p (principal b) :=
  join p (principal b) (up p A b) (down p A b) (commutes p A b)
theorem fst : enter p A b≫pr₁ p (principal b)=up p A b := join_fst ..
theorem snd : enter p A b≫pr₂ p (principal b)=down p A b := join_snd ..
instance : IsImmersion (up p A b).left :=
  inferInstanceAs (IsImmersion ((principal (base p A b)).left≫A.enter.left))
instance : IsImmersion (enter p A b).left := by
  have : IsImmersion ((enter p A b).left≫(pr₁ p (principal b)).left) := by
    rw [show (enter p A b).left≫(pr₁ p (principal b)).left=(up p A b).left from congrArg Over.Hom.left (fst ..)]
    infer_instance
  exact IsImmersion.of_comp _ (pr₁ p (principal b)).left
theorem support (x:(top p A b).left) : (pr₁ p (principal b)).left ((enter p A b).left x)∈A.support :=
  ⟨(principal (base p A b)).left x,congrArg (fun t => t.left x) (fst p A b).symm⟩

end SharpPeriods.DeligneMarkedSites


end

/-! ## The localized sites still partition all scheme points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedSites
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

variable {X:Space} (p:X⟶affine K) (D:Sites X) (b:K)
omit [Algebra.FiniteType ℂ K]
theorem cover (x:(pull p (principal b)).left) : ∃j,x∈range (enter p (D.site j) b).left := by
  obtain ⟨j,y,hy⟩ := D.cover ((pr₁ p (principal b)).left x)
  let A := D.site j
  have h : p.left ((pr₁ p (principal b)).left x)∈range (principal b).left :=
    ⟨(pr₂ p (principal b)).left x,congrArg (fun t => t.left x) (square p (principal b)).symm⟩
  rw [←hy] at h
  change (A.enter≫p).left y∈range (principal b).left at h
  rw [←equation,principal_range] at h
  have m : y∈range (principal (base p A b)).left := by
    rw [principal_range]
    exact h
  obtain ⟨w,rfl⟩ := m
  have : IsOpenImmersion (pr₁ p (principal b)).left :=
    inferInstanceAs (IsOpenImmersion (Limits.pullback.fst p.left (principal b).left))
  refine ⟨j,w,(pr₁ p (principal b)).left.isEmbedding.injective ?_⟩
  exact (congrArg (fun t => t.left w) (fst p A b)).trans hy
theorem disjoint {i j:Fin D.count} (u:i≠j) :
    Disjoint (range (enter p (D.site i) b).left) (range (enter p (D.site j) b).left) :=
  Set.disjoint_left.mpr fun _ ⟨x,hx⟩ ⟨y,hy⟩ =>
    Set.disjoint_left.mp (D.apart i j u) (hx ▸ support p (D.site i) b x) (hy ▸ support p (D.site j) b y)
structure Claims : Prop where
  sites : ∀(X:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left],Nonempty (Sites X)
  generic : ∀ {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] {X:Space}
    (p:X⟶affine K) [IsDomain K] (D:Sites X),FiniteFibers p →
      ∃a:K,a≠0 ∧ ∀b:K,a∣b → b≠0 → Good p D b
theorem verified : Claims := ⟨@sites,@common⟩

end SharpPeriods.DeligneMarkedSites
