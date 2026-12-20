module

public import PeriodDeligneExamples

@[expose] public section

/-! # A finite tuple of complex points defines a unique scheme morphism -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Schemes
open DeligneTerms DeligneExamples
open scoped Schemes
variable {X Y : Space} {m n : ℕ}

abbrev R (m:ℕ) (_:Fin m) := CommRingCat.of ℂ
abbrev terms (m:ℕ) (j:Fin m) := Spec (R m j)
abbrev identify (m:ℕ) : (∐ terms m) ⟶ (points m).left := sigmaSpec (R m)
abbrev entry (j:Fin m) : Point (points m) := specMap (Pi.evalAlgHom ℂ _ j)
theorem equation (j:Fin m) : Sigma.ι (terms m) j ≫ identify m=(entry j).left := ι_sigmaSpec _ _

theorem ext' {A:Scheme} {f g:(points m).left⟶A} (e:∀j,(entry j).left ≫ f=(entry j).left ≫ g) : f=g := by
  apply (cancel_epi (identify m)).mp
  apply Sigma.hom_ext
  intro j
  rw [←Category.assoc,←Category.assoc,equation]
  exact e j

theorem ext {f g:points m⟶X} (e:∀j,entry j ≫ f=entry j ≫ g) : f=g :=
  Over.OverMorphism.ext (ext' (fun j => congrArg Over.Hom.left (e j)))

variable (b:Fin m→Point X)
abbrev flat : (∐ terms m)⟶X.left := Sigma.desc fun j => (b j).left
abbrev top : (points m).left⟶X.left := inv (identify m) ≫ flat b
theorem factor (j:Fin m) : (entry j).left ≫ top b=(b j).left := by
  rw [←equation,top,Category.assoc,IsIso.hom_inv_id_assoc]
  exact Sigma.ι_comp_desc _ _

def scheme : points m⟶X := Over.homMk (top b) (by
  apply ext'
  intro j
  rw [←Category.assoc,factor,(b j).w,(entry j).w])

theorem atPoint (j:Fin m) : entry j ≫ scheme b=b j := Over.OverMorphism.ext (factor b j)

theorem closed_points : Surjective (fun j:Fin m => origin (entry j)) := by
  intro x
  obtain ⟨⟨j,y⟩,e⟩ := (sigmaMk (terms m)).surjective ((inv (identify m)) x)
  rw [sigmaMk_mk] at e
  have s : (entry j).left y=x := by
    rw [←equation,Scheme.Hom.comp_apply,e,←Scheme.Hom.comp_apply,IsIso.inv_hom_id]
    rfl
  exact ⟨j,((singleton (entry j)).subset (show x∈range (entry j).left from ⟨y,s⟩)).symm⟩

end SharpPeriods.DeligneMarked


end

/-! ## Every finite subset of a complex scheme locally of finite type is a closed reduced marking -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Schemes
open DeligneTerms DeligneExamples
open scoped Schemes
variable {X Y : Space} {m n : ℕ}

theorem entries : Surjective (entry (m:=m)) := by
  have := locallyFinite (PureAtlas.structureMap (points m))
  intro x
  obtain ⟨j,e⟩ := closed_points (origin x)
  exact ⟨j,origin_injective e⟩

variable (b:Fin m→Point X)

theorem image : DelignePairs.mark (scheme b)=range b := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨j,rfl⟩ := entries u
    exact ⟨j,(atPoint b j).symm⟩
  rintro ⟨j,rfl⟩
  exact ⟨entry j,atPoint b j⟩

theorem origin_value (j:Fin m) : (scheme b).left (origin (entry j))=origin (b j) := congrArg origin (atPoint b j)

variable [LocallyOfFiniteType X.hom]
theorem stalks : SurjectiveOnStalks (scheme b).left := by
  have : SurjectiveOnStalks (flat b) := by
    apply IsZariskiLocalAtSource.of_openCover (sigmaOpenCover (terms m))
    intro j
    change Fin m at j
    change SurjectiveOnStalks (Sigma.ι (terms m) j ≫ Sigma.desc (fun j => (b j).left))
    rw [Sigma.ι_comp_desc];infer_instance
  exact inferInstanceAs (SurjectiveOnStalks (inv (identify m) ≫ flat b))

theorem closed : IsClosedMap (scheme b).left := by
  intro U _
  let V := {j:Fin m | origin (entry j)∈U}
  have t : (scheme b).left '' U = ⋃j:V,{origin (b j)} := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨j,rfl⟩ := closed_points u
      exact mem_iUnion.mpr ⟨⟨j,hu⟩,origin_value b j⟩
    intro q
    obtain ⟨j,e⟩ := mem_iUnion.mp q
    exact ⟨origin (entry j.val),j.prop,(origin_value b j.val).trans e.symm⟩
  rw [t]
  exact isClosed_iUnion_of_finite fun j => origin_closed (b j)

theorem immersion (v:Injective b) : IsClosedImmersion (scheme b).left := by
  have := stalks b
  refine ⟨.of_continuous_injective_isClosedMap (scheme b).left.continuous ?_ (closed b)⟩
  intro x y e
  obtain ⟨j,rfl⟩ := closed_points x
  obtain ⟨l,rfl⟩ := closed_points y
  rw [origin_value,origin_value] at e
  rw [v (origin_injective e)]

end SharpPeriods.DeligneMarked


end

/-! ## Intrinsic point sets and functoriality of the reduced marking -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Schemes
open DeligneTerms DeligneExamples
open scoped Schemes
variable {X Y : Space} {m n : ℕ}

abbrev Mark (X:Space) := Set (DeligneCech.points X)

structure Presentation (M:Mark X) where
  n : ℕ
  i : points n ⟶ X
  [closed : IsClosedImmersion i.left]
  real : DelignePairs.mark i=M
attribute [instance] Presentation.closed

variable {M:Mark X} {N:Mark Y}
theorem presents [LocallyOfFiniteType X.hom] (t:M.Finite) : Nonempty (Presentation M) := by
  let _ := t.fintype
  let b : Fin (Fintype.card M) → Point X := fun j => ((Fintype.equivFin M).symm j).val
  have := immersion b (Subtype.val_injective.comp (Fintype.equivFin M).symm.injective)
  refine ⟨⟨_,scheme b,(image b).trans ?_⟩⟩
  exact (Set.range_comp ..).trans (by rw [Equiv.range_eq_univ,Set.image_univ,Subtype.range_val])

theorem unique {i j:points m⟶X} (e:∀x,along i x=along j x) : i=j := ext fun v => e (entry v)
theorem lift (P:Presentation M) (Q:Presentation N) (f:Y⟶X) (s:MapsTo (along f) N M) :
    ∃!g:points Q.n⟶points P.n,g ≫ P.i=Q.i ≫ f := by
  have b (j:Fin Q.n) : ∃x:Point (points P.n),x ≫ P.i=(entry j ≫ Q.i) ≫ f :=
    P.real.superset (s (Q.real.subset (mem_range_self (entry j))))
  choose x hx using b
  have e : scheme x ≫ P.i=Q.i ≫ f := ext (fun j => by rw [←Category.assoc,←Category.assoc,atPoint,hx])
  refine ⟨scheme x,e,fun z h => Over.OverMorphism.ext ?_⟩
  exact (cancel_mono P.i.left).mp (congrArg Over.Hom.left (h.trans e.symm))

def arrow (f:Y⟶X) (s:MapsTo (along f) N M) : Cycles.Transport.pair N⟶Cycles.Transport.pair M :=
  DeligneExcision.move (continuousMap f) s

theorem identity (M:Mark X) (s:MapsTo (along (𝟙 X)) M M) : arrow (𝟙 X) s=𝟙 _ := by
  apply Cycles.Transport.pair_ext
  ext x
  exact Category.comp_id (show Point X from x)

end SharpPeriods.DeligneMarked


end

/-! ## The canonical relative mixed Hodge structure for finite markings -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Schemes
open DeligneTerms DeligneExamples
open scoped Schemes
variable {X Y : Space} {m n : ℕ}

variable [Pure X] [Pure Y] {M:Mark X} {N:Mark Y} (P:Presentation M) (Q:Presentation N)
def Presentation.mixed (k:ℕ) : DeligneCanonical.Mixed M k :=
  P.real ▸ DelignePairs.mixed P.i k
theorem Presentation.weights (k:ℕ) : (P.mixed k).W=DelignePairWeights.W M k := by
  rcases P with ⟨n,i,c,rfl⟩
  exact DelignePairWeights.computes i k

theorem Presentation.natural (f:Y⟶X) (s:MapsTo (along f) N M) (k:ℕ) :
    (P.mixed k).Maps (Q.mixed k) (RelativeBetti.pull k (arrow f s)) := by
  obtain ⟨g,h,_⟩ := lift P Q f s
  rcases P with ⟨n,i,c,rfl⟩
  rcases Q with ⟨m,j,d,rfl⟩
  exact DelignePairs.natural i j f g h k

theorem Presentation.independent (R:Presentation M) (k:ℕ) : P.mixed k=R.mixed k := by
  have e : MapsTo (along (𝟙 X)) M M := fun x hx => (Category.comp_id x).symm ▸ hx
  have s := P.natural R (𝟙 X) e k
  rw [identity] at s
  have d : RelativeBetti.pull k (𝟙 (Cycles.Transport.pair M))=LinearMap.id := by
    unfold RelativeBetti.pull
    rw [CategoryTheory.Functor.map_id];rfl
  rw [d] at s
  exact DeligneGeometry.Mixed.independent s.weight s.hodge

def present (v:M.Finite) : Presentation M :=
  letI := locallyFinite (PureAtlas.structureMap X)
  (presents v).some
abbrev mixed (v:M.Finite) (k:ℕ) := (present v).mixed k

theorem determines (v:M.Finite) (k:ℕ) :
    ∃!s:DeligneCanonical.Mixed M k,∀P:Presentation M,s=P.mixed k :=
  ⟨mixed v k,fun P => (present v).independent P k,fun _ h => h (present v)⟩
theorem natural (a:M.Finite) (b:N.Finite) (f:Y⟶X) (s:MapsTo (along f) N M) (k:ℕ) :
    (mixed a k).Maps (mixed b k) (RelativeBetti.pull k (arrow f s)) :=
  (present a).natural (present b) f s k

end SharpPeriods.DeligneMarked


end

/-! ## Resolved finite marked pairs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Schemes
open DeligneTerms DeligneExamples
open scoped Schemes
variable {X Y : Space} {m n : ℕ}

structure Claims : Prop where
  presentation : ∀{X:Space} [LocallyOfFiniteType X.hom] {M:Mark X},M.Finite → Nonempty (Presentation M)
  intrinsic : ∀{X:Space} [Pure X] {M:Mark X},M.Finite → ∀k,
    ∃!s:DeligneCanonical.Mixed M k,∀P:Presentation M,s=P.mixed k
  weights : ∀{X:Space} [Pure X] {M:Mark X} (a:M.Finite) (k:ℕ),
    (mixed a k).W=DelignePairWeights.W M k
  natural : ∀{X Y:Space} [Pure X] [Pure Y] {M:Mark X} {N:Mark Y}
    (a:M.Finite) (b:N.Finite) (f:Y⟶X) (s:MapsTo (along f) N M) (k:ℕ),
    (mixed a k).Maps (mixed b k) (RelativeBetti.pull k (arrow f s))

theorem verified : Claims := ⟨fun t => presents t,fun e => determines e,fun a => (present a).weights,@natural⟩

end SharpPeriods.DeligneMarked
