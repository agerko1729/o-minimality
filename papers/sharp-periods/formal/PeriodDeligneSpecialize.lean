module

public import PeriodDeligneCountable
public import PeriodPureForms
public import PeriodAlgebraicBundleCut

@[expose] public section

/-! # Filtrations on cohomology specified by vanishing of slots in a representative -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSpecialize
open AlgebraicBundleLine AlgebraicBundleDiagram AlgebraicBundleBase DeligneCountable DeligneLift
attribute [local instance] AlgebraicBundleRelative.scalar AlgebraicBundleCut.terms
variable {K L:Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    {G:Diagram.Shape} (S:Rings K G) {T:Rings L G} {p:K→ₐ[ℂ]L}

abbrev Mask (G:Diagram.Shape) := G.Node→ℕ→Prop
variable (h:Mask G)
def active : Submodule K (Rows S) where
  carrier := {z|∀i n,h i n → z i n=0}
  zero_mem' _ _ _ := rfl
  add_mem' a b i n t := by rw [Pi.add_apply,Pi.add_apply,a i n t,b i n t,add_zero]
  smul_mem' c v a i n t := by rw [Pi.smul_apply,Pi.smul_apply,a i n t,smul_zero]
def keep : Submodule ℂ S.rel.E where
  carrier := active S h
  zero_mem' _ _ _ := rfl
  add_mem' := (active S h).add_mem
  smul_mem' c v a i n t := by rw [Pi.smul_apply,Pi.smul_apply,a i n t,smul_zero]
def classes (k:ℕ) : Submodule ℂ (S.H k) :=
  ((keep S h).comap S.rel.Z.subtype).map ((S.grade.at' k).comp S.rel.cls)

abbrev low (G:Diagram.Shape) (t:ℤ) : Mask G := fun _ n => n<t
theorem forms (t:ℤ) (k:ℕ) : classes S (low G t) k=PureForms.F S k t := rfl

variable {S}
theorem passage (v:Morphism p S T) (k:ℕ) (z:S.rel.Z) :
    v.coho k (S.grade.at' k (S.rel.cls z))=T.grade.at' k (T.rel.cls (v.rel.z z)) := by
  apply Subtype.ext
  change v.rel.h (S.grade.mark k (S.rel.cls z))=T.grade.mark k (T.rel.cls (v.rel.z z))
  rw [←v.grade.commutes,Map.cls]

theorem forward (v:Morphism p S T) (k:ℕ) :
    (classes S h k).map (v.coho k)≤classes T h k := by
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  refine ⟨v.rel.z z,?_,(passage v k z).symm⟩
  intro i n a
  change v.pull i n (z.val i n)=0
  rw [show z.val i n=0 from hz i n a,map_zero]

theorem scales (k:ℕ) (a:K) (x:S.H k) (hx:x∈classes S h k) : restricted S k a x∈classes S h k := by
  obtain ⟨z,hz,rfl⟩ := hx
  refine ⟨(AlgebraicBundleBase.times S a).z z,?_,Subtype.ext ?_⟩
  · intro i n b
    change algebraMap K (S.R i) a • z.val i n=0
    rw [show z.val i n=0 from hz i n b,smul_zero]
  change S.grade.mark k (S.rel.cls ((AlgebraicBundleBase.times S a).z z))=
      action S a (S.grade.mark k (S.rel.cls z))
  rw [←mark,←Map.cls]
  rfl

end SharpPeriods.DeligneSpecialize


end

/-! ## The differential on supported forms and specialization of its kernel -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSpecialize
open AlgebraicBundleLine AlgebraicBundleDiagram AlgebraicBundleBase DeligneCountable DeligneLift
attribute [local instance] AlgebraicBundleRelative.scalar AlgebraicBundleCut.terms
variable {K L:Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    {G:Diagram.Shape} (S:Rings K G) {T:Rings L G} {p:K→ₐ[ℂ]L}

def select (h:Mask G) : Module.End K (Rows S) where
  toFun z i n := if h i n then 0 else z i n
  map_add' x y := by funext i n;by_cases t:h i n <;> simp [t]
  map_smul' c x := by funext i n;by_cases t:h i n <;> simp [t]

theorem selected (h:Mask G) (x:Rows S) : select S h x∈active S h := fun _ _ e => ite_eq_left e
theorem fixes (h:Mask G) (x:Rows S) (a:x∈active S h) : select S h x=x := by
  funext i n
  change (if h i n then 0 else x i n)=x i n
  split
  · exact (a i n ‹_›).symm
  rfl
abbrev arrow (h:Mask G) := (d S).comp (select S h)

variable {S} (v:Morphism p S T)
def Exact := ∀i,DeligneTensor.Exact (v.lift i)
theorem exact_tensor [Algebra K L] [IsScalarTower ℂ K L] (h:Surjective (algebraMap K L)) :
    Exact (incl L S) := fun i => DeligneTensor.tensor K L (S.R i) h

variable (e:Exact v) (h:Mask G)
include e in
theorem surj (y:Rows T) (hy:y∈active T h) : ∃z:active S h,v.rel.f z.val=y := by
  have r (i:G.Node) (n:ℕ) : ∃u,v.pull i n u=y i n ∧ (h i n → u=0) := by
    by_cases a:h i n
    · exact ⟨0,(map_zero _).trans (hy i n a).symm,fun _ => rfl⟩
    obtain ⟨u,hu⟩ := (e i).surj n (y i n)
    exact ⟨u,hu,fun b => (a b).elim⟩
  choose u a b using r
  exact ⟨⟨u,b⟩,funext fun i => funext (a i)⟩

include e in
theorem kernel [∀i,Algebra.Smooth K (S.R i)] (z:Rows S) :
    v.rel.f z=0 ↔ z∈multiples (RingHom.ker p) (Rows S) := by
  constructor
  · intro g
    exact component S _ _ (fun i n => ((e i).kernel _).mp (congrFun (congrFun g i) n))
  intro q
  refine Submodule.smul_induction_on q ?_ (fun _ _ a b => by rw [map_add,a,b];exact add_zero (0:T.rel.E))
  intro a ha u _
  rw [←DeligneCountable.times]
  change v.rel.f ((AlgebraicBundleBase.times S a).f u)=0
  rw [v.scale a u,show p a=0 from ha]
  exact DFunLike.congr_fun (map_zero (act T)) _

include e in
theorem lift [∀i,Algebra.Smooth K (S.R i)] (a:Lifts (M:=Rows S) (N:=Rows S) (arrow S h) (RingHom.ker p))
    (z:T.rel.Z) (hz:z.val∈keep T h) : ∃(c:K) (w:S.rel.Z),
    p c≠0 ∧ w.val∈keep S h ∧ v.rel.z w=(AlgebraicBundleBase.times T (p c)).z z := by
  obtain ⟨x,hx⟩ := surj v e h z.val hz
  have q : arrow S h x.val∈multiples (RingHom.ker p) (Rows S) := by
    apply (kernel v e _).mp
    rw [arrow,LinearMap.comp_apply,fixes S h _ x.prop]
    change v.rel.f (S.rel.d x.val)=0
    rw [←v.rel.chain,hx];exact z.prop
  obtain ⟨c,y,hc,hy,d⟩ := a x.val q
  have u := (kernel v e _).mpr (DeligneTensor.carries (select S h) _ d)
  refine ⟨c,⟨select S h y,hy⟩,hc,selected S h y,Subtype.ext ?_⟩
  change v.rel.f (select S h (c • x.val-y))=0 at u
  rw [map_sub (select S h),map_smul (select S h),fixes S h _ x.prop] at u
  have w : v.rel.f (c • x.val)=v.rel.f (select S h y) := sub_eq_zero.mp ((map_sub v.rel.f (c • x.val) (select S h y)).symm.trans u)
  rw [←DeligneCountable.times] at w
  change v.rel.f (select S h y)=(AlgebraicBundleBase.times T (p c)).f z.val
  rw [←hx,←v.scale c x.val]
  exact w.symm

end SharpPeriods.DeligneSpecialize


end

/-! ## Every support filtration specializes at one very general point -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSpecialize
open AlgebraicBundleLine AlgebraicBundleDiagram AlgebraicBundleBase DeligneCountable DeligneLift
attribute [local instance] AlgebraicBundleRelative.scalar AlgebraicBundleCut.terms
variable {K L:Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    {G:Diagram.Shape} (S:Rings K G) {T:Rings L G} {p:K→ₐ[ℂ]L}

theorem scalar (c:ℂ) (z:S.rel.Z) : (AlgebraicBundleBase.times S (algebraMap ℂ K c)).z z=c • z := by
  apply Subtype.ext
  funext i n
  change algebraMap K (S.R i) (algebraMap ℂ K c) • z.val i n=c • z.val i n
  rw [←IsScalarTower.algebraMap_apply ℂ K,IsScalarTower.algebraMap_smul]

abbrev lifting (x:K→ₐ[ℂ]ℂ) (h:Mask G) := Lifts (M:=Rows S) (N:=Rows S) (arrow S h) (RingHom.ker x)
variable [∀i,Algebra.Smooth K (S.R i)]
theorem specializes {x:K→ₐ[ℂ]ℂ} {U:Rings ℂ G} (v:Morphism x S U) (h:Mask G)
    (e:Exact v) (u:lifting S x h) (k:ℕ) : (classes S h k).map (v.coho k)=classes U h k := by
  refine le_antisymm (forward h v k) ?_
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨c,w,hc,hw,eqn⟩ := lift v e h u z hz
  let y := S.grade.at' k (S.rel.cls w)
  have g : (AlgebraicBundleBase.times U (x c)).z z = x c • z :=
    scalar U (x c) z
  refine ⟨(x c)⁻¹ • y,(classes S h k).smul_mem _ ⟨w,hw,rfl⟩,?_⟩
  rw [map_smul,show y=S.grade.at' k (S.rel.cls w) from rfl,passage,eqn,g,
    map_smul,map_smul,inv_smul_smul₀ hc]
  rfl

variable [Algebra.FiniteType ℂ K] [IsDomain K] {ι:Type} [Countable ι] (h:ι→Mask G)
    (t:Set K) (ht:t.Countable) (ha:0∉t)
include ht ha
theorem point : ∃x:K→ₐ[ℂ]ℂ,(∀z∈t,x z≠0) ∧ ∀i,lifting S x (h i) := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  exact DeligneLift.common ℂ (fun _ => Rows S) (fun _ => Rows S)
    (fun i => arrow S (h i)) (fun _ => rows S) t ht ha

theorem common : ∃x:K→ₐ[ℂ]ℂ,(∀z∈t,x z≠0) ∧ ∀{U:Rings ℂ G} (v:Morphism x S U),
    Exact v → ∀i k,(classes S (h i) k).map (v.coho k)=classes U (h i) k := by
  obtain ⟨x,hx,e⟩ := point S h t ht ha
  exact ⟨x,hx,fun v u i k => specializes S v _ u (e i) k⟩

end SharpPeriods.DeligneSpecialize


end

/-! ## Specialization criterion for support filtrations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSpecialize
open AlgebraicBundleLine AlgebraicBundleDiagram AlgebraicBundleBase DeligneCountable DeligneLift
attribute [local instance] AlgebraicBundleRelative.scalar AlgebraicBundleCut.terms
variable {K L:Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    {G:Diagram.Shape} (S:Rings K G) {T:Rings L G} {p:K→ₐ[ℂ]L}

structure Claims : Prop where
  simultaneous : ∀{K:Type} [CommRing K] [Algebra ℂ K] {G:Diagram.Shape} (S:Rings K G)
    [∀i,Algebra.Smooth K (S.R i)] [Algebra.FiniteType ℂ K] [IsDomain K] {ι:Type} [Countable ι]
    (h:ι→Mask G) (t:Set K),t.Countable → 0∉t →
    ∃x:K→ₐ[ℂ]ℂ,(∀z∈t,x z≠0) ∧ ∀{U:Rings ℂ G} (v:Morphism x S U),
      Exact v → ∀i k,(classes S (h i) k).map (v.coho k)=classes U (h i) k
  tensor : ∀{K L:Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    {G:Diagram.Shape} {S:Rings K G} [Algebra K L] [IsScalarTower ℂ K L],
    Surjective (algebraMap K L) → Exact (incl L S)
theorem verified : Claims := ⟨@common,@exact_tensor⟩

end SharpPeriods.DeligneSpecialize
