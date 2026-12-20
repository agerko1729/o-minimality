module

public import PeriodDeligneGrid
public import PeriodPureActions
public import PeriodPureTransfer

@[expose] public section

/-! # Ordinary Čech descent in a resolving diagram -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCech
open CategoryTheory AlgebraicGeometry AlgebraicBundleDiagram AlgebraicBundleCech
open Cycles.Chains Cech
variable {m : ℕ} {X : TopCat.{0}} {U : Cech.Cover X m} {A : Set X}
  {D : Diagram.System (Cech.shape m)} (T : U.Atlas A D)

theorem singles {M:Type} [AddCommMonoid M] (f : Index m → M)
    (h : ∀i,level i≠0 → f i=0) : ∑i,f i=∑k:Fin m,f (single k) := by
  let t : Finset (Index m) := Finset.univ.image single
  rw [←Finset.sum_image (f:=f) (s:=Finset.univ) single_injective.injOn]
  symm
  apply Finset.sum_subset (Finset.subset_univ t)
  intro i _ hi
  apply h
  intro e
  have b := level_eq i
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp (show (setAt i).card=1 by omega)
  obtain ⟨v,hv,hv'⟩ := active i
  rw [hu,Finset.mem_singleton] at hv
  obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero hv'
  exact hi (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,setAt_injective (by rw [setAt_single,hj,hv,hu])⟩)

theorem agrees (k) {x:D.Total} (hx : x∈D.grade k) :
    Hyperdescent.Pair.project D T.map k x=T.project k x :=
  singles (fun i => mapping (T.map i) k (x k i)) (fun i h => by rw [hx k i (by change k+level i≠k;omega),map_zero])

theorem resolves (k) : Hyperdescent.Pair.Resolves D A T.map k where
  cycle hx := by rw [agrees T k hx.1];exact T.augment_cycle hx
  boundary hx := by
    have hz := D.complex T.cancel k hx
    rw [agrees T k hz.1]
    exact (T.kernel_iff hz).mp hx
  kernel hx he := by rw [agrees T k hx.1] at he;exact T.kernel hx he
  onto y := by
    obtain ⟨x,hx,he⟩ := T.lifts y
    exact ⟨x,hx,by rw [agrees T k hx.1];exact he⟩

theorem linear (k) : (resolves T k).linear=AlgebraicBundleCech.augmentation T k := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨z,rfl⟩ := class_onto _ _ x
  rw [←D.identify_project,(resolves T k).linear_apply]
  change _=T.equiv k ((D.identify k).symm _)
  rw [Equiv.symm_apply_apply,T.equiv_project]
  apply Cycles.Chains.image_injective
  have g := (resolves T k).represents z
  rw [agrees T k z.prop.1] at g
  exact g.symm.trans (T.represents k z)

theorem level_one (j:Index m) (hj:level j=1) (h:0∉setAt j) :
    ∑i:Index m,∑e:(shape m).Edge i j,(shape m).weight i j e=0 := by
  refine Eq.trans (b:=∑i:Index m,coefficient i j) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact weight_sum i j
  have l : ∀i,level i≠0 → coefficient i j=0 :=
    fun i e => coefficient_zero (fun a => by have := a.order;omega)
  rw [singles _ l]
  let f (i:Index m) : ℂ := if i=j then 1 else 0
  have p : Outside f := fun i e => ite_eq_right (fun a : i=j => h (a ▸ e))
  have t (i) : matrix f i=coefficient i j := by simp [Cech.matrix,f,mul_ite]
  simpa only [total,t] using p.total_matrix

end SharpPeriods.DeligneCech


end

/-! ## Cancellation and rationality of the Čech augmentation -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCech
open CategoryTheory AlgebraicGeometry AlgebraicBundleDiagram AlgebraicBundleCech
open Cycles.Chains Cech
variable {m : ℕ} {X : TopCat.{0}} {U : Cech.Cover X m} {A : Set X}
  {D : Diagram.System (Cech.shape m)} (T : U.Atlas A D)

theorem defined (m : ℕ) : DeligneRational.Defined (Cech.shape m) := by
  intro i j e
  change Index m at i j
  obtain ⟨l,hl,he⟩ := Cech.adj e
  change ∃a:ℚ,(a:ℂ)=coefficient i j
  rw [coefficient_eq hl he]
  rcases (mul_self_eq_one_iff.mp (Cube.parity_sq (setAt i) l)) with a|a
  · exact ⟨1,by simp [a]⟩
  exact ⟨-1,by simp [a]⟩

theorem augments (T : U.Atlas ∅ D) : DeligneAugmentation.Augmented (D:=D) (X:=X) T.map := by
  intro j hj e
  change Index m at j
  obtain ⟨x⟩ := e
  have b : 0∉setAt j := by
    intro hz
    have g := (T.image j).subset (mem_range_self x) 0 hz
    exact g
  simp only [T.comm,←Finset.sum_smul,level_one j hj b,zero_smul]

end SharpPeriods.DeligneCech


end

/-! ## The Čech presentation of the complex points of a scheme pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCech
open CategoryTheory AlgebraicGeometry AlgebraicBundleDiagram AlgebraicBundleCech
open Cycles.Chains Schemes PureAtlas
open scoped AffineRings Schemes
variable {m : ℕ} {X Y : Space} {U : Cover X m} {b : Y ⟶ X} (T : Regions U b)
  {K : Type} [CommRing K] [Algebra ℂ K] (p : X ⟶ affine K)

abbrev points (X : Space) := TopCat.of (Point X)
def top (U : Cover X m) : Cech.Cover (points X) m where
  opens i := range (U.chart i).map
  isOpen i := (U.chart i).embedding.isOpen_range
  covers x := by
    obtain ⟨i,hi⟩ := U.covers (origin x)
    exact ⟨i,(U.chart i).image.symm ▸ hi⟩

theorem inside (i : Cech.Index m) (V : Set (Point X)) (x : Point X) :
    x ∈ (top U).intersection V i ↔ origin x ∈ U.sectionAt (names i) ∧ (relative i → x∈V) := by
  rw [U.mem_section]
  simp only [Cech.Cover.intersection,mem_ofPred_eq,Cech.Cover.part,mem_names,
    Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
  change ((relative i → x∈V) ∧ (∀a,a.succ∈Cech.setAt i → x∈range (U.chart a).map)) ↔ _
  simp only [Chart.image,mem_preimage]
  exact and_comm

def chart (i : Cech.Index m) : C((diagram T p).space.X i,points X) :=
  ⟨applyAt (T i).into,(T i).embedding.continuous⟩

def atlas {V : Set (Point X)} (e : range (along b)=V) : (top U).Atlas V (diagram T p).space where
  map := chart T p
  embedding i := (T i).embedding
  image i := by
    change range (applyAt (T i).into)=_
    rw [(T i).image,e]
    exact Set.ext fun x => (inside i V x).symm
  comm i j a := by
    apply ContinuousMap.ext
    intro x
    exact T.chart_comm p i j (Cech.adj a).subset ⟨x,show ⊥≤RingHom.ker x.toRingHom from bot_le⟩

theorem empty (b : Y ⟶ X) [IsEmpty Y.left] : range (along b)=∅ := by
  ext x
  exact ⟨fun ⟨y,_⟩ => isEmptyElim (origin y),fun e => e.elim⟩

variable [IsEmpty Y.left]
abbrev unmarked := atlas T p (empty b)
abbrev resolves_at (k : ℕ) := resolves (unmarked T p) k
abbrev augmented := augments (unmarked T p)

end SharpPeriods.DeligneCech


end

/-! ## Identification of absolute scheme points and the fiber over the point -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCech
open CategoryTheory AlgebraicGeometry AlgebraicBundleDiagram AlgebraicBundleCech
open Cycles.Chains Schemes PureAtlas
open scoped AffineRings Schemes
variable {m : ℕ} {X Y : Space} {U : Cover X m} {b : Y ⟶ X} (T : Regions U b)
  (p : X ⟶ affine ℂ)
open Cycles.Transport PureCech

abbrev param := specMap idPoint
variable {V: Set (Point X)} (e : range (along b)=V)

theorem locus : {x | along p x = param}=univ :=
  Set.eq_univ_of_forall (fun x : Point X => PureActions.point_unique (x ≫ p) _)

def homeo : Point (fiber p param) ≃ₜ Point X :=
  (fiberHomeo p param).trans ((Homeomorph.setCongr (locus p)).trans (Homeomorph.Set.univ _))

def iso : Schemes.actual p b param ≅ pair V :=
  ofHomeomorph (homeo p) (fun x => by
    change x∈range (along (fiberMap p param b)) ↔ along (inclusion p param) x∈V
    rw [fiber_mem,e])

abbrev forward (k : ℕ) := RelativeBetti.forward k (iso p e)
abbrev backward (k : ℕ) := RelativeBetti.backward k (iso p e)
theorem integral (k : ℕ) (x) : backward p e k x∈PureAtlas.integral p b k ↔
    x∈RelativeBetti.lattice (pair V) k :=
  RelativeBetti.lattice_iff ..

variable (E : AffineRings.Layout (T.covering p).cochains)
abbrev slot := atSlot param E.base
abbrev other := (T.realization p E univ).fiber (mem_univ (slot T p E))
def spaces := (pairIso p param b E.base).symm.trans (iso p e)

theorem simplifies (x : (bundle p E.base b).space (slot T p E)) :
    underlying (spaces T p e E).hom x=x.val :=
  congrArg Subtype.val ((slotHomeo p param b E.base).apply_symm_apply x)

abbrev emb := (PureForms.identity (diagram T p)).place
abbrev terms := (coordinates T p E idPoint).comp (emb T p)

set_option maxHeartbeats 800000 in
theorem align : (atlas T p e).Commutes (other T p E) (terms T p E) (spaces T p e E).inv := by
  intro i
  apply ContinuousMap.ext
  intro x
  let v := (other T p E).map i ((terms T p E).map i x)
  have r : v.val = chart T p i x := by
    change applyAt (T i).into _=_
    apply congrArg
    apply (E.space i).injective
    exact (E.space i).store_point ((E.space i).store_mem (I:=⊥) (f:=x) bot_le)
  have f := simplifies T p e E v
  change underlying (spaces T p e E).inv (chart T p i x)=v
  rw [← r,← f]
  exact congrArg (fun f => underlying f v) (spaces T p e E).hom_inv_id

end SharpPeriods.DeligneCech


end

/-! ## The homological comparison commutes with both augmentations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCech
open CategoryTheory AlgebraicGeometry AlgebraicBundleDiagram AlgebraicBundleCech
open Cycles.Chains Schemes PureAtlas
open scoped AffineRings Schemes
variable {m : ℕ} {X Y : Space} {U : Cover X m} {b : Y ⟶ X} (T : Regions U b)
  (p : X ⟶ affine ℂ)
open Cycles.Transport PureCech

open RelativeBetti (forward)
theorem trans {A B C:TopPair} (i:A≅B) (j:B≅C) (k) (x) :
    RelativeBetti.forward k (i.trans j) x=RelativeBetti.forward k j (RelativeBetti.forward k i x) :=
  ConcreteCategory.congr_hom ((singular k).map_comp i.hom j.hom) x

variable {V: Set (Point X)} (e : range (along b)=V)
  (E : AffineRings.Layout (T.covering p).cochains) (k : ℕ)
abbrev direct := (resolves (atlas T p e) k).linear

section
variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  {A : Set M} {B : Set N} {U : Cech.Cover M m} {W : Cech.Cover N m}
  {D F : Diagram.System (Cech.shape m)}
  (P : U.Atlas A D) (Q : W.Atlas B F) (z : D.Morphism F) (r : pair B≅pair A)

theorem natural (i : P.Commutes Q z r.inv) (x : D.Betti k) :
    RelativeBetti.forward k r (augmentation Q k (z.betti k x))=augmentation P k x := by
  obtain ⟨u,rfl⟩ := (D.identify k).surjective x
  rw [z.betti_apply]
  change RelativeBetti.forward k r (Q.equiv k ((F.identify k).symm _)) = P.equiv k ((D.identify k).symm _)
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact ((RelativeBetti.forward k r).symm_apply_eq.mp (i.natural u)).symm

theorem betti_comp {G : Diagram.Shape} {D F L : Diagram.System G}
    (u : D.Morphism F) (v : F.Morphism L) (x : D.Betti k) :
    (v.comp u).betti k x=v.betti k (u.betti k x) := by
  obtain ⟨x,rfl⟩ := (D.identify k).surjective x
  rw [Diagram.System.Morphism.betti_apply,u.betti_apply,v.betti_apply,Diagram.System.Morphism.classes_comp]
end

theorem equation (x : (diagram T p).space.Betti k) :
    RelativeBetti.forward k (spaces T p e E) (augmentation (other T p E) k ((terms T p E).betti k x))
      =direct T p e k x := by
  rw [direct,linear]
  exact natural k _ _ _ _ (align T p e E) x

theorem agrees_abs (x : (diagram T p).space.Betti k) :
    DeligneCech.forward p e k (AlgebraicBundleCech.linear T p E k idPoint ((emb T p).betti k x)) =
      direct T p e k x := by
  have a := equation T p e E k x
  let r := (pairIso p param b E.base).symm
  let u := augmentation (other T p E) k
  let f := coordinates T p E idPoint
  let g := emb T p
  have b' := trans r (iso p e) k (u ((terms T p E).betti k x))
  have c : u ((terms T p E).betti k x) = u (f.betti k (g.betti k x)) :=
    congrArg u (betti_comp k g f x)
  exact ((congrArg (DeligneCech.forward p e k) (congrArg (RelativeBetti.forward k r) c.symm)).trans b'.symm).trans a


end SharpPeriods.DeligneCech


end

/-! ## Identification on every ordinary form-filtration step -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCech
open CategoryTheory AlgebraicGeometry AlgebraicBundleDiagram AlgebraicBundleCech
open Cycles.Chains Schemes PureAtlas
open scoped AffineRings Schemes
variable {m : ℕ} {X Y : Space} {U : Cover X m} {b : Y ⟶ X} (T : Regions U b)
  (p : X ⟶ affine ℂ)
open Cycles.Transport PureCech

theorem absolute_image {G : Diagram.Shape} (S : Rings ℂ G) (E : S.Presentation) (k : ℕ) (j : ℤ) :
    PureForms.betti S E k j =
      (PureForms.F S k j).map (((PureForms.identity S).place.betti k).dualMap.comp
        (AlgebraicBundlePeriod.period S E idPoint k)) := by
  revert E
  rw [←PureCech.absolute_eq S]
  intro E
  rw [show ((PureForms.identity S.abs).place.betti k).dualMap.comp
    (AlgebraicBundlePeriod.period S.abs E idPoint k) = S.abs.pair E k from
      LinearMap.ext fun v => LinearMap.ext (PureCech.over_point S E k v)]
  rfl

variable {V: Set (Point X)} (e : range (along b)=V)
  (E : AffineRings.Layout (T.covering p).cochains) (k : ℕ)
abbrev S := diagram T p
abbrev frames := presentation (T.covering p) E
abbrev compare := DeligneRational.comparison (S T p).square (resolves (atlas T p e) k)
abbrev period := (compare T p e k).toLinearMap.comp ((S T p).graded (frames T p E) k)
abbrev step (j : ℤ) := (PureForms.F (S T p).abs k j).map (period T p e E k)
theorem reads (j : ℤ) : step T p e E k j=(PureForms.betti (S T p) (frames T p E) k j).map
    (direct T p e k).symm.dualMap.toLinearMap := by
  unfold PureForms.betti
  rw [←Submodule.map_comp]
  rfl

theorem orth (j : ℤ) : (step T p e E k j).map (backward p e k).toLinearMap=betti T p E k idPoint j := by
  have eq : ((backward p e k).toLinearMap.comp (direct T p e k).symm.dualMap.toLinearMap).comp
        ((emb T p).betti k).dualMap=(AlgebraicBundleCech.linear T p E k idPoint).symm.dualMap.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change x ((emb T p).betti k ((direct T p e k).symm (forward p e k y)))=
      x ((AlgebraicBundleCech.linear T p E k idPoint).symm y)
    apply congrArg
    apply (AlgebraicBundleCech.linear T p E k idPoint).injective
    apply (forward p e k).injective
    rw [agrees_abs,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  rw [reads,absolute_image,←Submodule.map_comp,←Submodule.map_comp,←LinearMap.comp_assoc,eq]
  rfl

end SharpPeriods.DeligneCech


end

/-! ## The intrinsic filtration on the point space of a smooth pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCech
open CategoryTheory AlgebraicGeometry AlgebraicBundleDiagram AlgebraicBundleCech
open Cycles.Chains Schemes PureAtlas
open scoped AffineRings Schemes
variable {m : ℕ} {X Y : Space} {U : Cover X m} {b : Y ⟶ X} (T : Regions U b)
  (p : X ⟶ affine ℂ)
open Cycles.Transport PureCech

variable [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    [IsSeparated p.left] [CompactSpace X.left]
    {V: Set (Point X)} (e : range (along b)=V)
    (E : AffineRings.Layout (T.covering p).cochains) (k : ℕ)

def F (j : ℤ) := (PureFibers.canonical p b k j).map (backward p e k).symm.toLinearMap
theorem actual (j : ℤ) : step T p e E k j=F p e k j := by
  rw [F,PureFibers.computes p b T E,←orth T p e E k j]
  rw [←Submodule.map_comp,LinearEquiv.symm_comp,Submodule.map_id]

omit [Smooth (b ≫ p).left] in
theorem strict : (PureForms.filtration (S T p).abs).Strict ↔ PureFibers.strict p b := by
  rw [absolute_eq]
  exact (PureFibers.strict_on p b T).symm

omit [Smooth (b ≫ p).left] [IsSeparated p.left] in
include e p in
theorem finite : Module.Finite ℤ (RelativeBetti.HZ (pair V) k) := by
  subst V
  have := Schemes.locallyFinite p
  exact RelativeBetti.IntegralChains.finite_closed b k

variable [Module.Finite ℤ (RelativeBetti.HZ (pair V) k)]
theorem polarized (w : Nonempty (PureDegeneration.Polarized (PureAtlas.full p b k) k (PureFibers.canonical p b k))) :
    Nonempty (PureDegeneration.Polarized (RelativeBetti.full (pair V) k) k (step T p e E k)) := by
  rw [show step T p e E k=F p e k from funext (actual T p e E k)]
  let g := backward p e k
  refine ⟨PureTransfer.push _ _ g.symm ?_ w.some⟩
  intro x
  rw [←integral p e,LinearEquiv.apply_symm_apply]

end SharpPeriods.DeligneCech


end

/-! ## Every affine cover computes the same filtration on unparameterized points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCech
open CategoryTheory AlgebraicGeometry AlgebraicBundleDiagram AlgebraicBundleCech
open Cycles.Chains Schemes PureAtlas
open scoped AffineRings Schemes
variable {m : ℕ} {X Y : Space} {U : Cover X m} {b : Y ⟶ X} (T : Regions U b)
  (p : X ⟶ affine ℂ)
open Cycles.Transport PureCech

structure Claims : Prop where
  resolution : ∀{m:ℕ}{X:TopCat.{0}}{U:Cech.Cover X m}{A:Set X}{D:Diagram.System (Cech.shape m)}
    (T:U.Atlas A D)(k:ℕ),Hyperdescent.Pair.Resolves D A T.map k
  augmentation : ∀{m:ℕ}{X:TopCat.{0}}{U:Cech.Cover X m}{D:Diagram.System (Cech.shape m)}
    (T:U.Atlas ∅ D),DeligneAugmentation.Augmented (D:=D) (X:=X) T.map
  lattice : ∀{X Y:Space}{b:Y⟶X}(p:X⟶affine ℂ){V:Set (Point X)}(e:range (along b)=V) k x,
    backward p e k x∈PureAtlas.integral p b k ↔ x∈RelativeBetti.lattice (pair V) k
  filtration : ∀{m:ℕ}{X Y:Space}{U:Cover X m}{b:Y⟶X}(T:Regions U b)(p:X⟶affine ℂ)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    [IsSeparated p.left] [CompactSpace X.left]
    {V:Set (Point X)}(e:range (along b)=V)(E:AffineRings.Layout (T.covering p).cochains)(k:ℕ)(j:ℤ),
    step T p e E k j=F p e k j

theorem verified : Claims := ⟨@resolves,@augments,@integral,@actual⟩

end SharpPeriods.DeligneCech
