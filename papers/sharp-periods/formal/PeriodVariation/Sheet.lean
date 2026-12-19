module

public import PeriodAffineRings.AffineClass

@[expose] public section

/-! # Viewing the preimage of a base subset as a single diagram -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set SharpPeriods.Boxes SharpPeriods.Volumes SharpPeriods.Stokes.Description
open SharpPeriods.AffineRings
open scoped Classical
namespace SharpPeriods.Variation.Sheet

variable {G : Diagram.Shape} {K : Type} [CommRing K] [Algebra ℂ K]
    {R : Hartshorne.Algebras G K} [∀ i, Algebra ℂ (R.ring i)] [∀ i, IsScalarTower ℂ K (R.ring i)]
    (E : Layout R) (U : Set E.base.Ambient) (i j : G.Node)

def param := E.base.pre (E.space i) (Layout.projection i)

def locus : Set (E.space i).Ambient := {x | x ∈ (E.space i).locus (R.ideal i) ∧ param E i x ∈ U}

theorem at_param {x : (E.space i).Ambient} (h : x ∈ locus E U i) : x ∈ E.fiber i (param E i x) := ⟨h.1,rfl⟩

theorem inside {t : E.base.Ambient} (h : t ∈ U) : E.fiber i t ⊆ locus E U i :=
  fun _ hx => ⟨hx.1,(congrArg (· ∈ U) hx.2).mpr h⟩

def bundle : Diagram.Bundle G E.base.Ambient where
  X i := TopCat.of (E.space i).Ambient
  locus i _ := locus E U i
  map i j e _ := ⟨fun x => ⟨E.pre i j (R.map i j e) x.val,
    inside E U i x.2.2 (E.lands _ (R.along i j e) (at_param E U j x.2))⟩,
      ((E.smooth _).continuous.comp continuous_subtype_val).subtype_mk _⟩

abbrev coords : Diagram.Coordinates (bundle E U) := ⟨fun i => (E.space i).dim,fun i => Diagram.standard (E.space i).dim⟩

theorem range_place (u : E.base.Ambient) : range ((coords E U).place u i) = locus E U i := Subtype.range_coe_subtype

def enter {t : E.base.Ambient} (h : t ∈ U) : (E.bundle.fiber t).Morphism ((bundle E U).fiber 0) where
  map i := ⟨fun x => ⟨x.val,inside E U i h x.2⟩,continuous_subtype_val.subtype_mk _⟩
  comm _ _ _ := rfl

abbrev along := E.joint (Subtype.val : U → E.base.Ambient)

def forget : (E.bundle.pull _ (along E U)).Morphism ((bundle E U).fiber 0) where
  map i := ⟨fun x => ⟨x.val.2,inside E U i x.val.1.2 x.2⟩,(continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
  comm _ _ _ := rfl

theorem compose {t : E.base.Ambient} (h : t ∈ U) :
    (forget E U).comp (E.bundle.includeAt _ (along E U) ⟨t,h⟩ rfl) = enter E U h := rfl

theorem travels {s t : E.base.Ambient} {k : ℕ} {γ : Path s t} (hs : s ∈ U) (ht : t ∈ U) (hγ : ∀ a, γ a ∈ U)
    {x : (E.bundle.fiber s).H k} {y : (E.bundle.fiber t).H k} (h : E.bundle.Travels γ k x y) :
    (enter E U hs).classes k x = (enter E U ht).classes k y := by
  rw [← compose,← compose,Diagram.System.Morphism.classes_comp,Diagram.System.Morphism.classes_comp]
  exact congrArg ((forget E U).classes k) (Diagram.Bundle.Travels.project E.bundle γ k (along E U) hs ht hγ h)

theorem cancellation [Nontrivial K] (hw : Constant R) (hc : R.Cancel) (t : E.base.Ambient) :
    ((bundle E U).fiber t).Cancel := by
  refine AffineRings.cancel R hw hc _ fun _ _ x y h => ContinuousMap.ext fun p => ?_
  apply Subtype.ext
  have he := at_param E U _ p.2
  exact (E.arrow_comp x he).trans (h ▸ (E.arrow_comp y he).symm)

end SharpPeriods.Variation.Sheet


end

/-! # Semialgebraic geometry of the diagram over a base subset -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set SharpPeriods.Boxes SharpPeriods.Volumes SharpPeriods.Stokes.Description
open SharpPeriods.AffineRings
open scoped Classical
namespace SharpPeriods.Variation.Sheet

variable {G : Diagram.Shape} {K : Type} [CommRing K] [Algebra ℂ K]
    {R : Hartshorne.Algebras G K} [∀ i, Algebra ℂ (R.ring i)] [∀ i, IsScalarTower ℂ K (R.ring i)]
    (E : Layout R) (U : Set E.base.Ambient) (hU : Described (· ∈ U)) (i j : G.Node) (e : G.Edge i j)

include hU in
theorem described : Described (· ∈ locus E U i) :=
  ((E.space i).described _).both (hU.pull (E.base.pre_poly _ (Layout.projection i)))

include hU in
theorem incidence : Described (· ∈ ((coords E U).frame i).incidence ((bundle E U).locus i)) := by
  refine ((described E U hU i).pull (Tuple.copy (Copy.right ..))).of_iff fun z => ?_
  change suffix z ∈ locus E U i ↔ suffix z ∈ id '' locus E U i
  rw [image_id]

include hU in
theorem arrow_graph : Described (· ∈ (coords E U).arrows i j e) := by
  let a := E.base.dim
  let m := (E.space j).dim
  let n := (E.space i).dim
  let hu := (Copy.left m n).comp (Copy.right a (m+n))
  let hv := (Copy.right m n).comp (Copy.right a (m+n))
  have ht := (described E U hU j).pull (Tuple.copy hu)
  have hp := ((E.space i).pre_poly (E.space j) ((R.map i j e).restrictScalars ℂ)).pre hu
  refine (ht.both (hp.eqv (Tuple.copy hv))).of_iff fun z => ?_
  change (initial (suffix z) ∈ locus E U j ∧
    E.pre i j (R.map i j e) (initial (suffix z)) = suffix (suffix z)) ↔
    ∃ x : ↥(locus E U j), x.val = initial (suffix z) ∧ E.pre i j (R.map i j e) x.val = suffix (suffix z)
  exact ⟨fun h => ⟨⟨_,h.1⟩,rfl,h.2⟩,fun ⟨x,hx,he⟩ => hx ▸ And.intro x.2 he⟩

structure Adequate (k N : ℕ) : Prop where
  small : (coords E U).Small k N
  loci : ∀ i, Signs (((coords E U).frame i).incidence ((bundle E U).locus i)) N
  maps : (coords E U).Maps univ N

include hU in
theorem adequate (k : ℕ) : ∃ N, Adequate E U k N := by
  obtain ⟨b,hb⟩ := Finite.exists_le fun i => E.base.dim + (E.space i).dim
  obtain ⟨c,hc⟩ := Finite.exists_le fun z : G.Node × G.Node => G.edges z.1 z.2
  choose x hx using incidence E U hU
  choose y hy using arrow_graph E U hU
  obtain ⟨d,hd⟩ := Finite.exists_le x
  obtain ⟨l,hl⟩ := Finite.exists_le fun z : Σ i j, G.Edge i j => y z.1 z.2.1 z.2.2
  let N := E.base.dim+k+G.count+b+c+d+l
  refine ⟨N,⟨fun i => (hb i).trans (by omega),by omega,by omega,by omega,
    fun i j => (hc (i,j)).trans (by omega)⟩,fun i => (hx i).mono ((hd i).trans (by omega)),?_⟩
  exact fun i j e => ⟨_,(hy i j e).mono ((hl ⟨i,j,e⟩).trans (by omega)),fun _ _ _ => Iff.rfl⟩

def size (k : ℕ) := (adequate E U hU k).choose

def geometry [Nontrivial K] (hw : Constant R) (hc : R.Cancel) (k : ℕ) :
    Diagram.Geometry (bundle E U) k (size E U hU k) where
  coords := (coords E U)
  small := (adequate E U hU k).choose_spec.small
  valid := univ
  guard := ⟨∅,fun _ _ _ => Iff.rfl,by simp,by simp⟩
  locus := (adequate E U hU k).choose_spec.loci
  maps := (adequate E U hU k).choose_spec.maps
  cancel t _ := cancellation E U hw hc t

end SharpPeriods.Variation.Sheet
