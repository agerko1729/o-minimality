module

public import PeriodAffineRings.AffineMaps
public import PeriodHartshorne.Formal

@[expose] public section

/-!
# The topological diagram on complex points

No continuity assumptions are made on the input
maps. Each contravariant algebra map determines
a continuous arrow over the base by substitution.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes SharpPeriods.Volumes SharpPeriods.Stokes.Description
open scoped Classical

namespace SharpPeriods.AffineRings

variable {G : Diagram.Shape} {K : Type} [CommRing K] [Algebra ℂ K]
    (R : Hartshorne.Algebras G K) [∀ i, Algebra ℂ (R.ring i)]

structure Layout where
  base : Affine K
  space : ∀ i, Affine (R.ring i)

def layout [Algebra.FiniteType ℂ K] [∀ i, Algebra.FiniteType ℂ (R.ring i)] : Layout R :=
  ⟨affine K,fun i => affine (R.ring i)⟩

namespace Layout

variable {R} [∀ i, IsScalarTower ℂ K (R.ring i)] (E : Layout R)
    (i j : G.Node) (t : E.base.Ambient)

def projection (i : G.Node) := IsScalarTower.toAlgHom ℂ K (R.ring i)

def fiber := E.base.fiber (E.space i) (projection i) (R.ideal i) t

def pre (f : R.ring i →ₐ[K] R.ring j) := (E.space i).pre (E.space j) (f.restrictScalars ℂ)

variable {i j t}

theorem lands (f : R.ring i →ₐ[K] R.ring j) (h : R.ideal i ≤ (R.ideal j).comap f)
    {x : (E.space j).Ambient} (hx : x ∈ E.fiber j t) : E.pre i j f x ∈ E.fiber i t := by
  refine ⟨(E.space i).pre_along (E.space j) _ h hx.1,?_⟩
  have he : (f.restrictScalars ℂ).comp (projection (R := R) i) = projection j :=
    AlgHom.ext f.commutes
  change E.base.pre (E.space i) _ ((E.space i).pre (E.space j) _ x) = t
  rw [E.base.pre_comp _ _ _ _ hx.1,he]
  exact hx.2

theorem smooth (f : R.ring i →ₐ[K] R.ring j) : ContDiff ℝ 2 (E.pre i j f) :=
  (E.space i).pre_smooth _ _

def transport (f : R.ring i →ₐ[K] R.ring j) (h : R.ideal i ≤ (R.ideal j).comap f)
    (t : E.base.Ambient) : C(↥(E.fiber j t),↥(E.fiber i t)) :=
  ⟨fun x => ⟨E.pre i j f x.val,E.lands f h x.2⟩,((E.smooth f).continuous.comp continuous_subtype_val).subtype_mk _⟩

def bundle : Diagram.Bundle G E.base.Ambient where
  X i := TopCat.of (E.space i).Ambient
  locus := E.fiber
  map i j e := E.transport (R.map i j e) (R.along i j e)

abbrev coords : Diagram.Coordinates E.bundle := ⟨fun i => (E.space i).dim,fun i => Diagram.standard (E.space i).dim⟩

theorem joint {X : Type} [TopologicalSpace X] (p : X → E.base.Ambient) : E.bundle.Joint p := by
  intro i j e
  have ha : Continuous (fun x : E.bundle.space p j => x.val.1) := continuous_fst.comp continuous_subtype_val
  have hb : Continuous (fun x : E.bundle.space p j => (x.val.2 : (E.space j).Ambient)) :=
    continuous_snd.comp continuous_subtype_val
  exact (ha.prodMk ((E.smooth (R.map i j e)).continuous.comp hb)).subtype_mk _

theorem range_place (i : G.Node) (t : E.base.Ambient) : range (E.coords.place t i) = E.fiber i t :=
  Subtype.range_coe_subtype

end Layout

end SharpPeriods.AffineRings

end

/-!
## From algebraic cancellation to cancellation on points

Group composites using the maps on the coordinate
rings. Equal maps on rings induce equal maps on
points, also after pullback along a path.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles.Chains SharpPeriods.Diagram
open scoped Classical

namespace SharpPeriods.AffineRings

variable {G : Shape} {K : Type} [CommRing K] [Algebra ℂ K]
    (R : Hartshorne.Algebras G K)

def Constant := ∀ i j e, R.weight i j e = algebraMap ℂ K (G.weight i j e)

def composite {i j : G.Node} (s : G.Two i j) := (R.map s.1 j s.2.2).comp (R.map i s.1 s.2.1)

theorem from_algebra [Nontrivial K] {α : Type} (x : Free α)
    (h : Finsupp.mapRange.linearMap (Algebra.linearMap ℂ K) x = 0) : x = 0 := by
  ext i
  have he := congrArg (fun y : α →₀ K => y i) h
  change algebraMap ℂ K (x i) = 0 at he
  exact (algebraMap ℂ K).injective (he.trans (map_zero _).symm)

theorem grouped [Nontrivial K] (hw : Constant R) (hc : R.Cancel) (i j : G.Node) :
    Grouped (composite R (i := i) (j := j)) G.coefficient := by
  apply (grouping _ _).mp
  apply from_algebra (K := K)
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type,map_sum,Shape.coefficient,composite]
  rw [← hc i j]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  rw [hw i t f,hw t j e,← map_mul,mul_comm (G.weight t j e),atom,Finsupp.smul_single_one]
  ext u
  simp [Finsupp.single_apply]

theorem cancel [Nontrivial K] (hw : Constant R) (hc : R.Cancel) (D : Diagram.System G)
    (he : ∀ i j (s t : G.Two i j), composite R s = composite R t → D.run s = D.run t) : D.Cancel := by
  refine D.grouped.mpr fun i j => ?_
  obtain ⟨n,g,hg,hs⟩ := grouped R hw hc i j
  exact ⟨n,g,fun a b h => he i j _ _ (hg _ _ h),hs⟩

namespace Layout

variable {R} [∀ i, Algebra ℂ (R.ring i)] [∀ i, IsScalarTower ℂ K (R.ring i)] (E : Layout R)
    {i j : G.Node} (s : G.Two i j)

theorem arrow_comp {q : E.base.Ambient} {x : (E.space j).Ambient} (hx : x ∈ E.fiber j q) :
    E.pre i s.1 (R.map i s.1 s.2.1) (E.pre s.1 j (R.map s.1 j s.2.2) x) =
      E.pre i j (composite R s) x :=
  (E.space i).pre_comp _ _ _ _ hx.1

variable [Nontrivial K] (hw : Constant R) (hc : R.Cancel)

include hw hc in
theorem fiber_cancel (q : E.base.Ambient) : (E.bundle.fiber q).Cancel := by
  refine cancel R hw hc _ fun _ _ x y h => ContinuousMap.ext fun p => ?_
  apply Subtype.ext
  exact (E.arrow_comp x p.2).trans (h ▸ (E.arrow_comp y p.2).symm)

include hw hc in
theorem pull_cancel {X : Type} [TopologicalSpace X] (q : X → E.base.Ambient) :
    (E.bundle.pull q (E.joint q)).Cancel := by
  refine cancel R hw hc _ fun _ _ x y h => ContinuousMap.ext fun p => ?_
  apply Subtype.ext
  refine Prod.ext rfl ?_
  exact (E.arrow_comp x p.2).trans (h ▸ (E.arrow_comp y p.2).symm)

end Layout

end SharpPeriods.AffineRings

end

/-!
## Semialgebraic geometry of an affine diagram

The finite sign descriptions follow from a finite
generating set of each ideal in a polynomial ring.
The maps are described by polynomial substitution.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes SharpPeriods.Volumes SharpPeriods.Stokes.Description
open scoped Classical

namespace SharpPeriods.AffineRings.Layout

variable {G : Diagram.Shape} {K : Type} [CommRing K] [Algebra ℂ K]
    {R : Hartshorne.Algebras G K} [∀ i, Algebra ℂ (R.ring i)] [∀ i, IsScalarTower ℂ K (R.ring i)]
    (E : Layout R) (i j : G.Node) (e : G.Edge i j)

theorem incidence :
    Described (· ∈ (E.coords.frame i).incidence (E.bundle.locus i)) := by
  refine (E.base.fiber_described (E.space i) (projection i) (R.ideal i)).of_iff fun z => ?_
  change suffix z ∈ E.fiber i (initial z) ↔ suffix z ∈ id '' E.fiber i (initial z)
  rw [image_id]

theorem arrow_graph : Described (· ∈ E.coords.arrows i j e) := by
  let a := E.base.dim
  let m := (E.space j).dim
  let n := (E.space i).dim
  have hu := (Copy.left m n).comp (Copy.right a (m+n))
  have hv := (Copy.right m n).comp (Copy.right a (m+n))
  have hq := (Copy.left a (m+n)).append hu
  have ht := (E.base.fiber_described (E.space j) (projection j) (R.ideal j)).pull (Tuple.copy hq)
  have hp := ((E.space i).pre_poly (E.space j) ((R.map i j e).restrictScalars ℂ)).pre hu
  refine (ht.both (hp.eqv (Tuple.copy hv))).of_iff fun z => ?_
  simp only [initial_append,suffix_append]
  change (initial (suffix z) ∈ E.fiber j (initial z) ∧
    E.pre i j (R.map i j e) (initial (suffix z)) = suffix (suffix z)) ↔
    ∃ x : ↥(E.fiber j (initial z)), x.val = initial (suffix z) ∧
      E.pre i j (R.map i j e) x.val = suffix (suffix z)
  exact ⟨fun h => ⟨⟨_,h.1⟩,rfl,h.2⟩,fun ⟨x,hx,he⟩ => hx ▸ And.intro x.2 he⟩

structure Adequate (k N : ℕ) : Prop where
  small : E.coords.Small k N
  loci : ∀ i, Signs ((E.coords.frame i).incidence (E.bundle.locus i)) N
  maps : E.coords.Maps univ N

theorem adequate (k : ℕ) : ∃ N, E.Adequate k N := by
  obtain ⟨b,hb⟩ := Finite.exists_le fun i => E.base.dim + (E.space i).dim
  obtain ⟨c,hc⟩ := Finite.exists_le fun z : G.Node × G.Node => G.edges z.1 z.2
  choose x hx using E.incidence
  choose y hy using E.arrow_graph
  obtain ⟨d,hd⟩ := Finite.exists_le x
  obtain ⟨l,hl⟩ := Finite.exists_le fun z : Σ i j, G.Edge i j => y z.1 z.2.1 z.2.2
  let N := E.base.dim+k+G.count+b+c+d+l
  refine ⟨N,⟨fun i => (hb i).trans (by omega),by omega,by omega,by omega,
    fun i j => (hc (i,j)).trans (by omega)⟩,fun i => (hx i).mono ((hd i).trans (by omega)),?_⟩
  exact fun i j e => ⟨_,(hy i j e).mono ((hl ⟨i,j,e⟩).trans (by omega)),fun _ _ _ => Iff.rfl⟩

def size (k : ℕ) := (E.adequate k).choose

def geometry [Nontrivial K] (hw : Constant R) (hc : R.Cancel) (k : ℕ) :
    Diagram.Geometry E.bundle k (E.size k) where
  coords := E.coords
  small := (E.adequate k).choose_spec.small
  valid := univ
  guard := ⟨∅,fun _ _ _ => Iff.rfl,by simp,by simp⟩
  locus := (E.adequate k).choose_spec.loci
  maps := (E.adequate k).choose_spec.maps
  cancel t _ := E.fiber_cancel hw hc t

end SharpPeriods.AffineRings.Layout