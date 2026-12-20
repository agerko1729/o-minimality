module

public import PeriodRationalMorphism.Frame

@[expose] public section

/-!
# Definability in the affine coordinate ring
-/

namespace SharpPeriods.RationalMorphism

open Set Function Filter AlgebraicBundle RationalEtale RationalTransport

set_option autoImplicit false

noncomputable section

/-!
## Reading finitely many definable vector graphs
-/

section mBind

open scoped Classical
open SharpLN.LN
open Boxes (Leaves initial suffix initial_append suffix_append)
open Volumes (Copy)
open Stokes.Description (Tuple Described)
open AffineRings (CPoly decode encode)
open CurveComparison (number)
open RationalSections (D)
open Converse (Def)
variable {k n r : ℕ} {S : Set (RealSpace k)} {v : RealSpace k → Space r}

theorem witness {ι : Type} [Finite ι] {P : ι → RealSpace k → Prop}
    (h : ∀ i, D (P i)) : D (fun x => ∃ i, P i x) := by
  have hv := Def.all fun i => (h i).neg
  simpa only [not_forall,not_not] using D.neg hv

theorem bind {p : RealSpace n → RealSpace k} (hp : Copy p)
    (h : Def Leaves (Cycles.mapGraph S (Grid.split ∘ v))) {L : RealSpace n → Space r → Prop}
    (hl : D (fun x : RealSpace (n+(r+r)) => L (initial x) (decode (suffix x)))) :
    D (fun x => p x ∈ S ∧ L x (v (p x))) := by
  have he := Def.copy h ((hp.comp (Copy.left n (r+r))).append (Copy.right n (r+r)))
  let t := fun x y => Fin.append (p x) y ∈ Cycles.mapGraph S (Grid.split ∘ v) ∧ L x (decode y)
  have ht : D (fun x => ∃ y, t x y) := D.ex (p := t) (D.both he hl)
  refine ht.iff' fun x => ?_
  simp only [t,Cycles.mapGraph,mem_ofPred_eq,initial_append,suffix_append,comp_apply]
  constructor
  · rintro ⟨y,⟨hx,rfl⟩,hy⟩
    exact ⟨hx,by change L _ (decode (encode _)) at hy; rwa [AffineRings.decode_encode] at hy⟩
  rintro ⟨hx,hy⟩
  exact ⟨encode _,⟨hx,rfl⟩,by rwa [AffineRings.decode_encode]⟩

theorem predict {m : ℕ} {w : RealSpace k → Space m} {p : RealSpace n → RealSpace k}
    (hp : Copy p) (hv : Def Leaves (Cycles.mapGraph S (Grid.split ∘ v)))
    (hw : Def Leaves (Cycles.mapGraph S (Grid.split ∘ w))) (a : Fin m)
    {u : RealSpace n → Space r} (hu : ∀ i, CPoly (fun x => u x i)) :
    D (fun x => p x ∈ S ∧ ∑ i, u x i * v (p x) i = w (p x) a) := by
  let l := Copy.left n (r+r)
  let l' := Copy.left (n+(r+r)) (m+m)
  let b := Copy.right n (r+r)
  let b' := Copy.right (n+(r+r)) (m+m)
  have he := D.signs ((RationalSections.csummand
    (fun i => ((hu i).copy (l.comp l')).mul ((CPoly.coord i).copy (b.comp l')))
    Finset.univ).eqv ((CPoly.coord a).copy b'))
  have hg := bind (hp.comp l) hw
    (L := fun x y => ∑ i, u (initial x) i * decode (suffix x) i = y a) he
  have hf := bind hp hv (L := fun x y => p x ∈ S ∧ ∑ i, u x i * y i = w (p x) a) hg
  exact hf.iff' fun _ => ⟨And.right,fun h => ⟨h.1,h⟩⟩

end mBind

/-!
## Solving for the entries of a linear map definably
-/

section mRecover

open scoped Classical
open SharpLN.LN
open Boxes (Leaves initial suffix initial_append suffix_append)
open Volumes (Copy)
open Stokes.Description (Tuple Described)
open AffineRings (CPoly decode encode)
open CurveComparison (number)
open RationalSections (D)
open Converse (Def)
variable {k m r : ℕ} {S : Set (RealSpace k)}
    (v : Fin r → RealSpace k → Space r) (w : Fin r → RealSpace k → Space m)
    (T : RealSpace k → Matrix (Fin m) (Fin r) ℂ)

theorem recover (hs : Described (· ∈ S)) (hf : ∀ i, Def Leaves (Cycles.mapGraph S (Grid.split ∘ v i)))
    (hg : ∀ i, Def Leaves (Cycles.mapGraph S (Grid.split ∘ w i)))
    (hc : ∀ x ∈ S, ∃ E : Module.Basis (Fin r) ℂ (Space r), ∀ i, E i = v i x)
    (he : ∀ x ∈ S, ∀ i, (T x).mulVec (v i x) = w i x)
    (a : Fin m) (b : Fin r) {f : RealSpace k → ℂ} (ha : CPoly f) :
    D (fun x => x ∈ S ∧ T x a b = f x) := by
  let Q := fun x (u : Space r) => u b = f x ∧ ∀ i, x ∈ S ∧ ∑ j, u j * v i x j = w i x a
  have hQ : D (fun x => ∃ u, Q x u) := by
    apply D.complex
    let p := Copy.left k (r+r)
    let s := Copy.right k (r+r)
    exact (D.signs (((CPoly.coord b).copy s).eqv (ha.copy p))).both
      (Def.all fun i => predict p (hf i) (hg i) a (fun j => (CPoly.coord j).copy s))
  refine ((D.signs hs).both hQ).iff' fun x => and_congr_right fun hx => ?_
  constructor
  · rintro ⟨u,hu,hv⟩
    obtain ⟨E,hE⟩ := hc x hx
    let δ : Space r →ₗ[ℂ] Space r →ₗ[ℂ] ℂ := dotProductBilin ℂ ℂ (m := Fin r)
    have h : δ (T x a) = δ u := E.ext fun i => by
      rw [hE]
      exact (congrFun (he x hx i) a).trans (hv i).2.symm
    have hi := DFunLike.congr_fun h (Pi.single b 1)
    change dotProduct (T x a) (Pi.single b 1) = dotProduct u (Pi.single b 1) at hi
    simpa [hu] using hi
  intro ht
  exact ⟨T x a,ht,fun i => ⟨hx,congrFun (he x hx i) a⟩⟩

end mRecover

/-!
## Definable intertwiners on each coframed component
-/

section mBase

open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
variable (P : Patch M N) (e : Family M N)
  {F : Connection M} {G : Connection N}
open SharpLN.LN
open Boxes (Leaves initial suffix initial_append suffix_append)
open Volumes (Copy)
open Stokes.Description (Tuple Described)
open AffineRings (CPoly decode encode)
open CurveComparison (number)
open RationalSections (D)
open Converse (Def)
variable [AlgebraicGeometry.Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem component (h : Preserves F G e) (s : P.C.Pieces)
    (hf : Descent.GraphsOn (P.C.part s) (P.C.system F s).localMatrix 1)
    (hg : Descent.GraphsOn (P.D.part s) (P.D.system G s).localMatrix 1)
    (j : Index P) : D (fun x => x ∈ base P.C s ∧
      entry P e j (P.C.char s (Grid.join x)) = number (initial x)) := by
  let hb := Etale.base_test (k := 2) (P.C.part s) (P.C.part_signs s)
  obtain ⟨T⟩ := Etale.mesh hb hb
  let A := fun x : ambient P.C => matrix P e (P.C.char s (Grid.join x))
  have ha (L : T.Label) : D (fun x => x ∈ T.side L ∧ A x j.1 j.2 = number (initial x)) := by
    rcases (T.side L).eq_empty_or_nonempty with hz | ⟨x,hx⟩
    · exact (D.signs (show Described (· ∈ T.side L) from T.signs L)).iff' (by simp [hz])
    obtain ⟨a,ha⟩ := frame P.C s F T L ⟨x,hx⟩
    let E := Pi.basisFun ℂ (Fin P.C.r)
    let v := fun i => vector P.C s (W := T.side L) (fun y => a y (E i))
    let w : Fin P.C.r → ambient P.C → Space P.D.r := fun i =>
      vector P.D s (W := T.side L) (fun y => e _ (a y (E i)))
    have hv i := defined_vector P.C s (T.side_sub L) hf (T.signs L) (ha (E i))
    have hw i := defined_vector P.D s (T.side_sub L) hg (T.signs L) (h.along (ha (E i)))
    refine recover v w A (T.signs L) hv hw ?_ ?_ j.1 j.2 (RationalSections.cnumber.copy (Copy.left ..))
    · intro z hz
      let y : T.side L := ⟨z,hz⟩
      let f := (a y).trans (P.C.linear (place P.C s z) (P.C.mem ..))
      exact ⟨E.map f,fun i => (E.map_apply f i).trans (vector_eq P.C s (fun u => a u (E i)) y).symm⟩
    intro z hz i
    let y : T.side L := ⟨z,hz⟩
    have h₁ : v i z = P.C.vector _ (a y (E i)) := vector_eq P.C s _ y
    have h₂ : w i z = P.D.vector _ (e _ (a y (E i))) := vector_eq P.D s _ y
    rw [h₁,h₂]
    exact output P e _ _
  refine (witness ha).iff' fun x => ⟨?_,?_⟩
  · rintro ⟨L,hL,hv⟩; exact ⟨T.side_sub L hL,hv⟩
  rintro ⟨hx,he⟩
  obtain ⟨L,hL⟩ := mem_iUnion.mp (T.cover.subset hx)
  exact ⟨L,hL,he⟩

end mBase

/-!
## Definability in the affine coordinate ring
-/

section mGraph

open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
variable (P : Patch M N) (e : Family M N)
  {F : Connection M} {G : Connection N}
open SharpLN.LN
open Boxes (Leaves initial suffix initial_append suffix_append)
open Volumes (Copy)
open Stokes.Description (Tuple Described)
open AffineRings (CPoly decode encode)
open CurveComparison (number)
open RationalSections (D)
open Converse (Def)
abbrev storage (C : Chart M) : AffineRings.Affine C.ring := ⟨_,C.Q.morphism,C.Q.onto⟩

theorem store (C : Chart M) (x : Pt C.ring) (z : ambient C) :
    (storage C).store x = suffix z ↔ C.Q.atChar x = Grid.join z := by
  have hd : Grid.join z = decode (suffix z) := by
    have he : Fin.append (initial z) (Grid.split (decode (suffix z))) = z := by
      change Fin.append (initial z) (encode (decode (suffix z))) = z
      rw [AffineRings.encode_decode,Boxes.append_split]
    exact (congrArg Grid.join he).symm.trans (Grid.join_split ..)
  rw [hd]
  change encode (C.Q.atChar x) = suffix z ↔ C.Q.atChar x = decode (suffix z)
  constructor
  · intro h; rw [← h,AffineRings.decode_encode]
  intro h; rw [h,AffineRings.encode_decode]

variable [AlgebraicGeometry.Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
theorem defined (h : Preserves F G e)
    (hf : ∀ s, Descent.GraphsOn (P.C.part s) (P.C.system F s).localMatrix 1)
    (hg : ∀ s, Descent.GraphsOn (P.D.part s) (P.D.system G s).localMatrix 1)
    (j : Index P) : RationalSections.Defined (storage P.C) (entry P e j) := by
  refine (witness (fun s => component P e h s (hf s) (hg s) j)).iff' fun z => ⟨?_,?_⟩
  · rintro ⟨s,hs,he⟩
    exact ⟨_,(store P.C _ z).mpr (P.C.read_char s (P.C.part_sub s hs)),he⟩
  rintro ⟨x,hx,he⟩
  have hi : Grid.join z ∈ P.C.full.part := by
    rw [← (store P.C _ z).mp hx]
    exact (all_points _ _ P.C.coordinates _).mpr (P.C.Q.char_solves x)
  let s : P.C.Pieces := sheet P.C.full ⟨_,hi⟩
  have hs : Grid.join z ∈ (P.C.part s).part := by rw [P.C.part_eq]; exact mem_connectedComponentIn hi
  have hv : P.C.char s (Grid.join z) = x :=
    (storage P.C).injective (((store P.C _ z).mpr (P.C.read_char s hi)).trans hx.symm)
  exact ⟨s,hs,hv.symm ▸ he⟩

theorem algebraic (h : Preserves F G e)
    (hf : ∀ s, Descent.GraphsOn (P.C.part s) (P.C.system F s).localMatrix 1)
    (hg : ∀ s, Descent.GraphsOn (P.D.part s) (P.D.system G s).localMatrix 1) :
    ∃! v, RationalSections.Recovers (entry P e) v ∧
      RationalSections.Equation P.C.d (connection P F G) v := by
  exact RationalSections.algebraic P.C.coordinates (horizontal P e h) (defined P e h hf hg)

end mGraph

end
end SharpPeriods.RationalMorphism
