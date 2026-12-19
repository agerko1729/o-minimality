module

public import PeriodCoverIndependence.Principal
public import PeriodAffineDescent
public import PeriodCoverIndependence.Maps

@[expose] public section

/-! # Adjoining a chart over a principal neighborhood -/

noncomputable section
set_option autoImplicit false
open Set Function CategoryTheory SharpPeriods.Schemes
open SharpPeriods.Cech (Index setAt)
open SharpPeriods.AffineDescent
open scoped Classical
namespace SharpPeriods.CoverIndependence

variable {X Y : Space} {l m : ℕ} {C : Cover X l} {b : Y ⟶ X}
    (T : Regions C b) (i : Index l) (a : Fin l)

theorem add_relative : relative (addVertex a.succ i) ↔ relative i := by
  simp [relative,set_addVertex,Ne.symm (Fin.succ_ne_zero a)]

theorem add_names : names (addVertex a.succ i) = insert a (names i) := by
  ext t
  simp [set_addVertex]

variable (x : (T i).ring) (h : Inside (T i).into (C.chart a).enter x)

include h in
theorem add_lift : ∃ u, u ≫ (T (addVertex a.succ i)).into = principal x ≫ (T i).into := by
  apply (T (addVertex a.succ i)).universal
  · rintro _ ⟨y,rfl⟩
    apply (C.mem_section _ _).mpr
    rw [add_names]
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact h (mem_range_self y)
    exact (C.mem_section _ _).mp ((T i).inside (mem_range_self ((principal x).left y))) t ht
  intro hr
  obtain ⟨g,hg⟩ := (T i).factors ((add_relative i a).mp hr)
  exact ⟨principal x ≫ g,by rw [Category.assoc,hg]⟩

variable {K : Type} [CommRing K] [Algebra ℂ K] (p : X ⟶ affine K)

include h in
theorem add_near : Near ((T.covering p).restrict _ _ (add_le a.succ i)) x ⊥ ⊥ := by
  obtain ⟨v,hv⟩ := add_lift T i a x h
  let r := T.restriction _ _ (add_le a.succ i)
  apply near_of_inverse ((T.covering p).restrict _ _ (add_le a.succ i)) x
    (algebraMapOf v).toRingHom (localization r x).toRingHom
  · exact fun t => DFunLike.congr_fun (inverse_left _ (add_le a.succ i) _ v hv) t
  · exact fun t => DFunLike.congr_fun (localization_comp r x) t
  exact fun t => DFunLike.congr_fun (inverse_right _ (add_le a.succ i) _ v hv) t

include h in
theorem inside_below (j : Index l) (e : setAt i ⊆ setAt j) :
    Inside (T j).into (C.chart a).enter (T.restriction i j e x) := by
  have he := take_inside (T.restriction i j e) x (T i).into _ h
  rwa [show specMap (T.restriction i j e) = T.arrow i j e from spec_recover _,T.arrow_fac] at he

variable (f : Fin m → Fin l) (hc : ∀ y : X.left, ∃ t, y ∈ (C.chart (f t)).support)

include hc in
theorem trivializations : Nonempty (Trivializations i (T.covering p) (Leray.kept f)) := by
  obtain ⟨H⟩ := basis (fun t => C.chart (f t)) (T i).into hc
  let v t := f (H.chart t)
  have hv (t) : (v t).succ ∈ Leray.kept f := Finset.mem_image_of_mem _ (Finset.mem_univ (H.chart t))
  refine ⟨⟨H.count,H.p,?_,fun t => ⟨(v t).succ,hv t⟩,fun t j e => ?_⟩⟩
  · exact top_unique (H.cover.ge.trans le_sup_left)
  exact add_near T j (v t) _ (inside_below T i (v t) _ (H.inside t) j e) p

include hc in
theorem local_cover : LocalCover (T.covering p) f := fun i _ _ => trivializations T i p f hc

end SharpPeriods.CoverIndependence


end

/-! # Restriction to an arbitrary retained affine subcover -/

noncomputable section
set_option autoImplicit false
open Set Function CategoryTheory SharpPeriods.Schemes SharpPeriods.Embeddings
open scoped Classical
namespace SharpPeriods.CoverIndependence

variable {X Y : Space} {l m : ℕ} {C : Cover X l} {D : Cover X m}
    {a : Fin m → Fin l} {b : Y ⟶ X} (e : Retains a C D)
    (T : Regions C b) (V : Regions D b)
    {K : Type} [CommRing K] [Algebra ℂ K] (p : X ⟶ affine K)

include e in
theorem Retains.cover : ∀ y : X.left, ∃ t, y ∈ (C.chart (a t)).support := by
  intro y
  obtain ⟨t,ht⟩ := D.covers y
  exact ⟨t,(e t).subset ht⟩

theorem Retains.bijective (ha : Function.Injective a) (k : ℕ) : Bijective (e.refines.act T V p k) :=
  AffineDescent.bijective a (e.refines.hom T V p) ha (local_cover T p a e.cover) (e.closed T V p) k

def Retains.equiv (ha : Function.Injective a) (k : ℕ) :
    Homotopy.Cohomology (T.covering p) k ≃ₗ[K] Homotopy.Cohomology (V.covering p) k :=
  LinearEquiv.ofBijective _ (e.bijective T V p ha k)

end SharpPeriods.CoverIndependence


end

/-! # Comparing two unrelated finite affine covers of a relative scheme -/

noncomputable section
set_option autoImplicit false
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open SharpPeriods.Schemes SharpPeriods.Embeddings
open scoped Classical
namespace SharpPeriods.CoverIndependence

variable {X Y : Space} {l m : ℕ} (C : Cover X l) (D : Cover X m)

def both : Cover X (l+m) where
  chart := Fin.append C.chart D.chart
  covers x := by
    obtain ⟨t,ht⟩ := C.covers x
    exact ⟨Fin.castAdd m t,by simpa only [Fin.append_left] using ht⟩

theorem first : Retains (Fin.castAdd m) (both C D) C := by
  intro i
  simp only [both,Fin.append_left]

theorem second : Retains (Fin.natAdd l) (both C D) D := by
  intro i
  simp only [both,Fin.append_right]

variable {C D} {b : Y ⟶ X} (T : Regions C b) (V : Regions D b) (Z : Regions (both C D) b)
    {K : Type} [CommRing K] [Algebra ℂ K] (p : X ⟶ affine K) (k : ℕ)

def compareVia : Homotopy.Cohomology (T.covering p) k ≃ₗ[K] Homotopy.Cohomology (V.covering p) k :=
  ((first C D).equiv Z T p (Fin.castAdd_injective _ _) k).symm.trans
    ((second C D).equiv Z V p (Fin.natAdd_injective _ _) k)

variable (S : AffineRings.Affine K) (P : Frames (T.covering p)) (Q : Frames (V.covering p))
    (U : Set S.Ambient)

theorem via_same [Algebra.FiniteType ℂ K] [Nontrivial K]
    (z : Homotopy.Cohomology (T.covering p) k) :
    Homotopy.pairing (V.atlas p (layout _ S Q) U) (compareVia T V Z p k z) =
      Homotopy.pairing (T.atlas p (layout _ S P) U) z := by
  let R : Frames (Z.covering p) := frames _
  let e := (first C D).equiv Z T p (Fin.castAdd_injective _ _) k
  let y := e.symm z
  have hy : (first C D).refines.act Z T p k y = z := e.apply_symm_apply z
  exact ((second C D).refines.same Z V p S R Q U y).trans
    (((first C D).refines.same Z T p S R P U y).symm.trans (congrArg _ hy))

variable [LocallyOfFiniteType X.hom] [IsAffineHom (pullback.diagonal X.hom)] [IsClosedImmersion b.left]

def compare : Homotopy.Cohomology (T.covering p) k ≃ₗ[K] Homotopy.Cohomology (V.covering p) k :=
  compareVia T V ((both C D).regions b) p k

theorem same [Algebra.FiniteType ℂ K] [Nontrivial K] (z : Homotopy.Cohomology (T.covering p) k) :
    Homotopy.pairing (V.atlas p (layout _ S Q) U) (compare T V p k z) =
      Homotopy.pairing (T.atlas p (layout _ S P) U) z :=
  via_same T V _ p k S P Q U z

end SharpPeriods.CoverIndependence
