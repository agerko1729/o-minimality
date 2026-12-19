module

public import PeriodCoverIndependence.Canonical
public import PeriodSchemePeriods.Natural

@[expose] public section

/-!
# Semilinear functoriality under simultaneous changes of covers and base rings
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

/-! ## Semilinear pullbacks of completed classes -/

section Maps

namespace Reindex

open AlgebraicPairs Cech Embeddings RelativeBase

variable {l m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {u : K →ₐ[ℂ] L} {A : Covering l K} {B : Covering l L}
  (t : Fin m → Fin l) (a : Arrow u A B) (k : ℕ)

def shift : Arrow u (Refinement.shift A t) (Refinement.shift B t) where
  atNode i := a.atNode (Change.target t i)
  along i := a.along (Change.target t i)
  comm _ _ h := a.comm _ _ (Refinement.mono t h)

theorem total (x : A.cochains.Cochain) :
    (shift t a).total (Refinement.total A t x) = Refinement.total B t (a.total x) := by
  funext n i
  have he : u.toRingHom (algebraMap ℂ K (Change.weight t i)) = algebraMap ℂ L (Change.weight t i) := u.commutes _
  simp only [Arrow.component,Refinement.total_apply,map_smulₛₗ,he]
  rfl

theorem induced (x : A.cochains.Cohomology k) :
    (shift t a).induced k (Refinement.induced A t k x) = Refinement.induced B t k (a.induced k x) := by
  obtain ⟨z,rfl⟩ := A.cochains.surj k x
  simp only [Refinement.induced_class,Arrow.induced_class]
  exact congrArg _ (Subtype.ext (total t a z.val))

variable [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType L (B.ring i)]
  {C : Covering l K} {D : Covering l L}
  [∀ i, Algebra.FiniteType K (C.ring i)] [∀ i, Algebra.FiniteType L (D.ring i)]
  [∀ i, Algebra ℂ (C.ring i)] [∀ i, IsScalarTower ℂ K (C.ring i)] [∀ i, Algebra.FormallySmooth K (C.ring i)]
  [∀ i, Algebra ℂ (D.ring i)] [∀ i, IsScalarTower ℂ L (D.ring i)] [∀ i, Algebra.FormallySmooth L (D.ring i)]
  (p : Embeddings.Hom C A) (hp : p.Closed) (q : Embeddings.Hom D B) (hq : q.Closed) (g : Arrow u C D)

/-- Naturality of the comparison by formal smoothness
for different rings of constants. -/
theorem natural (he : ∀ i x, q.map i ((g.atNode i).map x) - (a.atNode i).map (p.map i x) ∈ B.ideal i)
    (z : C.cochains.Cohomology k) :
    FormalSmooth.identify q hq k (g.induced k z) = a.change k (FormalSmooth.identify p hp k z) := by
  let P := generators A
  let Q := generators B
  let v := a.polynomial P Q
  let r : Arrow u P.ambient D := g.compose (Arrow.fixed (FormalSmooth.lift p hp))
  let s : Arrow u P.ambient D := (Arrow.fixed (FormalSmooth.lift q hq)).compose v
  have hh : r.Agrees s := by
    intro i x
    rw [(hq i).2]
    change q.map i ((g.atNode i).map ((FormalSmooth.lift p hp).map i x)
      - (FormalSmooth.lift q hq).map i ((v.atNode i).map x)) ∈ B.ideal i
    have h₁ := congrArg (fun f : Embeddings.Hom P.ambient A => f.map i x) (FormalSmooth.lift_eq p hp)
    have h₂ := congrArg (fun f : Embeddings.Hom Q.ambient B => f.map i ((v.atNode i).map x)) (FormalSmooth.lift_eq q hq)
    change p.map i ((FormalSmooth.lift p hp).map i x) = P.projection i x at h₁
    change q.map i ((FormalSmooth.lift q hq).map i ((v.atNode i).map x)) = Q.projection i ((v.atNode i).map x) at h₂
    rw [map_sub,h₂,show v = a.polynomial P Q from rfl,Arrow.polynomial_eq,← h₁]
    exact he i _
  have hr := DFunLike.congr_fun (RelativeBase.agree P r s hh k) (FormalSmooth.identify p hp k z)
  let x := FormalSmooth.identify p hp k z
  have hd := ((Arrow.fixed (FormalSmooth.lift p hp)).compose_induced g k x).symm.trans
    (hr.trans (v.compose_induced (Arrow.fixed (FormalSmooth.lift q hq)) k x))
  dsimp only [x] at hd
  rw [Arrow.fixed_induced,Arrow.fixed_induced,FormalSmooth.lifted,FormalSmooth.lifted,
    LinearEquiv.symm_apply_apply] at hd
  rw [hd,LinearEquiv.apply_symm_apply]
  rfl

end Reindex

end Maps

/-! ## Naturality under reindexing -/

section Indices

namespace Reindex

open AlgebraicPairs Cech Embeddings RelativeBase

variable {l m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {u : K →ₐ[ℂ] L} {A : Covering l K} {B : Covering l L}
  [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType L (B.ring i)]
  (t : Fin m → Fin l) (a : Arrow u A B) (k : ℕ)

theorem commutes (x : Homotopy.Cohomology A k) :
    (shift t a).change k (Subcover.restrict A t k x) = Subcover.restrict B t k (a.change k x) := by
  let P := generators A
  let Q := generators B
  let v := a.polynomial P Q
  let f := Refinement.shiftMap t P.π
  let g := Refinement.shiftMap t Q.π
  have hf := Refinement.shift_closed t P.π P.closed
  have hg := Refinement.shift_closed t Q.π Q.closed
  have he (i : Index m) (y : P.ambient.ring (Change.target t i)) :
      g.map i (((shift t v).atNode i).map y) - ((shift t a).atNode i).map (f.map i y) ∈ (Refinement.shift B t).ideal i := by
    change Q.projection _ (((a.polynomial P Q).atNode _).map y) - (a.atNode _).map (P.projection _ y) ∈ _
    rw [Arrow.polynomial_eq,sub_self]
    exact (B.ideal _).zero_mem
  have hv (i : Index l) (y : P.ambient.ring i) :
      Q.π.map i ((v.atNode i).map y) - (a.atNode i).map (P.π.map i y) ∈ B.ideal i := by
    change Q.projection _ (((a.polynomial P Q).atNode _).map y) - (a.atNode _).map (P.projection _ y) ∈ _
    rw [Arrow.polynomial_eq,sub_self]
    exact (B.ideal i).zero_mem
  obtain ⟨w,rfl⟩ := (FormalSmooth.identify P.π P.closed k).surjective x
  rw [← natural a k P.π P.closed Q.π Q.closed v hv,Refinement.restriction_compares,
    Refinement.restriction_compares,← induced]
  exact (natural (shift t a) k f hf g hg (shift t v) he _).symm

end Reindex

namespace Reindex

open AlgebraicPairs Cech Embeddings RelativeBase

variable {l m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {u : K →ₐ[ℂ] L} {A : Covering l K} {B : Covering l L} {C : Covering m K} {D : Covering m L}
  [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType L (B.ring i)]
  [∀ i, Algebra.FiniteType K (C.ring i)] [∀ i, Algebra.FiniteType L (D.ring i)]
  (t : Fin m → Fin l) (a : Arrow u A B) (b : Arrow u C D)
  (p : Embeddings.Hom (Refinement.shift A t) C) (q : Embeddings.Hom (Refinement.shift B t) D)

/-- Restriction along any map of indices, even noninjective,
commutes with a compatible change of coefficient rings. -/
theorem square (k : ℕ) (he : ∀ i x, (b.atNode i).map (p.map i x) - q.map i ((a.atNode (Change.target t i)).map x) ∈ D.ideal i)
    (z : Homotopy.Cohomology A k) :
    b.change k (Refinement.intrinsic t p k z) = Refinement.intrinsic t q k (a.change k z) := by
  rw [AffineDescent.factorization,AffineDescent.factorization,LinearMap.comp_apply,LinearMap.comp_apply,
    ← commutes,← Arrow.change_fixed,← Arrow.change_fixed,← Arrow.change_comp,← Arrow.change_comp]
  exact DFunLike.congr_fun ((b.compose (Arrow.fixed p)).change_agrees k ((Arrow.fixed q).compose (shift t a)) he) _

end Reindex

end Indices

/-! ## Restriction along maps of affine scheme covers -/

section Schemes

namespace Reindex

open CoverIndependence

variable {l m : ℕ} {K L M : Type}
  [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {X Y Z W R T : Space}
  {p : X ⟶ affine K} {f : Y ⟶ X} {C : Cover X l} {C' : Cover X m}
  {q : Z ⟶ affine L} {g : W ⟶ Z} {D : Cover Z l} {D' : Cover Z m}
  {r : R ⟶ affine M} {e : T ⟶ R} {E : Cover R l} {u : K →ₐ[ℂ] L} {v : L →ₐ[ℂ] M}
  (a : CoverMap p f C q g D u) (b : CoverMap p f C' q g D' u)
  (A : Regions C f) (A' : Regions C' f) (B : Regions D g) (B' : Regions D' g)
  {t : Fin m → Fin l} (h : Refines t C C') (s : Refines t D D')

theorem maps (eqn : a.proj = b.proj) (i : Cech.Index m) :
    (b.ring A' B' i).comp (h.map A A' i) = (s.map B B' i).comp (a.ring A B (Cech.Change.target t i)) := by
  apply spec_inj
  simp only [spec_comp,CoverMap.ring,Refines.map,spec_recover]
  apply A.inject
  rw [Category.assoc,Category.assoc,Refines.fac,CoverMap.lift_fac,CoverMap.lift_fac,← Category.assoc,Refines.fac,eqn]

theorem scheme (eqn : a.proj = b.proj) {k : ℕ} (z : A.Cohomology p k) :
    b.change A' B' (h.act A A' p k z) = s.act B B' q k (a.change A B z) := by
  apply square t (a.algebraic A B) (b.algebraic A' B') (h.hom A A' p) (s.hom B B' q) k _ z
  intro i x
  have hh := DFunLike.congr_fun (maps a b A A' B B' h s eqn i) x
  change _ - _ ∈ (⊥ : Ideal (B' i).ring)
  exact sub_eq_zero.mpr hh

theorem compose (c : CoverMap q g D r e E v) (d : CoverMap p f C r e E (v.comp u))
    (eqn : c.proj ≫ a.proj = d.proj) (G : Regions E e) {k : ℕ} (z : A.Cohomology p k) :
    c.change B G (a.change A B z) = d.change A G z := by
  have he (i : Cech.Index l) : (c.ring B G i).comp (a.ring A B i) = d.ring A G i := by
    apply spec_inj
    simp only [spec_comp,CoverMap.ring,spec_recover]
    apply A.inject
    rw [Category.assoc,CoverMap.lift_fac,CoverMap.lift_fac,← Category.assoc,CoverMap.lift_fac,Category.assoc,eqn]
  unfold CoverMap.change
  rw [← RelativeBase.Arrow.change_comp]
  exact DFunLike.congr_fun (((c.algebraic B G).compose (a.algebraic A B)).change_agrees k (d.algebraic A G)
    (fun i x => sub_eq_zero.mpr (DFunLike.congr_fun (he i) x))) z

end Reindex

end Schemes
end SharpPeriods.LocalPeriods
