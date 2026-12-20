module

public import PeriodAlgebraicBundleCompleted
public import PeriodAlgebraicBundleWitness
public import PeriodAlgebraicBundleMotion

@[expose] public section

/-! # Scalar extension of the nodes of a Čech pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleEnvelope
open AlgebraicBundleLine AlgebraicBundleUnion AlgebraicBundleAdic AlgebraicBundleCompleted
open AlgebraicBundleBase (incl entry transfer tensor)
open AlgebraicBundleCech (rings Plain)
open AlgebraicPairs Cech Embeddings
open AlgebraicBundleCut.Open (base)
open scoped TensorProduct
variable {K : Type} [CommRing K] [Algebra ℂ K] (L : Type) [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L]
variable {m : ℕ} (A : Covering m K) [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
abbrev terms : Covering m L where
  ring i := entry L (rings A) i
  ideal _ := ⊥
  restrict i j h := transfer L (rings A) (i:=i) (j:=j) (A.restrict i j h)
  id i := by rw [A.id]; ext z; simp [transfer]
  comp i j k h p := by rw [← AlgebraicBundleBase.commutation,A.comp]
  along _ _ _ := bot_le
abbrev tensorMap : AlgebraicBundleBase.Morphism (base L) (rings A) (rings (terms L A)) := incl L (rings A)
abbrev right (i) := Algebra.TensorProduct.includeRight (A:=L) (R:=K) (B:=A.ring i)
def restrict_ (h : Plain A) : RelativeBase.Arrow (base L) A (terms L A) where
  atNode := (tensorMap L A).lift
  along i := by rw [h i];exact bot_le
  comm i j h := by
    apply RingHom.ext; intro v
    change 1 ⊗ₜ[K] A.restrict i j h v = Algebra.TensorProduct.map (AlgHom.id L L) (A.restrict i j h) (1 ⊗ₜ[K] v)
    rw [Algebra.TensorProduct.map_tmul];rfl

end SharpPeriods.AlgebraicBundleEnvelope


end

/-! ## Polynomial presentations remain exact after change of base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleEnvelope
open AlgebraicBundleLine AlgebraicBundleUnion AlgebraicBundleAdic AlgebraicBundleCompleted
open AlgebraicBundleBase (incl entry transfer tensor)
open AlgebraicBundleCech (rings Plain)
open AlgebraicPairs Cech Embeddings
open AlgebraicBundleCut.Open (base)
open scoped TensorProduct
variable {K : Type} [CommRing K] [Algebra ℂ K] (L : Type) [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L]
variable {ι R : Type} [CommRing R] [Algebra K R] (f : Poly K ι →ₐ[K] R) (hf : Surjective f)
def quotient : (Poly L ι ⧸ ext L (RingHom.ker f)) ≃ₐ[L] L ⊗[K] R :=
  (identify L (RingHom.ker f)).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) (Ideal.quotientKerAlgEquivOfSurjective hf))
def presentation : Poly L ι →ₐ[L] L ⊗[K] R :=
  (quotient L f hf).toAlgHom.comp (Ideal.Quotient.mkₐ L _)
theorem onto : Surjective (presentation L f hf) := (quotient L f hf).surjective.comp Ideal.Quotient.mk_surjective
theorem kernel : RingHom.ker (presentation L f hf) = ext L (RingHom.ker f) := by
  ext x
  change quotient L f hf (Ideal.Quotient.mk _ x)=0 ↔ _
  rw [← map_zero (quotient L f hf),(quotient L f hf).injective.eq_iff,Ideal.Quotient.eq_zero_iff_mem]
theorem base_eq (x : Poly K ι) : presentation L f hf ((lift K L ι).map x)=1 ⊗ₜ[K] f x := by
  change quotient L f hf (Ideal.Quotient.mk _ ((lift K L ι).map x))=_
  rw [← AlgebraicBundleAdic.eval,quotient,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply]
  change Algebra.TensorProduct.map (AlgHom.id L L) (Ideal.quotientKerAlgEquivOfSurjective hf).toAlgHom
    (1 ⊗ₜ[K] Ideal.Quotient.mk _ x) = _
  rw [Algebra.TensorProduct.map_tmul]
  rfl
theorem on_X (a : ι) : presentation L f hf (MvPolynomial.X a)=1 ⊗ₜ[K] f (MvPolynomial.X a) := by
  rw [← base_eq L f hf,show (lift K L ι).map _=_ from MvPolynomial.map_X _ a]

end SharpPeriods.AlgebraicBundleEnvelope


end

/-! ## Compatibility of the ambient presentations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleEnvelope
open AlgebraicBundleLine AlgebraicBundleUnion AlgebraicBundleAdic AlgebraicBundleCompleted
open AlgebraicBundleBase (incl entry transfer tensor)
open AlgebraicBundleCech (rings Plain)
open AlgebraicPairs Cech Embeddings
open AlgebraicBundleCut.Open (base)
open scoped TensorProduct
variable {K : Type} [CommRing K] [Algebra ℂ K] (L : Type) [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L]
variable {m : ℕ} (A : Covering m K) [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
variable {A} (P : Generators A) (h : Plain A)
abbrev extend : Generators (terms L A) where
  count := P.count
  project i := presentation L (P.project i) (P.onto i)
  onto i := onto L (P.project i) _
variable (i : Index m)
theorem proj : (extend L P).projection i = presentation L (P.projection i) (P.surjective i) := by
  apply MvPolynomial.algHom_ext
  intro a
  change P.Vars i at a
  rw [on_X]
  simp only [Generators.projection,MvPolynomial.aeval_X]
  change Algebra.TensorProduct.map (AlgHom.id L L) (A.restrict _ i a.1.2)
    (presentation L (P.project _) (P.onto _) (MvPolynomial.X a.2)) = _
  rw [on_X,Algebra.TensorProduct.map_tmul];rfl

include h in
theorem ideal : (extend L P).ambient.ideal i=ext L (P.ambient.ideal i) := by
  change Ideal.comap _ ⊥ = ext L (Ideal.comap _ (A.ideal i))
  rw [h i,← RingHom.ker_eq_comap_bot,← RingHom.ker_eq_comap_bot,proj,kernel]
theorem proj_eq (a : P.Ring i) :
    (extend L P).projection i ((lift K L (P.Vars i)).map a)=1 ⊗ₜ[K] (P.projection i a) := by
  rw [proj,base_eq]

abbrev xmap : RelativeBase.Arrow (base L) P.ambient (extend L P).ambient where
  atNode i := lift K L (P.Vars i)
  along i := by rw [ideal L P h i];exact extends_ _ _
  comm i j k := by
    apply RingHom.ext;intro x
    change MvPolynomial.map _ (MvPolynomial.rename (P.raise i j k) x) =
      MvPolynomial.rename (P.raise i j k) (MvPolynomial.map _ x)
    exact MvPolynomial.map_rename _ _ _

end SharpPeriods.AlgebraicBundleEnvelope


end

/-! ## Scalar extension and restriction to ordinary forms -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleEnvelope
open AlgebraicBundleLine AlgebraicBundleUnion AlgebraicBundleAdic AlgebraicBundleCompleted
open AlgebraicBundleBase (incl entry transfer tensor)
open AlgebraicBundleCech (rings Plain)
open AlgebraicPairs Cech Embeddings
open AlgebraicBundleCut.Open (base)
open scoped TensorProduct
variable {K : Type} [CommRing K] [Algebra ℂ K] (L : Type) [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L]
variable {m : ℕ} (A : Covering m K) [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
variable {A} (P : Generators A) (h : Plain A)
variable (k : ℕ)
abbrev read := AlgebraicBundleWitness.restrict (k:=k) A h P
theorem diagram (v : P.H k) : (extend L P).π.induced k ((xmap L P h).induced k v) =
    (restrict_ L A h).induced k (P.π.induced k v) := by
  let a := (RelativeBase.Arrow.fixed (extend L P).π).compose (xmap L P h)
  let b := (restrict_ L A h).compose (RelativeBase.Arrow.fixed P.π)
  have he (i) : (a.atNode i).map=(b.atNode i).map := RingHom.ext fun x => proj_eq L P i x
  have hx := a.congr_induced k v b he
  simpa only [a,b,RelativeBase.Arrow.compose_induced,RelativeBase.Arrow.fixed_induced] using hx
theorem compatible (v : A.cochains.Cochain) :
    AlgebraicBundleCech.ordinary (terms L A) ((restrict_ L A h).total v) =
      (tensorMap L A).rel.f (AlgebraicBundleCech.ordinary A v) := by
  funext i n
  have he := (restrict_ L A h).atNode i |>.lifts ((restrict_ L A h).along i)
    (AlgebraicBundleCech.first A v n i)
  exact AlgebraicBundleCech.unique_lift rfl (AlgebraicBundleCech.first _ _ _ _) he
theorem actual (v : H A k) :
    AlgebraicBundleCech.relative (terms L A) (fun _ => rfl) ((restrict_ L A h).induced k v) =
    (tensorMap L A).coho k (AlgebraicBundleCech.relative A h v) := by
  obtain ⟨w,rfl⟩ := A.cochains.surj k v
  rw [RelativeBase.Arrow.induced_class,AlgebraicBundleCech.class_eq,AlgebraicBundleCech.class_eq]
  exact Subtype.ext (congrArg (rings (terms L A)).rel.cls (Subtype.ext (compatible L h w.val)))
theorem agrees (v : P.H k) :
    read (extend L P) (fun _ => rfl) k ((xmap L P h).induced k v)=(tensorMap L A).coho k (read P h k v) := by
  unfold read AlgebraicBundleWitness.restrict
  rw [diagram,actual]

end SharpPeriods.AlgebraicBundleEnvelope


end

/-! ## Localization of completed cohomology on a closed union -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleEnvelope
open AlgebraicBundleLine AlgebraicBundleUnion AlgebraicBundleAdic AlgebraicBundleCompleted
open AlgebraicBundleBase (incl entry transfer tensor)
open AlgebraicBundleCech (rings Plain)
open AlgebraicPairs Cech Embeddings
open AlgebraicBundleCut.Open (base)
open scoped TensorProduct
variable {K : Type} [CommRing K] [Algebra ℂ K] (L : Type) [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L]
variable {m : ℕ} (A : Covering m K) [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
variable {A} (P : Generators A) (h : Plain A)
attribute [local instance] AlgebraicBundleCompleted.scalar AlgebraicBundleCompleted.scalars
abbrev Piecewise := ∀i,AlgebraicBundleMotion.Supported K (P.ambient.ideal i)
theorem supported (p : ∀i,AlgebraicBundleMotion.Supported K (A.ideal i)) : Piecewise P :=
  fun i => AlgebraicBundleMotion.present (P.projection i) (P.surjective i) (p i)
omit [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)] in
theorem covered (p : ∀i,Pieces K (A.ideal i)) : Piecewise P :=
  fun i => .pieces (Pieces.pull (P.projection i) (P.surjective i) _ (p i))
include h in
theorem persists (u : Piecewise P) : Piecewise (extend L P) := by
  intro i
  rw [ideal L P h]
  exact AlgebraicBundleMotion.persists L _ (u i)
variable [IsNoetherianRing K] [IsNoetherianRing L]
omit [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)] in
theorem initial [IsDomain K] [Algebra.Smooth ℂ K] {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
    (u : Piecewise P) : (whole P.ambient).FiniteAt :=
  (grouped P.ambient).finite fun i => AlgebraicBundleMotion.finite _ D (u i)
variable (a : K) [IsLocalization.Away a L]
include a in
theorem per_node (u : Piecewise P) (i) :
    (node P.ambient i).Test (node (extend L P).ambient i) (point (xmap L P h) i) L := by
  let I := P.ambient.ideal i
  have aux (J : Ideal (Poly L (P.Vars i))) (e : J=ext L I) (p) : Gives L I J p := by
    subst J
    exact AlgebraicBundleMotion.localize L I a (u i)
  exact aux _ (ideal L P h i) _
theorem all (u : Piecewise P) :
    AlgebraicBundleCut.Open.Extension (whole P.ambient).action (whole (extend L P).ambient).action
      (base L) (shift (xmap L P h)).h a := by
  have : Module.Flat K L := IsLocalization.flat L (Submonoid.powers a)
  exact (AlgebraicBundleSaturated.Data.away _ _ _ a (semi (xmap L P h))).mp
    (AlgebraicBundleCompleted.test (xmap L P h) (fun _ => rfl) (per_node L P h a u))
abbrev Localized {E : Covering m K} {F : Covering m L}
    (f : RelativeBase.Arrow (base L) E F) (k : ℕ) :=
  AlgebraicBundleCut.Open.Extension (AlgebraicBundleCompleted.action E k) (AlgebraicBundleCompleted.action F k)
    (base L) (induced f k) a
theorem degree (u : Piecewise P) (k : ℕ) : Localized L a (xmap L P h) k :=
  AlgebraicBundleCompleted.away (xmap L P h) k a (all L P h a u)

end SharpPeriods.AlgebraicBundleEnvelope


end

/-! ## The cochain exact sequence after a principal cut -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleEnvelope
open AlgebraicBundleLine AlgebraicBundleUnion AlgebraicBundleAdic AlgebraicBundleCompleted
open AlgebraicBundleBase (incl entry transfer tensor)
open AlgebraicBundleCech (rings Plain)
open AlgebraicPairs Cech Embeddings
open AlgebraicBundleCut.Open (base)
open scoped TensorProduct
variable {K : Type} [CommRing K] [Algebra ℂ K] (L : Type) [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L]
variable {m : ℕ} (A : Covering m K) [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
variable {A} (P : Generators A) (h : Plain A)
open AlgebraicBundleCut (cut)
attribute [local instance] AlgebraicBundleCompleted.scalar AlgebraicBundleCompleted.scalars
variable [IsNoetherianRing K] {g : K} (hg : g ∈ nonZeroDivisors K)
include hg in
theorem slice : Slice (xmap (cut g) P h) g := by
  let f := xmap (cut g) P h
  have inj (n) (i : Index m) : Injective (fun v : P.ambient.cochains.Space n i => algebraMap K (P.Ring i) g • v) :=
    AlgebraicBundleCuts.injective n hg
  have sur (n) (i : Index m) : Surjective (f.cell n i) :=
    AlgebraicBundleCuts.surjective (AlgebraicBundleCuts.polynomial g) (ideal _ _ h i) (f.along i) n
  have ker (n) (i : Index m) (v : P.ambient.cochains.Space n i) :
      f.cell n i v=0 ↔ ∃w,algebraMap K (P.Ring i) g • w=v :=
    AlgebraicBundleCuts.kernel (AlgebraicBundleCuts.polynomial g) (ideal _ _ h i) (f.along i) n hg v
  refine ⟨?_,?_,?_,hg,SpecializationEtale.project_surjective _,SpecializationEtale.project_self _⟩
  · intro x y e
    funext n i
    have he := congrFun (congrFun e n) i
    change (whole P.ambient).act g x n i=(whole P.ambient).act g y n i at he
    rw [times,times] at he
    exact inj n i he
  · intro y
    choose v hv using fun n i => sur n i (y n i)
    exact ⟨v,funext fun n => funext fun i => hv n i⟩
  refine le_antisymm ?_ ?_
  · rintro v ⟨x,rfl⟩
    change f.total ((whole P.ambient).act g x)=0
    funext n i
    rw [RelativeBase.Arrow.component,times]
    exact (ker n i _).mpr ⟨_,rfl⟩
  intro v hv
  change f.total v=0 at hv
  choose w hw using fun n i => (ker n i (v n i)).mp (congrFun (congrFun hv n) i)
  exact ⟨w,funext fun n => funext fun i => (times P.ambient g w n i).trans (hw n i)⟩

end SharpPeriods.AlgebraicBundleEnvelope


end

/-! ## Cohomology and projection to ordinary classes under base change -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleEnvelope

open AlgebraicPairs Embeddings AlgebraicBundleCech AlgebraicBundleCut
structure Claims : Prop where
  localization : ∀ {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] [IsNoetherianRing K] [IsNoetherianRing L]
    {m : ℕ} {A : Covering m K} [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    (P : Generators A) (h : Plain A) (a : K) [IsLocalization.Away a L],
    Piecewise P → ∀k,Localized L a (xmap L P h) k
  specialization : ∀ {K : Type} [CommRing K] [Algebra ℂ K] [IsNoetherianRing K]
    {m : ℕ} {A : Covering m K} [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    (P : Generators A) (h : Plain A) (g : K), g∈nonZeroDivisors K →
    AlgebraicBundleCompleted.Slice (xmap (cut g) P h) g
  natural : ∀ {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] {m : ℕ} {A : Covering m K}
    [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    (P : Generators A) (h : Plain A) (k : ℕ) (v : P.H k),
    read (extend L P) (fun _ => rfl) k ((xmap L P h).induced k v)=(tensorMap L A).coho k (read P h k v)
theorem verified : Claims where
  localization P h a _ hp k := degree _ P h a hp k
  specialization P h _ hg := slice P h hg
  natural P h k v := agrees _ P h k v

end SharpPeriods.AlgebraicBundleEnvelope
