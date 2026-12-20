module

public import PeriodRelativeBettiExact.Connecting
public import PeriodRelativeBettiScalar

@[expose] public section

/-!
# Coefficient change for the entire singular long exact sequence
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory HomologicalComplex RelativeBetti.Kronecker

variable (K : Type) [CommRing K]

abbrev representatives (P : TopPair.{0}) (k : ℕ) := Closed ((cochains K P).sc k)

structure Change where
  value : ∀ P k, cohom K P k → Cohomology P k
  co : ∀ P k, Scalar.co K P k → Scalar.co ℂ P k
  rep : ∀ P k, representatives K P k → representatives ℂ P k
  representative : ∀ P k u, (rep P k u).val = co P k u.val
  classes : ∀ P k u, value P k (cls _ u) = identify P k (cls _ (rep P k u))
  diff : ∀ P k j a, co P j ((cochains K P).d k j a) = (cochains ℂ P).d k j (co P k a)
  maps : ∀ {P Q : TopPair.{0}} (f : P ⟶ Q) k a,
    co P k (((RelativeBetti.cochainFunctor K).map f.op).f k a) =
      ((RelativeBetti.cochainFunctor ℂ).map f.op).f k (co Q k a)
  natural : ∀ {P Q : TopPair.{0}} (f : P ⟶ Q) k z,
    value P k (homologyMap ((RelativeBetti.cochainFunctor K).map f.op) k z) = pull k f (value Q k z)

def rational : Change ℚ where
  value P k := Scalar.includeQ P k
  co P k := Scalar.onCo P k Scalar.castQ
  rep P k := Scalar.liftCocycle P k Scalar.castQ
  representative _ _ _ := rfl
  classes P k := Scalar.post_cls P k Scalar.castQ
  diff P k := Scalar.onCo_d P k Scalar.castQ
  maps f k := Scalar.onCo_map _ k Scalar.castQ f
  natural f k z := (congrArg (Scalar.embedding _ _) (Scalar.identify_natural ℚ _ _ f z)).trans
    (Scalar.embedding_natural _ k f _)

namespace Row
variable {K} (A : Row)

abbrev vector (j : Degree) := Cohomology (A.space j.tag) j.k
abbrev interpret (j : Degree) := identify (A.space j.tag) j.k

def linear (j : Degree) : A.vector j →ₗ[ℂ] A.vector j.next :=
  (A.interpret j.next).toLinearMap.comp ((A.arrow ℂ j).hom.comp (A.interpret j).symm.toLinearMap)

theorem linear_apply (j : Degree) (z : A.term ℂ j) :
    A.linear j (A.interpret j z) = A.interpret j.next (A.arrow ℂ j z) := by
  change A.interpret j.next (A.arrow ℂ j ((A.interpret j).symm (A.interpret j z))) = _
  rw [LinearEquiv.symm_apply_apply]

abbrev evaluate (f : Change K) (j : Degree) := f.value (A.space j.tag) j.k

set_option maxHeartbeats 1000000 in
theorem comparison (f : Change K) (j : Degree) (z : A.term K j) :
    A.linear j (A.evaluate f j z) = A.evaluate f j.next (A.arrow K j z) := by
  obtain ⟨i,k⟩ := j
  cases i with
  | rel =>
    exact ((Scalar.identify_natural ℂ _ k A.first _).trans
      (congrArg (pull k A.first) (LinearEquiv.apply_symm_apply _ _))).trans (f.natural A.first k z).symm
  | whole =>
    exact ((Scalar.identify_natural ℂ _ k A.second _).trans
      (congrArg (pull k A.second) (LinearEquiv.apply_symm_apply _ _))).trans (f.natural A.second k z).symm
  | part =>
    obtain ⟨u,rfl⟩ := onto ((cochains K A.part).sc k) z
    obtain ⟨a,v,ha,hv⟩ := lifting (A.shortExact K) k u
    have he : A.arrow K ⟨.part,k⟩ (cls _ u) = cls _ v := connecting (A.shortExact K) k u a v ha hv
    have ua : (A.cochain ℂ).g.f k (f.co A.whole k a) = (f.rep A.part k u).val :=
      (f.maps A.second k a).symm.trans ((congrArg (f.co A.part k) ha).trans (f.representative _ _ _).symm)
    have va : (A.cochain ℂ).f.f (k+1) (f.rep A.rel (k+1) v).val =
        (cochains ℂ A.whole).d k (k+1) (f.co A.whole k a) :=
      (congrArg _ (f.representative _ _ v)).trans ((f.maps A.first (k+1) v.val).symm.trans
        ((congrArg (f.co A.whole (k+1)) hv).trans (f.diff _ _ _ a)))
    rw [he]
    change A.linear ⟨.part,k⟩ (f.value A.part k (cls _ u)) = f.value A.rel (k+1) (cls _ v)
    erw [f.classes A.part k u,f.classes A.rel (k+1) v]
    exact (A.linear_apply ⟨.part,k⟩ _).trans (congrArg (identify A.rel (k+1))
      (connecting (A.shortExact ℂ) k _ _ _ ua va))

end Row

end SharpPeriods.RelativeBetti.LongExact
