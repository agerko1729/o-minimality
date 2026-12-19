module

public import PeriodFormalComparison.Pair

@[expose] public section

/-!
# A horizontal isomorphism with the relative Kähler complex
-/

namespace SharpPeriods.FormalComparison

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## The graded subspace of ordinary Kähler cohomology
-/

section Kahler

open Cartan Hartshorne.Algebras
open scoped Classical

namespace Probe

variable {J K : Type} [Fintype J] [Field K] [Algebra ℂ K] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {m n : ℕ} {A : AlgebraicPairs.Covering m K}
  {S : Spread.Family K B R} (P : Probe A S) (Q : Coframe.Coordinates ℂ K (Fin n))
  [CharZero K]

attribute [local instance] Coframe.termsModule

def support (k : ℕ) : Submodule K (Coframe.Terms K R) where
  carrier := {x | ∀ j d, d+Cech.level (P.e j) ≠ k → x j d = 0}
  zero_mem' _ _ _ := rfl
  add_mem' ha hb j d h := by rw [Pi.add_apply,Pi.add_apply,ha _ _ h,hb _ _ h,add_zero]
  smul_mem' _ _ ha j d h := by rw [Pi.smul_apply,Pi.smul_apply,ha _ _ h,smul_zero]

def deRham (k : ℕ) := Submodule.map (P.ordinary.complex Q).groups.quotient
  (P.support k ⊓ (P.ordinary.complex Q).groups.closed)

theorem code_grade (k : ℕ) (x : Coframe.Terms K R) :
    (P.ordinary.model Q.commuting).code x ∈ P.grade k ↔ x ∈ P.support k := by
  let T := P.ordinary.model Q.commuting
  have he (d j) : layer K _ _ d (T.code x) j = (T.coframe j).encode d (x j d) := (T.coframe j).cut_bundle _ _
  constructor
  · intro h j d g
    apply (T.coframe j).injective d
    rw [← he,map_zero]; exact h d j g
  · intro h d j g
    rw [he,h j d g,map_zero]

theorem compare_iff (k : ℕ) (x) :
    (P.ordinary.model Q.commuting).cohomology x ∈ P.part Q k ↔ x ∈ P.deRham Q k := by
  let T := P.ordinary.model Q.commuting
  constructor
  · rintro ⟨w,⟨hw,hc⟩,he⟩
    obtain ⟨v,hv⟩ := T.agreement.onto w hc
    rw [← hv] at hw hc he
    have hd := (T.closed v).mp hc
    exact ⟨v,⟨(P.code_grade Q k v).mp hw,hd⟩,T.cohomology.injective ((T.compare_class hd).trans he)⟩
  rintro ⟨w,⟨hw,hc⟩,rfl⟩
  exact ⟨T.code w,⟨(P.code_grade Q k _).mpr hw,(T.closed _).mpr hc⟩,(T.compare_class hc).symm⟩

def coordinate (k : ℕ) : P.deRham Q k ≃ₗ[K] P.part Q k where
  toFun x := ⟨(P.ordinary.model Q.commuting).cohomology x.1,(P.compare_iff Q k _).mpr x.2⟩
  invFun x := ⟨(P.ordinary.model Q.commuting).cohomology.symm x.1,
    (P.compare_iff Q k _).mp (by rw [LinearEquiv.apply_symm_apply];exact x.2)⟩
  left_inv x := Subtype.ext (LinearEquiv.symm_apply_apply _ _)
  right_inv x := Subtype.ext (LinearEquiv.apply_symm_apply _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

end Probe

end Kahler

/-!
## The actual pullback on completed differential forms
-/

section Raw

open Cartan Hartshorne.Algebras
open scoped Classical

namespace Probe

variable {J K : Type} [Fintype J] [Field K] [Algebra ℂ K] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {m n : ℕ} {A : AlgebraicPairs.Covering m K}
  {S : Spread.Family K B R} (P : Probe A S) (Q : Coframe.Coordinates ℂ K (Fin n))
  [CharZero K]

attribute [local instance] Coframe.termsModule

/-- Restrict finite jets along the smooth locus and adjust
the Čech and form-degree signs. -/
def raw (x : A.cochains.Cochain) : Coframe.Terms K R := fun j d =>
  P.toLabels.phase j d • DeRham.pull (P.map j) d (DeRham.Adic.approx _ 1 (x d (P.e j)))

variable (F : ∀ b, FormalConnection.Vector (Q.component b) A)

omit [CharZero K] in
theorem raw_code (x : A.cochains.Cochain) :
    (P.ordinary.model Q.commuting).code (P.raw x) = P.base Q F x := by
  refine ext_layer (K := K) fun d => funext fun j => ?_
  let T := Coframe.relative _ (P.ordinary j)
  rw [at_base,P.component Q F j d _ _ (DeRham.Adic.lifts _ 1 _)]
  change cut d (T.bundle (P.raw x j)) = _
  rw [T.cut_bundle,raw,map_zsmul]

include Q F in
theorem raw_chain (x : A.cochains.Cochain) :
    P.raw (A.cochains.D x) = (Coframe.algebraic S).delta (P.raw x) := by
  let T := P.ordinary.model Q.commuting
  apply T.injective
  rw [T.delta,P.raw_code Q F,P.raw_code Q F,P.differential]
  rfl

include Q F in
theorem raw_pure (k : ℕ) (x : A.cochains.cycles k) :
    P.raw x.1 ∈ P.support k ∧ (Coframe.algebraic S).Closed (P.raw x.1) := by
  rw [← P.code_grade Q,← (P.ordinary.model Q.commuting).closed,P.raw_code Q F]
  exact ⟨P.graded Q F x.2.1,P.cycles Q F x.2⟩

variable [∀ i, Algebra.FiniteType K (A.ring i)]

def kahler (k : ℕ) : Mixed.Hom (intrinsic Q (FormalConnection.gauss A k)) (P.ordinary.connection Q) where
  map := (P.ordinary.model Q.commuting).cohomology.symm.toLinearMap.comp (P.morph Q k).map
  rule i x := by
    let T := (P.ordinary.model Q.commuting).cohomology
    change T.symm _ = T.symm ((S.connection Q.commuting).op i (T (T.symm _)))
    rw [T.apply_symm_apply,(P.morph Q k).rule]

theorem kahler_class (k : ℕ) (x : (Embeddings.generators A).ambient.cochains.cycles k) :
    (P.kahler Q k).map ((Embeddings.generators A).ambient.cochains.classOf k x) =
      (P.ordinary.complex Q).groups.quotient (P.ambient.raw x.val) := by
  let T := P.ordinary.model Q.commuting
  let G := lifts (A := A) Q
  have h := P.ambient.raw_pure Q G k x
  apply T.cohomology.injective
  rw [T.compare_class h.2]
  change T.cohomology (T.cohomology.symm (P.ambient.induced Q G k _)) = _
  rw [LinearEquiv.apply_symm_apply,P.ambient.induced_class]
  exact congrArg _ (P.ambient.raw_code Q G x.val).symm

theorem kahler_degree (k : ℕ) (x) : (P.kahler Q k).map x ∈ P.deRham Q k := by
  obtain ⟨y,rfl⟩ := (Embeddings.generators A).ambient.cochains.surj k x
  refine ⟨P.ambient.raw y.val,P.ambient.raw_pure Q (lifts (A := A) Q) k y,?_⟩
  exact (P.kahler_class Q k y).symm

end Probe

end Raw

/-!
## A horizontal isomorphism with the relative Kähler complex
-/

section KEquiv

open Cartan Hartshorne.Algebras
open scoped Classical

namespace Probe

variable {J K : Type} [Fintype J] [Field K] [Algebra ℂ K] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {m n : ℕ} {A : AlgebraicPairs.Covering m K}
  {S : Spread.Family K B R} (P : Probe A S) (Q : Coframe.Coordinates ℂ K (Fin n))
  [CharZero K]

attribute [local instance] Coframe.termsModule

variable [∀ i, Algebra.FiniteType K (A.ring i)] {E : AlgebraicPairs.Covering m K}
  [∀ i, Algebra.FiniteType K (E.ring i)] (f : Embeddings.Hom E A) (k : ℕ)

theorem kahler_comp :
    (P.kahler Q k).map.comp (Homotopy.functor f k) = ((P.comp f).kahler Q k).map := by
  change (_ ∘ₗ (P.morph Q k).map) ∘ₗ _ = _ ∘ₗ _
  rw [LinearMap.comp_assoc,P.morph_comp f Q]

variable (h : ∀ j, Function.Bijective (P.map j)) (g : f.Closed)

def kahlerEquiv : Homotopy.Cohomology A k ≃ₗ[K] P.deRham Q k :=
  (P.equivalence Q h k).trans (P.coordinate Q k).symm

theorem kahlerEquiv_apply (v) : (P.kahlerEquiv Q k h v).val = (P.kahler Q k).map v := rfl

def compare : Homotopy.Cohomology E k ≃ₗ[K] P.deRham Q k :=
  (change f k g).trans (P.kahlerEquiv Q k h)

theorem compare_apply (z) :
    (P.compare Q f k h g z).val = ((P.comp f).kahler Q k).map z :=
  DFunLike.congr_fun (P.kahler_comp Q f k) z

theorem compare_horizontal (v) (i : Fin n) :
    (P.compare Q f k h g ((FormalConnection.gauss E k).apply (Q.component i) v)).val =
      (P.ordinary.connection Q).op i (P.compare Q f k h g v).val := by
  rw [compare_apply,compare_apply]
  exact ((P.comp f).kahler Q k).rule i v

include h in
theorem stable : Mixed.Stable (P.ordinary.connection Q) (P.deRham Q k) := by
  intro i x hx
  obtain ⟨v,hv⟩ := (P.kahlerEquiv Q k h).surjective ⟨x,hx⟩
  have he : (P.kahler Q k).map v = x := congrArg Subtype.val hv
  rw [← he,← (P.kahler Q k).rule]
  exact P.kahler_degree Q k _

variable [∀ j, Algebra ℂ (R j)] [∀ j, IsScalarTower ℂ K (R j)]

/-- Equality with the connecting map for any absolute lift of a cocycle. -/
theorem compares_connection {v} {w : Coframe.Terms ℂ R} (hc : (Coframe.algebraic S).Closed (Coframe.relativePart w))
    (he : (P.ordinary.complex Q).groups.quotient (Coframe.relativePart w) = (P.kahler Q k).map v)
    (u : Fin n → Coframe.Terms ℂ R) (hd : (Coframe.algebraic S).absolute.delta w = Coframe.wedge Q.x u) (i : Fin n) :
    (Coframe.algebraic S).Closed (Coframe.relativePart (u i)) ∧
      (P.kahler Q k).map ((FormalConnection.gauss A k).apply (Q.component i) v) =
        (P.ordinary.complex Q).groups.quotient (Coframe.relativePart (u i)) := by
  have hh := (P.ordinary.connecting Q).rule w u hc hd i
  exact ⟨hh.1,((P.kahler Q k).rule i v).trans (he ▸ hh.2)⟩

end Probe

end KEquiv

end
end SharpPeriods.FormalComparison
