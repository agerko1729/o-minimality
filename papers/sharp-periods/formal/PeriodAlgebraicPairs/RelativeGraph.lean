module

public import PeriodAlgebraicPairs.Dual
public import PeriodCech.Continuation

@[expose] public section

/-!
# Pairing completed forms with ordinary relative homology

Augmentation identifies ordinary classes with
cycles in the Čech complex. Pullback along any
path preserves this identification.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Cycles.Chains
open scoped Classical TensorProduct

namespace SharpPeriods.AlgebraicPairs

variable {m a k d : ℕ} {X : Type} [TopologicalSpace X] {B : Transport.Bundle (RealSpace a) X}
    {U V : Set (RealSpace a)} {F : Cech.Family B U m} {D : Diagram.Bundle (Cech.shape m) (RealSpace a)}
    (P : F.Realization D) (T : Diagram.Geometry D k d)
    {K : Type} [CommRing K] {R : Hartshorne.Algebras (Cech.shape m) K}
    (M : Hartshorne.Realization T.coords R V) (hV : V ⊆ T.valid) (hU : U ⊆ V) (c : R.Cohomology k)

def values : Cech.Values a X where
  bundle := B
  used := U
  count := m
  family := F
  diagram := D
  realization := P
  dimension := k
  value := Hartshorne.readClass T M hV c
  linear _ ht := T.linear _ (hV (hU ht)) ((Hartshorne.presentation T M hV c).evaluates (hU ht))

def ordinary := (values P T M hV hU c).ordinary

variable {t : RealSpace a} (ht : t ∈ U)

def Computes (u : (Transport.singular k).obj (B.fiber t) →ₗ[ℂ] ℂ) :=
  Hartshorne.Evaluates T M c t (fun x => u (P.equiv k ht x))

theorem agrees (x : (D.fiber t).H k) :
    (ordinary P T M hV hU c).value t (P.equiv k ht x) = Hartshorne.readClass T M hV c t x :=
  (values P T M hV hU c).agrees ht x

theorem computes : Computes P T M c ht ((ordinary P T M hV hU c).value t) := by
  unfold Computes
  exact (congrArg (Hartshorne.Evaluates T M c t) (funext (agrees P T M hV hU c ht))).mpr
    (Hartshorne.evaluates T M hV c (hU ht))

include hV hU in
theorem unique : ∃! u : (Transport.singular k).obj (B.fiber t) →ₗ[ℂ] ℂ, Computes P T M c ht u := by
  refine ⟨(ordinary P T M hV hU c).value t,computes P T M hV hU c ht,fun y hy => ?_⟩
  have he := (Hartshorne.unique T M hV c (hU ht)).unique hy (Hartshorne.evaluates T M hV c (hU ht))
  exact (values P T M hV hU c).unique ht y (congrFun he)

include hV hU in
theorem fiber_map [Algebra K ℂ] (hK : M.Over (algebraMap K ℂ) t) :
    ∃! u : (ℂ ⊗[K] R.Cohomology k) →ₗ[ℂ] Module.Dual ℂ ((Transport.singular k).obj (B.fiber t)),
      ∀ z, Computes P T M z ht (u (1 ⊗ₜ[K] z)) := by
  let f : R.Cohomology k → Module.Dual ℂ ((Transport.singular k).obj (B.fiber t)) := fun z => (ordinary P T M hV hU z).value t
  obtain ⟨u,hu,huniq⟩ := Hartshorne.tensor_dual T M hV (hU ht) hK (P.equiv k ht) f
    (fun z => agrees P T M hV hU z ht)
  refine ⟨u,fun z => ?_,fun v hv => huniq _ (fun z x => ?_)⟩
  · unfold Computes
    rw [funext (hu z)]
    exact Hartshorne.evaluates T M hV z (hU ht)
  have he := (unique P T M hV hU z ht).unique (hv z) (computes P T M hV hU z ht)
  exact (DFunLike.congr_fun he _).trans (agrees P T M hV hU z ht x)

end SharpPeriods.AlgebraicPairs

end

/-!
## Graphs of relative algebraic periods

The charge includes the finite first jets on
the Čech diagram. Travel of ordinary classes
introduces no additional complexity.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Boxes SharpLN.Filtration
open scoped Classical

namespace SharpPeriods.AlgebraicPairs

variable {b a m N r : ℕ} {Z : Branch b a m N r} {L : Assignment}

def Certified (C : Diagram.DataClass) : DataClass := fun {_ a _ _ _} Z =>
  ∃ (V : Cech.Values a Z.Space) (h : Z.pairing = V.ordinary) (hv : ∀ y ∈ Z.domain, suffix y ∈ V.used),
    C (Cech.asDiagram Z V h hv)

def Formal : DataClass := Certified Hartshorne.Formal
def Given : DataClass := Certified Hartshorne.Given

theorem Formal.definable (h : Formal Z) (hL : Converse.Integrals L) : Converse.Def L Z.graph := by
  obtain ⟨_,_,_,hf⟩ := h
  exact hf.definable hL

theorem included (K : ℕ → ℕ) (hL : Converse.Integrals L) :
    Converse.Included (Periods Formal K) L := Converse.periods_included K (fun _ _ _ _ _ _ h => h.definable hL)

theorem Given.price (h : Given Z) : Z.Price (Counts.upper 582 N) := by
  obtain ⟨_,_,_,hf⟩ := h
  exact hf.price

theorem Formal.price (h : Formal Z) : ∃ n, Z.Price (Counts.upper 582 n) := by
  obtain ⟨_,_,_,hf⟩ := h
  exact hf.price

attribute [local irreducible] Counts.upper periodFormat

theorem periods_of {K : ℕ → ℕ} (hp : Primrec K) (hm : Monotone K)
    (hk : ∀ n, Counts.upper 582 n ≤ K n) : Conclusion Given K := by
  refine conclusion hp hm (fun N => ?_) (fun _ _ _ N _ _ ⟨_,_,_,he⟩ => he.price.widen (hk N))
  exact (by omega : N+1 ≤ 2^20+N) |>.trans ((Counts.initial _ N).trans (hk N))

theorem periods_small : Conclusion Given (Counts.upper 582) :=
  periods_of (Counts.upper_pr _) (Counts.upper_mono _) (fun _ => le_rfl)

theorem periods : Conclusion Given periodFormat :=
  periods_of periodFormat_primrec periodFormat_mono (fun n => Counts.budget (by omega : 582 ≤ 2^20+n))

variable {l k d : ℕ} {B : Transport.Bundle (RealSpace a) Z.Space} {U V : Set (RealSpace a)}
    {F : Cech.Family B U l} {D : Diagram.Bundle (Cech.shape l) (RealSpace a)}
    (P : F.Realization D) (T : Diagram.Geometry D k d)
    {K : Type} [CommRing K] {R : Hartshorne.Algebras (Cech.shape l) K}
    (M : Hartshorne.Realization T.coords R V) (hV : V ⊆ T.valid) (hU : U ⊆ V) (c : R.Cohomology k)
    (he : Z.pairing = ordinary P T M hV hU c) (hs : ∀ y ∈ Z.domain, suffix y ∈ U)

include he hs in
theorem formal (hh : M.Semialgebraic) : Formal Z :=
  ⟨values P T M hV hU c,he,hs,Hartshorne.formal T M hV c hh rfl fun y hy => hU (hs y hy)⟩

include he hs in
theorem given (hc : (Hartshorne.presentation T M hV c).Bounded N) : Given Z :=
  ⟨values P T M hV hU c,he,hs,Hartshorne.presentation T M hV c,hc,rfl,fun y hy => hU (hs y hy)⟩

end SharpPeriods.AlgebraicPairs