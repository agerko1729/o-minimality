module

public import PeriodHartshorne.Formal
public import PeriodDiagramHomology
public import PeriodCech.Local

@[expose] public section

/-!
# Invariance under changes of lifts and exact forms

The class of the completed cocycle determines the
pairing. The primitive may itself be formal.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.DeRham SharpPeriods.Intrinsic
open scoped Classical

namespace SharpPeriods.Hartshorne

variable {G : Diagram.Shape} {a n k d : ℕ} {K : Type} [CommRing K]

namespace Algebras

variable (R : Algebras G K) (k : ℕ)

abbrev Cohomology := Diagram.System.Classes K R.Cochain (R.cycles k) (R.boundaries k)

def classOf : R.cycles k →ₗ[K] R.Cohomology k :=
  Diagram.System.Classes.mk K R.Cochain (R.cycles k) (R.boundaries k)

theorem surj : Function.Surjective (R.classOf k) :=
  Diagram.System.Classes.onto K R.Cochain (R.cycles k) (R.boundaries k)

theorem same {u v : R.cycles k} : R.classOf k u = R.classOf k v ↔ u.val-v.val ∈ R.boundaries k :=
  Diagram.System.Classes.mk_eq K R.Cochain (R.cycles k) (R.boundaries k)

theorem primitive {x : R.Cochain} (hx : x ∈ R.boundaries k) : ∃ y, R.diff y = x := by
  cases k with
  | zero =>
    change x = 0 at hx
    exact ⟨0,by rw [← D_eq,map_zero,hx]⟩
  | succ k =>
    obtain ⟨y,_,hy⟩ := hx
    exact ⟨y,(R.D_eq y).symm.trans hy⟩

def representative (x : R.Cohomology k) := (R.surj k x).choose

theorem class_representative (x : R.Cohomology k) : R.classOf k (R.representative k x) = x :=
  (R.surj k x).choose_spec

end Algebras

namespace Realization

variable {B : Diagram.Bundle G (RealSpace a)} {F : Diagram.Coordinates B} {R : Algebras G K} {U : Set (RealSpace a)}
    (M : Realization F R U) {t : RealSpace a} (ht : t ∈ U)
    {u v z : R.Cochain} {b c e : Representatives R}

include ht in
theorem cohomologous (hb : R.Represents u b) (hc : R.Represents v c) (he : R.Represents z e)
    (hq : ∀ n j, n+G.level j = k → u n j - v n j = R.diff z n j) :
    Cech.LocallyCohomologous t k (M.forms b) (M.forms c) (M.forms e) := by
  refine ⟨M.smooth ht b,M.smooth ht c,fun _ => M.smooth ht e,fun n j hj g x hg ha => ?_⟩
  rw [M.read ht _ _ hb,M.read ht _ _ hc,M.differential ht g x hg ha he,← map_sub,hq n j hj]

variable (T : Diagram.Geometry B k d) (A : Realization T.coords R U) (hv : U ⊆ T.valid)

include hv ht in
theorem invariant (hb : R.Represents u b) (hc : R.Represents v c) (hq : u-v ∈ R.boundaries k)
    {p q : (B.fiber t).H k → ℂ} (hp : (A.forms b).ambient.Evaluates t k p) (hq' : (A.forms c).ambient.Evaluates t k q) :
    p = q := by
  obtain ⟨z,hz⟩ := R.primitive k hq
  obtain ⟨e,he⟩ := R.representatives z
  have hi (n j) (_ : n+G.level j = k) : u n j-v n j = R.diff z n j := by rw [hz]; rfl
  exact Cech.Cohomologous.equal T (hv ht) (A.cohomologous ht hb hc he hi).realizes hp hq'

end Realization

end SharpPeriods.Hartshorne

end

/-!
## The period of an algebraic cohomology class

A class in the completed total complex determines
a unique pairing on each used fiber. The graph
statement for this pairing requires no choice
of representative from the caller.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.DeRham SharpPeriods.Intrinsic
open SharpPeriods.Boxes SharpLN.Filtration
open scoped Classical

namespace SharpPeriods.Hartshorne

variable {G : Diagram.Shape} {a b m k d N r : ℕ} {K : Type} [CommRing K]
    {B : Diagram.Bundle G (RealSpace a)} {R : Algebras G K} {U : Set (RealSpace a)}
    (T : Diagram.Geometry B k d) (M : Realization T.coords R U) (h : U ⊆ T.valid) (c : R.Cohomology k)

def presentation : Presentation a where
  shape := G
  bundle := B
  degree := k
  size := d
  geometry := T
  used := U
  valid := h
  base := K
  algebra := R
  realization := M
  form := (R.representative k c).val
  closed := R.isClosed (R.representative k c).2
  code := (R.representatives (R.representative k c).val).choose
  represents := (R.representatives (R.representative k c).val).choose_spec

def pairing := (presentation T M h c).pairing

variable {t : RealSpace a} (ht : t ∈ U)

def Evaluates (t : RealSpace a) (v : (B.fiber t).H k → ℂ) :=
  ∀ z : R.cycles k, R.classOf k z = c → ∀ w, R.Represents z.val w → (M.forms w).ambient.Evaluates t k v

include ht in
theorem evaluates : Evaluates T M c t ((pairing T M h c).value t) := by
  intro z hz w hw
  let P := presentation T M h c
  obtain ⟨q,hq,_⟩ := T.pairing t (h ht) _ (M.cocycle ht hw (R.isClosed z.2)).realizes
  have hs := (R.same k).mp ((R.class_representative k c).trans hz.symm)
  have he : P.pairing.value t = q :=
    Realization.invariant ht T M h P.represents hw hs (P.evaluates ht) hq
  change (M.forms w).ambient.Evaluates t k (P.pairing.value t)
  rw [he]
  exact hq

include h ht in
theorem unique : ∃! v : (B.fiber t).H k → ℂ, Evaluates T M c t v := by
  let P := presentation T M h c
  refine ⟨P.pairing.value t,evaluates T M h c ht,fun v hv => ?_⟩
  exact (P.existence ht).unique (hv _ (R.class_representative k c) _ P.represents) (P.evaluates ht)

include ht in
theorem functional : ∃ f : (B.fiber t).Betti k →ₗ[ℂ] ℂ, ∀ x,
    f ((B.fiber t).identify k x) = (pairing T M h c).value t x :=
  T.functional (h ht) ((presentation T M h c).evaluates ht)

variable {Z : Diagram.Branch b a m N r} {L : Assignment}

theorem formal (hs : M.Semialgebraic) (he : Z.pairing = pairing T M h c)
    (hu : ∀ y ∈ Z.domain, suffix y ∈ U) : Formal Z := ⟨presentation T M h c,hs,he,hu⟩

theorem definable (hs : M.Semialgebraic) (he : Z.pairing = pairing T M h c)
    (hu : ∀ y ∈ Z.domain, suffix y ∈ U) (hL : Converse.Integrals L) : Converse.Def L Z.graph :=
  (formal T M h c hs he hu).definable hL

end SharpPeriods.Hartshorne