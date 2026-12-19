module

public import PeriodLogComparison.Horizontal
public import PeriodLogComparison.Local
public import PeriodLogComparison.Localization

@[expose] public section

/-!
# The canonical ordinary diagram complementary to the boundary
-/

namespace SharpPeriods.LogComparison

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## The complementary open in a logarithmic diagram
-/

section Open

open Cartan Spread SharpPeriods.Lattice
open scoped Classical

variable {K J H : Type} [Field K] [Fintype J] [Fintype H] {B : Index J} {R S : J → Type}
  [∀ j, CommRing (R j)] [∀ j, CommRing (S j)] [∀ j, Algebra K (R j)] [∀ j, Algebra K (S j)]
  (T : Family K B R) (U : Family K B S)

/-- The target is the complement of the boundary, chart by chart. -/
structure Open where
  map : ∀ j, R j →ₐ[K] S j
  natural : ∀ {i j} (g : B.below i j), (U.map g).comp (map i) = (map j).comp (T.map g)
  chart : ∀ j, Chart (T.patch j) (U.patch j) (map j)

namespace Open

variable {T U} (F : Open T U) {D : Calculus K H} (h : Commuting D)

omit [Fintype H] in
theorem comp {i j : J} (g : B.below i j) :
    (T.patch i).Compatible (U.patch j) D ((U.map g).comp (F.map i)) := by
  have hu (b : (T.patch i).Index) : IsUnit ((U.map g) (F.map i ((T.patch i).weight b))) :=
    ((F.chart i).unit b).map (U.map g)
  exact ⟨fun b => (hu b).isRegular.left,fun _ b => (hu b).dvd⟩

def transformation : Natural (T.data h) (U.data h) where
  map j := (F.chart j).absolute D
  closed j := ((F.chart j).preserves.compatible _ _ D _).closed h
  natural {i j} g := by
    have hc := F.comp (D := D) g
    have hd := hc
    rw [F.natural] at hd
    change (U.compatible (D := D) g).transition.compose ((F.chart i).preserves.compatible _ _ D _).transition =
      ((F.chart j).preserves.compatible _ _ D _).transition.compose (T.compatible (D := D) g).transition
    rw [Smooth.Compatible.composition _ _ hc,Smooth.Compatible.composition _ _ hd]
    congr 1
    exact F.natural g

theorem horizontal : (F.transformation h).Horizontal (K := K) where
  adapted j := ((F.chart j).preserves.compatible _ _ D _).adapted
  scalar j := (F.map j).commutes

def relative := Natural.Horizontal.rel (T.absolute h) (U.absolute h) (F.horizontal h)

theorem faithful : Function.Injective (F.relative h).pull :=
  fun _ _ he => funext fun j => (F.chart j).faithful D (congrFun he j)

theorem reduction [CharZero K] : (F.relative h).Local :=
  fun j _ _ hw he hd => (F.chart j).reduce h hw he hd

def induced := Natural.Horizontal.map (T.absolute h) (U.absolute h) (F.horizontal h)

theorem rule (i : H) (x : (T.absolute h).groups.Cohomology) :
    F.induced h ((T.connection h).op i x) = (U.connection h).op i (F.induced h x) :=
  Natural.Horizontal.rule _ _ _ _ _

variable [CharZero K]

theorem bijective : Function.Bijective (F.induced h) :=
  Natural.Horizontal.bijective _ _ _ (F.reduction h) (F.faithful h)

def equivalence := LinearEquiv.ofBijective (F.induced h) (F.bijective h)

variable {n : ℕ} {E : Calculus K (Fin n)} (u : Commuting E)

include F in
theorem origin (hg : Mixed.Origin (T.connection u)) : Mixed.Origin (U.connection u) :=
  (Mixed.Hom.mk (F.induced u) (F.rule u)).image (F.bijective u).2 hg

end Open

end Open

/-!
## Constructing the diagram of ordinary affine opens
-/

section Build

open Spread
open scoped Classical

variable {K J : Type} [Field K] [Fintype J] {B : Cartan.Index J} {R S : J → Type}
  [∀ j, CommRing (R j)] [∀ j, CommRing (S j)] [∀ j, Algebra K (R j)] [∀ j, Algebra K (S j)]
  (T : Family K B R)

def Regular := ∀ j i, IsLeftRegular ((T.patch j).weight i)

def Principal (f : ∀ j, R j →ₐ[K] S j) := ∀ j, Proper.Localized (f j).toRingHom (factor (T.patch j))

namespace Principal

variable {T} {f : ∀ j, R j →ₐ[K] S j} (h : Principal T f)

def patch (j : J) := (affine (T.patch j) (f j) (h j)).choose

theorem ordinary (j : J) : (h.patch j).logarithmic = ∅ := (affine (T.patch j) (f j) (h j)).choose_spec

include h in
theorem unit (j : J) (i : (T.patch j).Index) : IsUnit (f j ((T.patch j).weight i)) :=
  isUnit_of_dvd_unit (map_dvd (f j) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) (h j).unit

include h in
theorem monomial (j : J) {x : R j} (he : x ∈ (T.patch j).monomials) : IsUnit (f j x) := by
  let M : Submonoid (R j) :=
    { carrier := {x | IsUnit (f j x)}
      one_mem' := by change IsUnit (f j 1); rw [map_one]; exact isUnit_one
      mul_mem' := fun {x y} hx hy => by change IsUnit (f j (x*y)); rw [map_mul]; exact IsUnit.mul hx hy }
  have hh : (T.patch j).monomials ≤ M := by
    refine Submonoid.closure_le.mpr ?_
    rintro u (hu|⟨i,rfl⟩)
    · exact (show IsUnit u from hu).map (f j)
    · exact h.unit j i
  exact hh he

variable {i j : J} (g : B.below i j)

include h in
theorem pull_unit : IsUnit (((f j).comp (T.map g)) (factor (T.patch i))) := by
  unfold factor
  rw [map_prod,IsUnit.prod_iff]
  intro a _
  by_cases e : a ∈ (T.patch i).logarithmic
  · rw [Smooth.weight,ite_eq_left e]
    exact h.monomial j ((T.preserves g a e).2)
  · rw [Smooth.weight,ite_eq_right e,map_one]; exact isUnit_one

include h in
theorem extension : ∃ w : S i →ₐ[K] S j, w.comp (f i) = (f j).comp (T.map g) := by
  let b := (f j).comp (T.map g)
  obtain ⟨k,hk⟩ := extend (h i) b.toRingHom (h.pull_unit g)
  have he (x) : k (f i x) = b x := RingHom.congr_fun hk x
  let v : S i →ₐ[K] S j :=
    { toRingHom := k
      commutes' x := by change k (algebraMap K (S i) x) = _; rw [← (f i).commutes,he,b.commutes] }
  exact ⟨v,AlgHom.ext he⟩

def map := (h.extension g).choose

theorem rule : (h.map g).comp (f i) = (f j).comp (T.map g) := (h.extension g).choose_spec

theorem comp {k : J} (b : B.below j k) : (h.map b).comp (h.map g) = h.map (B.trans _ _ _ g b) := by
  have he : ((h.map b).comp (h.map g)).comp (f i) = (h.map (B.trans _ _ _ g b)).comp (f i) := by
    rw [AlgHom.comp_assoc,h.rule,← AlgHom.comp_assoc,h.rule,AlgHom.comp_assoc,T.comp,h.rule]
  have hu := unique (h i) ((h.map b).comp (h.map g)).toRingHom (h.map (B.trans _ _ _ g b)).toRingHom
    (congrArg AlgHom.toRingHom he)
  exact AlgHom.ext (RingHom.congr_fun hu)

def family : Family K B S where
  patch := h.patch
  map g := h.map g
  comp g b := h.comp g b
  preserves g := by simp [Smooth.Preserves,h.ordinary]

def opens (r : Regular T) : Open T h.family := ⟨f,fun g => h.rule g,fun j => ⟨h.ordinary j,r j,h j⟩⟩

end Principal

end Build

/-!
## The canonical ordinary diagram complementary to the boundary
-/

section Canonical

open Spread SharpPeriods.Lattice
open scoped Classical

variable {K J : Type} [Field K] [Fintype J] {B : Cartan.Index J} {R : J → Type}
  [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] (T : Family K B R)

abbrev rings (j : J) := Localization.Away (factor (T.patch j))

def invert (j : J) : R j →ₐ[K] rings T j := IsScalarTower.toAlgHom K (R j) (rings T j)

theorem principal : Principal T (invert T) := fun j => localized (factor (T.patch j))

def openFamily : Family K B (rings T) := (principal T).family

variable {T}

def Regular.open (h : Regular T) : Open T (openFamily T) := (principal T).opens h

theorem Regular.rule (h : Regular T) (j : J) : h.open.map j = invert T j := rfl

theorem open_map {i j : J} (g : B.below i j) :
    ((openFamily T).map g).comp (invert T i) = (invert T j).comp (T.map g) := (principal T).rule g

def Regular.equivalence [CharZero K] {H : Type} [Fintype H] {D : Calculus K H}
    (h : Regular T) (d : Commuting D) :
    (T.absolute d).groups.Cohomology ≃ₗ[K] ((openFamily T).absolute d).groups.Cohomology :=
  h.open.equivalence d

theorem Regular.horizontal [CharZero K] {H : Type} [Fintype H] {D : Calculus K H}
    (h : Regular T) (d : Commuting D) (i : H) (x : (T.absolute d).groups.Cohomology) :
    h.equivalence d ((T.connection d).op i x) = ((openFamily T).connection d).op i (h.equivalence d x) :=
  h.open.rule d i x

theorem Regular.origin [CharZero K] {n : ℕ} {D : Calculus K (Fin n)}
    (h : Regular T) (d : Commuting D) (ht : Mixed.Origin (T.connection d)) :
    Mixed.Origin ((openFamily T).connection d) := h.open.origin d ht

end Canonical

end
end SharpPeriods.LogComparison
