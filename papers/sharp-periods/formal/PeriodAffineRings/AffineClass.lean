module

public import PeriodAffineRings.Equations
public import PeriodHartshorne.ClassPairing

@[expose] public section

/-!
# Realization of the coordinate algebras

The regular functions associated to ring elements
have polynomial representatives in the chosen
coordinates. These extensions satisfy the ring
identities on the fibers, including singular ones.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes SharpPeriods.Volumes SharpPeriods.Stokes.Description
open SharpPeriods.Hartshorne
open scoped Classical

namespace SharpPeriods.AffineRings.Layout

variable {G : Diagram.Shape} {K : Type} [CommRing K] [Algebra ℂ K]
    {R : Algebras G K} [∀ i, Algebra ℂ (R.ring i)] [∀ i, IsScalarTower ℂ K (R.ring i)]
    (E : Layout R) (i : G.Node) (b : R.ring i) (t : E.base.Ambient)

def value (z : RealSpace (E.base.dim+(E.space i).dim)) := (E.space i).value b (suffix z)

omit [∀ i, IsScalarTower ℂ K (R.ring i)] in
theorem value_at (x : (E.space i).Ambient) : slice (E.value i) t b x = (E.space i).value b x := by
  simp only [Hartshorne.slice,value,suffix_append]

theorem place_fiber {x : RealSpace (E.coords.dim i)} (h : x ∈ range (E.coords.place t i)) :
    x ∈ E.fiber i t := by rwa [E.range_place] at h

def reads : Reads K (R.ring i) (range (E.coords.place t i)) (slice (E.value i) t) where
  point x hx := ((E.space i).point (E.place_fiber i t hx).1).toRingHom
  agrees x hx b := ((E.space i).point_value _ _).trans (E.value_at _ _ _ _).symm
  base x hx y hy a := by
    rw [value_at,value_at]
    have he {u} (hu : u ∈ E.fiber i t) :
        (E.space i).value (algebraMap K (R.ring i) a) u = E.base.value a t :=
      E.base.base_value _ _ _ _ hu a
    rw [he (E.place_fiber _ _ hx),he (E.place_fiber _ _ hy)]
  smooth x _ b := ⟨(E.space i).value b,((E.space i).polynomial b).smooth.contDiffAt,
    Filter.Eventually.of_forall fun _ _ => (E.value_at _ _ _ _).symm⟩

variable (hw : Constant R)

def realize : Realization E.coords R univ where
  value := E.value
  reads u _ j := E.reads j u
  zero u _ j b hb x := by
    rw [value_at]
    exact (E.space j).vanishes x.property.1 hb
  weight u _ i j e x := by
    rw [value_at,Algebras.scalar,hw,← IsScalarTower.algebraMap_apply ℂ K (R.ring j)]
    exact ((E.space j).point_value x.property.1 _).symm.trans (((E.space j).point x.property.1).commutes _)
  arrows u _ i j e b x := by
    rw [value_at,value_at]
    exact (E.space i).pre_value (E.space j) ((R.map i j e).restrictScalars ℂ) b x.property.1

theorem semialgebraic : (E.realize hw).Semialgebraic :=
  fun i b => (((E.space i).polynomial b).copy (Copy.right ..)).semi

end SharpPeriods.AffineRings.Layout

end

/-!
## The graph theorem for finite-type affine rings

A completed algebraic class on the base determines
a period for every scalar continuation on a cut
domain. No choice of a smooth diagram or a
logarithmic connection is used.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes SharpPeriods.Hartshorne SharpLN.Filtration
open scoped Classical

namespace SharpPeriods.AffineRings.Layout

variable {G : Diagram.Shape} {K : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K]
    {R : Algebras G K} [∀ i, Algebra ℂ (R.ring i)] [∀ i, IsScalarTower ℂ K (R.ring i)]
    (E : Layout R) (hw : Constant R) (hc : R.Cancel) {k b m N r : ℕ} (c : R.Cohomology k)

def presentation := Hartshorne.presentation (E.geometry hw hc k) (E.realize hw) Subset.rfl c

def pairing := (E.presentation hw hc c).pairing

theorem unique (t : E.base.Ambient) : ∃! v : (E.bundle.fiber t).H k → ℂ,
    Evaluates (E.geometry hw hc k) (E.realize hw) c t v :=
  Hartshorne.unique _ _ Subset.rfl c (mem_univ _)

theorem evaluates (t : E.base.Ambient) :
    Evaluates (E.geometry hw hc k) (E.realize hw) c t ((E.pairing hw hc c).value t) :=
  Hartshorne.evaluates _ _ Subset.rfl c (mem_univ _)

variable {Z : Diagram.Branch b E.base.dim m N r}

theorem formal (he : Z.pairing = E.pairing hw hc c) : Formal Z :=
  Hartshorne.formal _ _ Subset.rfl c (E.semialgebraic hw) he (fun _ _ => mem_univ _)

theorem definable (he : Z.pairing = E.pairing hw hc c) {L : Assignment} (hL : Converse.Integrals L) :
    Converse.Def L Z.graph :=
  (E.formal hw hc c he).definable hL

theorem uniform : ∃ d, ∀ b m N r (Z : Diagram.Branch b E.base.dim m N r), Z.pairing = E.pairing hw hc c →
    Z.Price (Counts.upper 582 (max N d)) := by
  let P := E.presentation hw hc c
  obtain ⟨d,hd⟩ := P.bounds (E.semialgebraic hw)
  refine ⟨d,fun b m N r Z he => ?_⟩
  have hi : Given (resize Z d) := ⟨P,hd _ (le_max_right _ _),he,fun _ _ => mem_univ _⟩
  exact hi.price

end SharpPeriods.AffineRings.Layout