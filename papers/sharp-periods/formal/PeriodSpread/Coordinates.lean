module

public import PeriodSpread.Base

@[expose] public section

/-!
# Stability of the integral coordinate rings
-/

namespace SharpPeriods.Spread

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## The filter of rings containing finitely many prescribed elements
-/

section Event

open SharpPeriods.Lattice Descent Horizontal.Principal

variable (K : Type) [Field K]

/-- Eventually means once a fixed finite set of elements is
included. The rings need not exhaust the entire field. -/
def large : Filter (Subring K) where
  sets := {U | ∃ s : Set K, s.Finite ∧ ∀ S : Subring K, s ⊆ S → S ∈ U}
  univ_sets := ⟨∅,finite_empty,fun _ _ => mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨s,hs,h⟩ hk
    exact ⟨s,hs,fun S hS => hk (h S hS)⟩
  inter_sets := by
    rintro _ _ ⟨s,hs,h⟩ ⟨t,ht,g⟩
    exact ⟨s ∪ t,hs.union ht,fun S hS => ⟨h S (subset_union_left.trans hS),g S (subset_union_right.trans hS)⟩⟩

variable {K}

theorem includes {s : Set K} (h : s.Finite) : ∀ᶠ (S : Subring K) in large K, s ⊆ S := ⟨s,h,fun _ hs => hs⟩

theorem include_elem (a : K) : ∀ᶠ S in large K, a ∈ S :=
  (includes (finite_singleton a)).mono fun _ hs => hs rfl

theorem polynomial {I : Type} (p : MvPolynomial I K) :
    ∀ᶠ S in large K, ∃ q, MvPolynomial.map S.subtype q = p := by
  filter_upwards [includes p.coeffs.finite_toSet] with S h
  exact MvPolynomial.mem_range_map_iff_coeffs_subset.mpr (fun a ha => ⟨⟨a,h ha⟩,rfl⟩)

variable {n d : ℕ} [Algebra (FunctionField n) K] {D : Calculus K (Fin n)}
  (E : Descent.Basis (FunctionField n) K d) (h : Extends D ordinary)

include E h in
theorem exists_support {P : Subring K → Prop} (hp : ∀ᶠ S in large K, P S) : ∃ S, Supports D S ∧ P S := by
  obtain ⟨V,hv,hh⟩ := hp
  obtain ⟨S,hS,hV⟩ := base E h hv
  exact ⟨S,hS,hh S hV⟩

end Event

/-!
## Spreading standard smooth coordinates
-/

section Local

open SharpPeriods.Lattice Arithmetic

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

/-- A finite presentation with étale coordinate functions.
The defining equations may appear as zero entries of `chart`. -/
structure Local where
  patch : Gauss.Coordinates K R
  scalar : ∀ a, patch.poly (MvPolynomial.C a) = algebraMap K R a
  onto : Function.Surjective patch.poly

namespace Local

variable {K R} (P : Local K R) (S : Subring K)

def map := P.patch.poly.comp (MvPolynomial.map S.subtype)

def entry := (P.map S).range

theorem contains : MapsTo (algebraMap K R) S (P.entry S) := by
  intro x hx
  refine ⟨MvPolynomial.C (⟨x,hx⟩ : S),?_⟩
  simp only [map,RingHom.comp_apply,MvPolynomial.map_C,P.scalar]
  rfl

def coord (i : Fin P.patch.m) := P.patch.poly (MvPolynomial.X i)

theorem coord_mem (i : Fin P.patch.m) : P.coord i ∈ P.entry S :=
  ⟨MvPolynomial.X i,congrArg P.patch.poly (MvPolynomial.map_X _ i)⟩

def eval : MvPolynomial (Fin P.patch.m) S →+* (P.entry S) := (P.map S).rangeRestrict

theorem eval_const (c : S) : ((P.eval S (MvPolynomial.C c) : P.entry S) : R) = algebraMap K R c := by
  change P.patch.poly (MvPolynomial.map S.subtype _) = _
  rw [MvPolynomial.map_C,P.scalar]
  rfl

theorem entry_le {V : Subring R} (h : MapsTo (algebraMap K R) S V) (hi : ∀ i, P.coord i ∈ V) : P.entry S ≤ V := by
  rintro _ ⟨x,rfl⟩
  refine Arithmetic.eval_inside (P.map S) V (fun c => ?_) (fun i => ?_) x
  · rw [map,RingHom.comp_apply,MvPolynomial.map_C,P.scalar]
    exact h c.2
  · rw [map,RingHom.comp_apply,MvPolynomial.map_X]
    exact hi i

theorem element (x : R) : ∀ᶠ S in large K, x ∈ P.entry S := by
  obtain ⟨p,rfl⟩ := P.onto x
  filter_upwards [polynomial p] with S hs
  obtain ⟨q,hq⟩ := hs
  exact ⟨q,congrArg P.patch.poly hq⟩

def Good := (∀ i, ∃ q, MvPolynomial.map S.subtype q = P.patch.chart i) ∧
  ∃ b ∈ P.entry S, (Arithmetic.jacobian P.patch.poly P.patch.chart).det * b = 1

theorem good : ∀ᶠ S in large K, P.Good S := by
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp P.patch.unit
  filter_upwards [eventually_all.mpr (fun i => polynomial (P.patch.chart i)),P.element b] with S h h'
  exact ⟨h,b,h',hb⟩

end Local

end Local

/-!
## The ordinary test on an integral chart
-/

section Etale

open SharpPeriods.Lattice Arithmetic

namespace Local

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {P : Local K R} {S : Subring K} (h : P.Good S)

def Good.chart (i : Fin P.patch.m) := (h.1 i).choose

theorem Good.chart_eq (i : Fin P.patch.m) : MvPolynomial.map S.subtype (h.chart i) = P.patch.chart i :=
  (h.1 i).choose_spec

theorem Good.jac :
    (P.entry S).subtype.mapMatrix (Arithmetic.jacobian (P.eval S) h.chart) =
      Arithmetic.jacobian P.patch.poly P.patch.chart := by
  ext i j
  change P.patch.poly (MvPolynomial.map S.subtype (MvPolynomial.pderiv j (h.chart i))) = _
  rw [← MvPolynomial.pderiv_map,h.chart_eq]
  rfl

def Good.integral : Gauss.Coordinates S (P.entry S) where
  m := P.patch.m
  poly := P.eval S
  chart := h.chart
  unit := by
    obtain ⟨b,hb,he⟩ := h.2
    refine isUnit_iff_exists_inv.mpr ⟨⟨b,hb⟩,Subtype.ext ?_⟩
    change (P.entry S).subtype (Arithmetic.jacobian (P.eval S) h.chart).det * b = 1
    rw [RingHom.map_det,h.jac,he]
  generates T ht _ := by
    refine top_unique fun x _ => ?_
    obtain ⟨y,rfl⟩ := (P.map S).rangeRestrict_surjective x
    exact ht y

variable {H : Type} {D : Calculus K H} (i : H) (U : RingDerivative R)
  (hs : Supports D S) (hu : MapsTo U.op (P.entry S) (P.entry S))
  (hc : ∀ a : K, U.op (algebraMap K R a) = algebraMap K R (D.diff i a))
  (ht : ∀ j, U.op (U.op (P.patch.poly (P.patch.chart j))) = 0)

include h hs hc ht in
theorem Good.ordinary : Cartan.OrdinaryTest (U.restrict (P.entry S) hu) := by
  apply Cartan.horizontal_of_coordinates _ h.integral
  · intro Z _ f E he
    let G := (P.eval S).comp MvPolynomial.C
    have hg : ∀ c, (U.restrict (P.entry S) hu).op (G c) = G ((Descent.restricted (hs.stable i)).op c) := by
      intro c
      apply Subtype.ext
      change U.op ((P.eval S (MvPolynomial.C c)).val) = (P.eval S (MvPolynomial.C _)).val
      rw [P.eval_const,P.eval_const,hc]
      rfl
    refine hs.ordinary i Z (f.comp G) E (fun c hh => he (G c) ?_)
    rw [hg,hg,hh,map_zero]
  · intro j
    change Fin P.patch.m at j
    apply Subtype.ext
    change U.op (U.op (P.patch.poly (MvPolynomial.map S.subtype (h.chart j)))) = 0
    rw [h.chart_eq,ht]

end Local

end Etale

/-!
## Stability of the integral coordinate rings
-/

section Map

open SharpPeriods.Lattice
open scoped Classical

namespace Local

variable {K R T : Type} [Field K] [CommRing R] [CommRing T] [Algebra K R] [Algebra K T]
  (P : Local K R) (Q : Local K T) (S : Subring K) (f : R →+* T) (D : RingDerivative R)

def preserved : Subring R where
  carrier := {a | a ∈ P.entry S ∧ D.op a ∈ P.entry S}
  zero_mem' := ⟨(P.entry S).zero_mem,by rw [map_zero]; exact (P.entry S).zero_mem⟩
  one_mem' := ⟨(P.entry S).one_mem,by rw [D.one]; exact (P.entry S).zero_mem⟩
  add_mem' ha hb := ⟨(P.entry S).add_mem ha.1 hb.1,by rw [map_add]; exact (P.entry S).add_mem ha.2 hb.2⟩
  neg_mem' ha := ⟨(P.entry S).neg_mem ha.1,by rw [map_neg]; exact (P.entry S).neg_mem ha.2⟩
  mul_mem' ha hb := ⟨(P.entry S).mul_mem ha.1 hb.1,by
    rw [D.product]
    exact (P.entry S).add_mem ((P.entry S).mul_mem ha.2 hb.1) ((P.entry S).mul_mem ha.1 hb.2)⟩

theorem preserve :
    ∀ᶠ U in large K, (∀ a ∈ U, D.op (algebraMap K R a) ∈ P.entry U) → MapsTo D.op (P.entry U) (P.entry U) := by
  filter_upwards [eventually_all.mpr (fun i => P.element (D.op (P.coord i)))] with U hu h
  have ht : P.entry U ≤ P.preserved U D :=
    P.entry_le U (fun a ha => ⟨P.contains U ha,h a ha⟩) (fun i => ⟨P.coord_mem U i,hu i⟩)
  exact fun _ hx => (ht hx).2

theorem restriction (h : ∀ a, f (algebraMap K R a) = algebraMap K T a) :
    ∀ᶠ U in large K, MapsTo f (P.entry U) (Q.entry U) := by
  filter_upwards [eventually_all.mpr (fun i => Q.element (f (P.coord i)))] with U hu
  refine P.entry_le U (V := (Q.entry U).comap f) (fun a ha => ?_) hu
  change f (algebraMap K R a) ∈ Q.entry U
  rw [h]
  exact Q.contains U ha

end Local

end Map

end
end SharpPeriods.Spread
