module

public import PeriodLocalPeriods.Results
public import PeriodLocalPeriods.Gluing
public import PeriodLocalPeriods.Changes

@[expose] public section

/-!
# Periods of arbitrary Zariski sheaf sections on the parameter space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

/-! ## The language of periods of Zariski sheaf sections -/

section Generators

open TopologicalSpace SharpLN.LN SharpLN.Filtration Converse
namespace LocalClass

/-- Genuine sections of the Zariski sheaf on the base.
Chart tests describe the parameter incidence and branch cuts. -/
inductive Generated (J : ℕ → ℕ) : Assignment
  | graph {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X}
    [LocallyOfFiniteType p.left] [IsSeparated p.left] [QuasiCompact p.left] [IsClosedImmersion f.left]
    {I : Type} [Fintype I] {k b m : ℕ} {A : Sections p f k I} [∀ i, IsOpenImmersion (A.patch i).enter.left]
    {V : Opens S.left} (z : Section p f k V) (h : Covers z A) (Z : Branch A b m) :
      Generated J (b+m) Z.graph (Z.format J) Z.degree

theorem included (J : ℕ → ℕ) {L : Assignment} (hl : Integrals L) : Included (Generated J) L := by
  apply of_atoms
  intro n X F D h
  cases h with | graph _ _ Z => exact Z.definable hl

/-- Passing to sheaf sections preserves the exact generator
and its two labels. -/
theorem extends_local {J : ℕ → ℕ} {n F D : ℕ} {X : Set (RealSpace n)}
    (h : LocalPeriods.Generated J n X F D) : Generated J n X F D := by
  cases h with
  | graph Z h =>
    obtain ⟨z,hz,_⟩ := section_of_agreement _ h
    exact .graph z hz Z

variable (J : ℕ → ℕ) (L : Assignment)

theorem contains (h : Included (Generated J) L) : Included (LocalPeriods.Generated J) L :=
  of_atoms (fun _ _ _ _ hZ => h.atom (extends_local hZ))

theorem period_language : Included (Generated J) L ↔ Integrals L :=
  ⟨fun h => (LocalPeriods.period_language J L).mp (contains J L h),included J⟩

theorem same_sets (H : ℕ → ℕ) (n : ℕ) (X : Set (RealSpace n)) :
    Def (Generated J) X ↔ Def (LocalPeriods.Generated H) X := by
  have hs : Integrals (Generated J) := (period_language J _).mp (fun _ _ h => h)
  exact ⟨included J (LocalPeriods.integrals H) n X,LocalPeriods.included H hs n X⟩

theorem scope : Common.Scope (Generated J) :=
  (LocalPeriods.scope J).of_equivalent (fun n X => (same_sets J J n X).mpr)
    (fun n X => (same_sets J J n X).mp)

theorem filtration : FullConclusion (Generated J) := full (scope J)

theorem between (h : Included (Generated J) L) (g : Included L Boxes.Leaves) : FullConclusion L :=
  LocalPeriods.between (LocalPeriods.included J ((period_language J L).mp h)) g

end LocalClass

end Generators

/-! ## Local algebraic classes and parameter tests in unrelated charts -/

section Presentations

open TopologicalSpace SharpLN.LN SharpLN.Filtration Converse Boxes
namespace LocalClass

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X}
  [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  {k : ℕ} {V : Opens S.left} (z : Section p f k V)
  {b : ℕ} {D : Set (RealSpace b)} (u : C(D,Point S)) (hu : ∀ x, origin (u x) ∈ V)
  {α : Type} (l : RealSpace b → α) (hl : Semialgebraic u l)

/-- Cuts on a finite algebraic presentation, in coordinates
adapted to the section. -/
structure Incidence where
  I : Type
  [finite : Fintype I]
  A : Sections p f k I
  [opened : ∀ i, IsOpenImmersion (A.patch i).enter.left]
  covers : Covers z A
  tests : ∀ i, Finset (RPoly (b+(A.atlas i).slots))
  cuts : ∀ i, CutDomain (tests i) ((A.atlas i).incidence u) (l ∘ initial)

attribute [instance] Incidence.finite Incidence.opened

include hl in
theorem present (hV : IsCompact (V : Set S.left)) : Nonempty (Incidence z u l) := by
  obtain ⟨I,hI,A,ho,ha⟩ := represented_by z hV
  let _ := hI
  let _ := ho
  let F : I → Frame S := fun i => ⟨A.patch i,(A.atlas i).coordinates⟩
  choose t ht using fun i => hl.any_frame (F i)
  exact ⟨⟨I,A,ha,t,fun i => (ht i).cuts⟩⟩

variable {z u l} (C : Incidence z u l) (v : RealSpace b → ℂ)

def Along := Continued u (l ∘ Subtype.val) (values z) (v ∘ Subtype.val)

def Incidence.branch (hv : Along (z := z) (u := u) (l := l) v) : Branch C.A b 2 where
  Label := α
  label := l
  domain := D
  base := u
  covers x := C.covers.support.superset (hu x)
  extra _ := 0
  tests := C.tests
  cuts := C.cuts
  output := Cycles.coord
  coordinates := le_rfl
  values := values z
  glues := C.covers.agrees
  scalar := v
  continued := hv

def graph (D : Set (RealSpace b)) (v : RealSpace b → ℂ) := Cycles.mapGraph D (fun x i => Cycles.coord i (v x))

include hu in
theorem Incidence.generates [QuasiCompact p.left] (J : ℕ → ℕ) (hv : Along (z := z) (u := u) (l := l) v) :
    Generated J (b+2) (graph D v) ((C.branch hu v hv).format J) ((C.branch hu v hv).degree) :=
  .graph z C.covers (C.branch hu v hv)

include hu hl in
/-- Definability directly from an arbitrary local algebraic
section and a parameterization given in unrelated charts. -/
theorem definable (hV : IsCompact (V : Set S.left)) (hv : Along (z := z) (u := u) (l := l) v)
    {L : Assignment} (hL : Integrals L) : Def L (graph D v) := by
  obtain ⟨P⟩ := present z u l hl hV
  exact (P.branch hu v hv).definable hL

end LocalClass

end Presentations

/-! ## Dependence on the underlying algebraic presentation -/

section Bounds

open TopologicalSpace SharpLN SharpLN.LN SharpLN.Filtration Converse Boxes
namespace LocalClass

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X}
  [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  {k : ℕ} {V : Opens S.left} {z : Section p f k V}
  {b : ℕ} {D : Set (RealSpace b)} {u : C(D,Point S)} (hu : ∀ x, origin (u x) ∈ V)
  {α : Type} {l : RealSpace b → α} (C : Incidence z u l)

def Incidence.budget := max (b+2) (Finset.univ.sup (fun i : C.I =>
  max (b+(C.A.atlas i).slots+2) ((C.A.atlas i).bound (C.A.sectionAt i))))

def Incidence.degree := ∑ i, testBudget (C.tests i)

def restriction (D : Set (RealSpace b)) (v : RealSpace b → ℂ) (g : RPoly (b+2)) :=
  {x | x ∈ D ∧ MvPolynomial.eval (Fin.append x (fun i => Cycles.coord i (v x))) g = 0}

variable {K G : ℕ → ℕ} {B L : Assignment}

def Estimate (B : Assignment) (G : ℕ → ℕ) (D : Set (RealSpace b)) (v : RealSpace b → ℂ) (F d : ℕ) :=
  B (b+2) (graph D v) F d ∧ ∀ (g : RPoly (b+2)) e, g.totalDegree ≤ e →
    b₀ (restriction D v g) ≤ (↑((d+e+2)^G F) : ℕ∞)

include hu in
theorem Incidence.estimate (h : Bounds B G K) (hs : Common.Sharp L B G) (hm : Monotone K) (hk : C.budget ≤ K C.budget)
    {v : RealSpace b → ℂ} (hv : Along (z := z) (u := u) (l := l) v) :
    Estimate B G D v (K C.budget) C.degree :=
  (h.unquantified (C.branch hu v hv) hs hm hk (fun _ => rfl)).2

attribute [local irreducible] Counts.upper periodFormat

include hu in
/-- The constants may depend on the local algebraic representatives
and the parameter cuts but are independent of the Betti classes,
the scalar branches and all test polynomial coefficients in the
zero-set estimate. -/
theorem uniform (h : Bounds B G periodFormat) (hs : Common.Sharp L B G)
    (hV : IsCompact (V : Set S.left)) (hl : Semialgebraic u l) :
    ∃ N d, ∀ v, Along (z := z) (u := u) (l := l) v → Estimate B G D v (periodFormat N) d := by
  obtain ⟨P⟩ := present z u l hl hV
  have hn : P.budget ≤ periodFormat P.budget := (by omega : P.budget ≤ 2^20+P.budget) |>.trans
    ((Counts.initial 582 _).trans (Counts.budget (by omega : 582 ≤ 2^20+P.budget)))
  exact ⟨P.budget,P.degree,fun _ hv => P.estimate hu h hs periodFormat_mono hn hv⟩

end LocalClass

end Bounds

/-! ## A quasi-compact open around the parameter image -/

section Small

open TopologicalSpace SharpLN.LN
namespace Semialgebraic

variable {S : Space} {V : Opens S.left} {b : ℕ} {D : Set (RealSpace b)} {u : C(D,Point S)}
  {α : Type} {l : RealSpace b → α}

theorem compact_patch (P : Frame S) : IsCompact ((V : Set S.left) ∩ range P.patch.enter.left) := by
  let _ : IsNoetherianRing P.patch.ring := isNoetherianRing_of_surjective _ _ P.frame.π.toRingHom P.frame.onto
  let _ : NoetherianSpace (affine P.patch.ring).left := inferInstanceAs (NoetherianSpace (PrimeSpectrum P.patch.ring))
  rw [← image_preimage_eq_inter_range]
  exact (NoetherianSpace.isCompact _).image P.patch.enter.left.continuous

/-- The image of any finite semialgebraic chart description
lies in a quasi-compact open of the section's domain.
The full domain and base need not be quasi-compact. -/
theorem compact_open (h : Semialgebraic u l) (hu : ∀ x, origin (u x) ∈ V) :
    ∃ W : Opens S.left, W ≤ V ∧ IsCompact (W : Set S.left) ∧ ∀ x, origin (u x) ∈ W := by
  obtain ⟨I,hI,P,hP,_⟩ := h
  let _ := hI
  let U (i) := (V : Set S.left) ∩ range (P i).patch.enter.left
  have ho i : IsOpen (U i) := V.isOpen.inter (IsOpenImmersion.isOpen_range _)
  refine ⟨⟨⋃ i,U i,isOpen_iUnion ho⟩,iUnion_subset (fun _ => inter_subset_left),
    isCompact_iUnion (fun i => compact_patch (P i)),fun x => ?_⟩
  obtain ⟨i,t,ht⟩ := hP x
  exact mem_iUnion.mpr ⟨i,hu x,origin t,congrArg origin ht⟩

end Semialgebraic

end Small

/-! ## Arbitrary algebraic sections and scalar continuations -/

section Global

open TopologicalSpace SharpLN SharpLN.LN SharpLN.Filtration Converse Boxes
namespace LocalClass

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X}
  [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  {k : ℕ} {V W : Opens S.left} {z : Section p f k V}
  {b : ℕ} {D : Set (RealSpace b)} {u : C(D,Point S)} (hu : ∀ x, origin (u x) ∈ V)
  {α : Type} {l : RealSpace b → α} (hl : Semialgebraic u l) {v : RealSpace b → ℂ}

theorem Along.restrict (h : Along (z := z) (u := u) (l := l) v) (i : W ≤ V) (hw : ∀ x, origin (u x) ∈ W) :
    Along (z := LocalClass.restrict z i) (u := u) (l := l) v := by
  intro x
  obtain ⟨a,ha⟩ := h x
  refine ⟨a,fun y γ hγ => ?_⟩
  obtain ⟨c,hc,he⟩ := ha y γ hγ
  exact ⟨c,hc,(DFunLike.congr_fun (restrict_value z i _ (hw y)) c).trans he⟩

include hu hl

theorem generates [QuasiCompact p.left] (J : ℕ → ℕ) (h : Along (z := z) (u := u) (l := l) v) :
    ∃ F d, Generated J (b+2) (graph D v) F d := by
  obtain ⟨W,i,hc,hw⟩ := hl.compact_open hu
  obtain ⟨C⟩ := present (restrict z i) u l hl hc
  exact ⟨_,_,C.generates hw v J (h.restrict i hw)⟩

theorem any_section (h : Along (z := z) (u := u) (l := l) v) {L : Assignment} (hL : Integrals L) :
    Def L (graph D v) := by
  obtain ⟨W,i,hc,hw⟩ := hl.compact_open hu
  exact definable hw hl v hc (h.restrict i hw) hL

/-- Uniformity in all transported scalar branches of an
arbitrary section, including over a non-quasi-compact base. -/
theorem any_bound {G : ℕ → ℕ} {B L : Assignment} (hb : Bounds B G periodFormat) (hs : Common.Sharp L B G) :
    ∃ N d, ∀ v, Along (z := z) (u := u) (l := l) v → Estimate B G D v (periodFormat N) d := by
  obtain ⟨W,i,hc,hw⟩ := hl.compact_open hu
  obtain ⟨N,d,h⟩ := uniform (z := restrict z i) hw hb hs hc hl
  exact ⟨N,d,fun v hv => h v (hv.restrict i hw)⟩

end LocalClass

end Global

/-! ## Periods from prescribed Betti classes -/

section Initial

open TopologicalSpace SharpLN SharpLN.LN SharpLN.Filtration Boxes
namespace LocalClass

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X}
  [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  {k : ℕ} {V : Opens S.left} (z : Section p f k V)
  {b : ℕ} {D : Set (RealSpace b)} {u : C(D,Point S)} (hu : ∀ x, origin (u x) ∈ V)
  {α : Type} {l : RealSpace b → α} (hl : Semialgebraic u l)

include hu hl in
/-- After subdivision, arbitrary initial Betti classes
produce periods of the given sheaf section. The format
and degree are fixed before the classes are prescribed. -/
theorem arbitrary_classes [QuasiCompact p.left] (J : ℕ → ℕ) :
    ∃ (s : Finset (RPoly b)) (F d : ℕ), Subdivides u p f s ∧
    ∀ (Q : Set D), InjOn (Subdivides.label s) Q →
      ∀ a : ∀ x ∈ Q, betti p f (u x) k,
        ∃ (c : ∀ x : D, betti p f (u x) k) (v : RealSpace b → ℂ),
          (∀ x hx, c x = a x hx) ∧ (∀ x, values z (u x) (c x) = v x.val) ∧
          (∀ x y (γ : Path x y), (∀ t, Subdivides.label s (γ t) = Subdivides.label s x) →
            Follows p f k u γ (c x) (c y)) ∧ Generated J (b+2) (graph D v) F d := by
  obtain ⟨W,i,hc,hw⟩ := hl.compact_open hu
  obtain ⟨C⟩ := present (restrict z i) u l hl hc
  let h := C.covers.compatible
  have cover (x) : u x ∈ C.A.support := C.covers.support.superset (hw x)
  obtain ⟨G⟩ := grid C.A u cover (fun j => described_of_cuts (r := 0) (C.cuts j))
  let F := max (b+2) (Finset.univ.sup (fun j : C.I =>
    max (J (max (b+(C.A.atlas j).slots+2) ((C.A.atlas j).bound (C.A.sectionAt j)))) (b+(C.A.atlas j).slots)))
  refine ⟨G.signs,F,G.degree,G.choice,fun Q hQ a => ?_⟩
  obtain ⟨c,he,ht⟩ := G.choice.extend Q hQ a
  let Z := G.realize h c ht
  refine ⟨c,Z.scalar,he,fun x => ?_,ht,.graph (restrict z i) C.covers Z⟩
  rw [← restrict_value z i _ (hw x),← C.covers.eq_values]
  exact (Grid.on_domain c x).symm

end LocalClass

end Initial

/-! ## Equivalence and simultaneous estimates -/

section Conclusions

open TopologicalSpace SharpLN SharpLN.LN SharpLN.Filtration Converse Boxes
namespace LocalClass

def AllSections (B : Assignment) (G : ℕ → ℕ) :=
  ∀ (S X Y : Space) [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X)
    [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
    (k : ℕ) (V : Opens S.left) (z : Section p f k V)
    (b : ℕ) (D : Set (RealSpace b)) (u : C(D,Point S)) (α : Type) (l : RealSpace b → α),
    (∀ x, origin (u x) ∈ V) → Semialgebraic u l →
    ∃ N d, ∀ v, Along (z := z) (u := u) (l := l) v → Estimate B G D v (periodFormat N) d

attribute [local irreducible] Counts.upper periodFormat

theorem all_sections {G : ℕ → ℕ} {B L : Assignment} (hs : Common.Sharp L B G) (hL : Integrals L) :
    AllSections B G := by
  intro S X Y _ p f _ _ _ k V z b D u α l hu hl
  exact any_bound hu hl (estimates hs hL (fun n => Counts.budget (by omega : 582 ≤ 2^20+n))) hs

def Conclusion (L : Assignment) :=
  FullConclusion L ∧ ∀ B G, Common.Sharp L B G → AllSections B G

theorem conclusion {L : Assignment} (hl : Common.Scope L) : Conclusion L :=
  ⟨full hl,fun _ _ hs => all_sections hs hl.2.integrals⟩

theorem intrinsic (J : ℕ → ℕ) : Conclusion (Generated J) := conclusion (scope J)

theorem same_projective (J H : ℕ → ℕ) (n : ℕ) (X : Set (RealSpace n)) :
    Def (Generated J) X ↔ Def (Realized.Projective H) X :=
  (same_sets J H n X).trans (LocalPeriods.same_projective H H n X)

def Claims := ∀ J : ℕ → ℕ,
  (∀ L, Included (Generated J) L ↔ Integrals L) ∧
  (∀ H n (X : Set (RealSpace n)), Def (Generated J) X ↔ Def (Realized.Projective H) X) ∧
  Conclusion (Generated J)

theorem verified : Claims := fun J => ⟨period_language J,same_projective J,intrinsic J⟩

end LocalClass

end Conclusions
end SharpPeriods.LocalPeriods
