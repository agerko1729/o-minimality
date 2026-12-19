module

public import PeriodLocalPeriods.Transport
public import PeriodLocalPeriods.Price
public import PeriodLocalPeriods.Value
public import PeriodStokes.Description

@[expose] public section

/-!
# Subdivision and flat classes from arbitrary initial data
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

/-! ## Betti classes in the original base -/

section Actual

open SharpLN.LN

variable {S X Y : Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X) (V : Set (Point S)) (n : ℕ)

/-- On the given part of the base, transport is equality
in one system of coordinates on Betti classes. -/
def Constant := ∃ (W : Type) (e : ∀ s ∈ V, betti p f s n ≃ W),
  ∀ s t (hs : s ∈ V) (ht : t ∈ V) (γ : Path s t), (∀ i, γ i ∈ V) → ∀ c d,
    Travels p f n γ c d ↔ e s hs c = e t ht d

variable {p f V n}

theorem Constant.mono {U : Set (Point S)} (h : Constant p f V n) (he : U ⊆ V) : Constant p f U n := by
  obtain ⟨W,e,hw⟩ := h
  exact ⟨W,fun s hs => e s (he hs),fun s t hs ht γ hγ => hw s t (he hs) (he ht) γ (fun i => he (hγ i))⟩

theorem Constant.empty : Constant p f ∅ n :=
  ⟨Unit,fun _ hs => hs.elim,fun _ _ hs => hs.elim⟩

theorem Constant.extend (h : Constant p f V n) (s : Point S) (hs : s ∈ V) (c : betti p f s n) :
    ∃ x : ∀ t ∈ V, betti p f t n, x s hs = c ∧
      ∀ v w (hv : v ∈ V) (hw : w ∈ V) (γ : Path v w), (∀ i, γ i ∈ V) →
        Travels p f n γ (x v hv) (x w hw) := by
  obtain ⟨W,e,he⟩ := h
  refine ⟨fun t ht => (e t ht).symm (e s hs c),(e s hs).symm_apply_apply c,fun v w hv hw γ hγ => ?_⟩
  exact (he _ _ hv hw γ hγ _ _).mpr ((e v hv).apply_symm_apply _ |>.trans ((e w hw).apply_symm_apply _).symm)

namespace Atlas

variable {U : Patch S} [IsOpenImmersion U.enter.left] {A : Atlas p f U} {R : Set (RealSpace A.slots)}

theorem Fixed.constant (h : A.Fixed R n) : Constant p f (A.pieceImage R) n := by
  obtain ⟨W,e,he⟩ := h
  have eqn (s) (hs : s ∈ A.pieceImage R) :
      ∃ g : betti p f s n ≃ W, ∀ t (ht : t ∈ A.parameterPiece R), U.base t = s → HEq (e t ht) g := by
    obtain ⟨u,hu,rfl⟩ := hs
    refine ⟨e u hu,fun t ht he => ?_⟩
    have te : t = u := along_inj U.enter he
    subst t
    rfl
  choose g hg using eqn
  refine ⟨W,g,fun s t hs ht γ hγ c d => ?_⟩
  obtain ⟨v,hv,rfl⟩ := hs
  obtain ⟨w,hw,rfl⟩ := ht
  obtain ⟨δ,hδ,rfl⟩ := A.lift_path R γ hγ
  erw [← eq_of_heq (hg _ ⟨v,hv,rfl⟩ v hv rfl),← eq_of_heq (hg _ ⟨w,hw,rfl⟩ w hw rfl)]
  exact he _ _ hv hw δ hδ c d

end Atlas

end Actual

/-! ## Linear transport and composition -/

section Paths

namespace Constant

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X}
  {V : Set (Point S)} {n : ℕ} (h : Constant p f V n)

include h

theorem linear : Atlas.UniqueTransport p f V n := by
  intro s t γ hγ
  have hs : s ∈ V := by simpa using hγ 0
  have ht : t ∈ V := by simpa using hγ 1
  obtain ⟨W,e,he⟩ := h
  let l := (e s hs).trans (e t ht).symm
  have hl (δ : Path s t) (hd : ∀ i, δ i ∈ V) (c d) : Travels p f n δ c d ↔ l c = d :=
    (he s t hs ht δ hd c d).trans (e t ht).symm_apply_eq.symm
  refine ⟨Pathwise.linear p f n γ l (hl γ hγ),hl,fun M hM => ?_⟩
  exact LinearEquiv.ext fun c => (hM γ hγ _ _).mp ((hl γ hγ _ _).mpr rfl)

theorem triangle {s t v : Point S} (γ : Path s t) (δ : Path t v) (η : Path s v)
    (hγ : ∀ i, γ i ∈ V) (hδ : ∀ i, δ i ∈ V) (hη : ∀ i, η i ∈ V)
    {x : betti p f s n} {y : betti p f t n} {z : betti p f v n}
    (ha : Travels p f n γ x y) (hb : Travels p f n δ y z) : Travels p f n η x z := by
  have hs : s ∈ V := by simpa using hγ 0
  have ht : t ∈ V := by simpa using hγ 1
  have hv : v ∈ V := by simpa using hδ 1
  obtain ⟨_,_,he⟩ := h
  exact (he _ _ hs hv _ hη _ _).mpr (((he _ _ hs ht _ hγ _ _).mp ha).trans ((he _ _ ht hv _ hδ _ _).mp hb))

end Constant

end Paths

/-! ## Strict polynomial sign patterns -/

section Patterns

open SharpLN.LN SharpLN.Delineation Boxes Volumes Stokes.Description

namespace Pattern

variable {n : ℕ} (s : Finset (RPoly n))

abbrev Code := ↥s → Bool

def signs (x : RealSpace n) : Code s := fun p => decide (0 < MvPolynomial.eval x p.val)

theorem same {x y : RealSpace n} : signs s x = signs s y ↔ Agrees s x y := by
  constructor
  · intro h p hp
    simpa [signs] using congrFun h ⟨p,hp⟩
  intro h
  funext p
  simp only [signs,h p.val p.2]

def piece (v : Code s) := {x | signs s x = v}

theorem uniform (v : Code s) : Triangulating.Uniform s (piece s v) :=
  fun _ hx _ hy => (same s).mp (hx.trans hy.symm)

theorem described (v : Code s) : Described (· ∈ piece s v) := by
  refine ⟨_,s,fun x y h => ?_,listBound_of_budget s⟩
  change signs s x = v ↔ signs s y = v
  rw [(same s).mpr h]

theorem simultaneous {I : Type} [Fintype I] {U : I → Set (RealSpace n)}
    (hu : ∀ i, Described (· ∈ U i)) : ∃ t, ∀ i, Decides t (U i) := by
  have hs (i) : ∃ t, Decides t (U i) := by
    obtain ⟨_,r,h,_⟩ := hu i
    exact ⟨r,h⟩
  choose t ht using hs
  exact ⟨Finset.univ.biUnion t,fun i => (ht i).mono (Finset.subset_biUnion_of_mem t (Finset.mem_univ i))⟩

end Pattern

end Patterns

/-! ## Quantified chart incidence -/

section Cuts

open SharpLN.LN SharpLN.Delineation Boxes Volumes Stokes.Description

variable {m r : ℕ} {s : Finset (RPoly (m+r))} {X : Set (RealSpace m)} {α : Type} {l : RealSpace m → α}

theorem described_of_cuts (h : CutDomain s X l) : Described (· ∈ X) := by
  obtain ⟨T,ht,_⟩ := SignTower.build _ (listBound_of_budget s)
  have hi : Invariant (T.tests m) X := fun x y hy => (h x y (fun f hf => T.invariant f (hf.trans ht) _ _ hy)).1
  exact ⟨_,doubled _,doubled_decides hi,listBound_of_budget _⟩

end Cuts

/-! ## A finite cover in affine coordinates -/

section Cover

open SharpLN.LN SharpLN.Delineation Boxes Volumes

namespace Atlas

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X}
  {U : Patch S} [IsOpenImmersion U.enter.left] (A : Atlas p f U)

theorem tests : ∃ s : Finset (RPoly A.slots), ListBound s (Cycles.Size.height (A.layout.size 0) 241) ∧
    ∀ (v : Pattern.Code s) n, Constant p f (A.pieceImage (Pattern.piece s v)) n := by
  obtain ⟨s,hs,h⟩ := A.transport
  refine ⟨s,hs,fun v n => ?_⟩
  rcases (Pattern.piece s v).eq_empty_or_nonempty with he | hn
  · apply Constant.empty.mono
    rintro _ ⟨y,hy,_⟩
    change atSlot y A.coordinates ∈ Pattern.piece s v at hy
    rw [he] at hy
    exact hy.elim
  exact (h _ hn (Pattern.uniform s v) n).constant

end Atlas

/-- This presentation of the finite cover exhibits each part
as a union of tests in one actual affine chart. -/
theorem finite_transport {S X Y : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    (p : X ⟶ S) (f : Y ⟶ X) [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left]
    [IsClosedImmersion f.left] :
    ∃ (I : Type) (_ : Fintype I) (U : I → Patch S) (A : ∀ i, Atlas p f (U i))
      (V : ∀ i, Set (RealSpace (A i).slots)),
      (∀ i, IsOpenImmersion (U i).enter.left ∧ Stokes.Description.Described (· ∈ V i)) ∧
      (∀ x : Point S, ∃ i, x ∈ (A i).pieceImage (V i)) ∧
      (∀ i n, Constant p f ((A i).pieceImage (V i)) n) := by
  obtain ⟨I,hI,U,ho,hu,⟨A⟩⟩ := exists_atlases p f
  let _ := hI
  let _ := ho
  choose s hs ht using fun i => (A i).tests
  let J := Σ i, Pattern.Code (s i)
  refine ⟨J,inferInstance,fun j => U j.1,fun j => A j.1,fun j => Pattern.piece (s j.1) j.2,
    fun j => ⟨ho _,Pattern.described _ _⟩,fun x => ?_,fun j n => ht _ _ n⟩
  obtain ⟨i,b,hb⟩ := hu x
  exact ⟨⟨i,Pattern.signs (s i) (atSlot b (A i).coordinates)⟩,b,rfl,hb⟩

end Cover

/-! ## Pullback of a piece in a chart -/

section Incidence

open SharpLN.LN Boxes Volumes Stokes.Description
namespace Atlas

variable {S X Y : Space} {p : X ⟶ S} {f : Y ⟶ X} {U : Patch S} (A : Atlas p f U)
  {b : ℕ} {D : Set (RealSpace b)} (u : C(D,Point S)) (V : Set (RealSpace A.slots))

def patchPiece := {x | ∃ h : x ∈ D, u ⟨x,h⟩ ∈ A.pieceImage V}

theorem patch_eq (x : RealSpace b) :
    x ∈ A.patchPiece u V ↔ ∃ t : RealSpace A.slots, Fin.append x t ∈ A.incidence u ∧ t ∈ V := by
  constructor
  · rintro ⟨h,s,hs,he⟩
    exact ⟨_,A.append_mem u ⟨x,h⟩ s he, hs⟩
  rintro ⟨t,⟨h,s,ht,hs⟩,hv⟩
  simp only [initial_append,suffix_append] at h ht hs
  have hvs : atSlot s A.coordinates ∈ V := ht.symm ▸ hv
  exact ⟨h,s,hvs,hs⟩

theorem patches (hd : Described (· ∈ A.incidence u)) (hv : Described (· ∈ V)) :
    Described (· ∈ A.patchPiece u V) := by
  have h : Described (fun x : RealSpace b => ∃ t : RealSpace A.slots, Fin.append x t ∈ A.incidence u ∧ t ∈ V) :=
    Described.ex (fun hx ht => (hd.pull ((Tuple.copy hx).append ht)).both (hv.pull ht))
  exact h.of_iff (fun x => (A.patch_eq u V x).symm)

end Atlas

end Incidence

/-! ## Subdivision in the original real parameters -/

section Parameter

open SharpLN.LN Boxes Volumes Stokes.Description
variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X} {I : Type} [Fintype I]
  {k b : ℕ} (A : Sections p f k I) [∀ i, IsOpenImmersion (A.patch i).enter.left]
  {D : Set (RealSpace b)} (u : C(D,Point S))

def trace (Q : Set (RealSpace b)) := u '' {x : D | x.val ∈ Q}

def Subdivides (p : X ⟶ S) (f : Y ⟶ X) (s : Finset (RPoly b)) :=
  Decides s D ∧ ∀ (v : Pattern.Code s) n, Constant p f (trace u (Pattern.piece s v)) n

/-- A single finite sign partition of the real parameter space
suffices in every degree. Only the affine incidences are used. -/
theorem Sections.subdivide (hc : ∀ x, u x ∈ A.support) (hd : ∀ i, Described (· ∈ (A.atlas i).incidence u)) :
    ∃ s, Subdivides u p f s := by
  choose t ht hk using fun i => (A.atlas i).tests
  let J := Σ i, Pattern.Code (t i)
  let R := fun j : J => (A.atlas j.1).patchPiece u (Pattern.piece (t j.1) j.2)
  have hr (j : J) : Described (· ∈ R j) := (A.atlas j.1).patches u _ (hd _) (Pattern.described _ _)
  have he (x : RealSpace b) : x ∈ D ↔ ∃ j, x ∈ R j := by
    constructor
    · intro h
      obtain ⟨i,y,hy⟩ := (A.supported _).mp (hc ⟨x,h⟩)
      exact ⟨⟨i,Pattern.signs (t i) (atSlot y (A.atlas i).coordinates)⟩,h,y,rfl,hy⟩
    rintro ⟨j,h,_⟩
    exact h
  obtain ⟨s,hs⟩ := Pattern.simultaneous hr
  refine ⟨s,fun x y h => (he x).trans ((exists_congr (fun j => hs j _ _ h)).trans (he y).symm),fun v n => ?_⟩
  let Q := trace u (Pattern.piece s v)
  rcases Q.eq_empty_or_nonempty with h | ⟨_,x,hx,rfl⟩
  · exact Constant.empty.mono h.subset
  obtain ⟨j,hj⟩ := (he x.val).mp x.2
  refine (hk j.1 j.2 n).mono (fun _ ⟨y,hy,ey⟩ => ?_)
  have hv : y.val ∈ R j := (hs j _ _ (Pattern.uniform s v _ hx _ hy)).mp hj
  exact ey ▸ hv.choose_spec

theorem Branch.subdivide {m : ℕ} (Z : Branch A b m) : ∃ s, Subdivides Z.base p f s :=
  A.subdivide Z.base Z.covers (fun i => described_of_cuts (Z.cuts i))

end Parameter

/-! ## Transport from prescribed initial values -/

section Extension

open SharpLN.LN Boxes Volumes
namespace Subdivides

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X} {b n : ℕ}
  {D : Set (RealSpace b)} {u : C(D,Point S)} {s : Finset (RPoly b)} (h : Subdivides u p f s)

def label (s : Finset (RPoly b)) (x : D) := Pattern.signs s x.val
abbrev image (u : C(D,Point S)) (s : Finset (RPoly b)) (v : Pattern.Code s) := trace u (Pattern.piece s v)

omit [LocallyOfFiniteType S.hom] in
theorem belongs (x : D) {v : Pattern.Code s} (he : label s x = v) : u x ∈ image u s v := ⟨x,he,rfl⟩

include h in
theorem lifts (n : ℕ) : Lifts p f n u (label s) := by
  intro x y γ hγ c
  have hx : u x ∈ image u s (label s x) := belongs x rfl
  obtain ⟨C,he,hC⟩ := (h.2 _ n).extend (u x) hx c
  have hy : u y ∈ image u s (label s x) := by simpa using belongs (u := u) (γ 1) (hγ 1)
  refine ⟨C (u y) hy,?_⟩
  rw [← he]
  exact hC _ _ hx hy (γ.map u.continuous) (fun i => belongs _ (hγ i))

include h in
/-- Any independently prescribed initial classes, at most
one per sign piece, extend to a flat assignment on the pieces. -/
theorem extend (Q : Set D) (hq : InjOn (label s) Q) (a : ∀ x : D, x ∈ Q → betti p f (u x) n) :
    ∃ C : ∀ x : D, betti p f (u x) n,
      (∀ x hx, C x = a x hx) ∧ ∀ x y (γ : Path x y), (∀ i, label s (γ i) = label s x) →
        Follows p f n u γ (C x) (C y) := by
  have hv (v : Pattern.Code s) : ∃ C : ∀ z ∈ image u s v, betti p f z n,
      (∀ x hx (he : label s x = v), C (u x) (belongs x he) = a x hx) ∧
        ∀ z w hz hw (γ : Path z w), (∀ i, γ i ∈ image u s v) → Travels p f n γ (C z hz) (C w hw) := by
    by_cases hp : ∃ x ∈ Q, label s x = v
    · obtain ⟨x,hx,he⟩ := hp
      obtain ⟨C,hC,hc⟩ := (h.2 v n).extend (u x) (belongs x he) (a x hx)
      refine ⟨C,fun y hy hy' => ?_,hc⟩
      have ey : y = x := hq hy hx (hy'.trans he.symm)
      subst y
      exact hC
    exact ⟨fun _ _ => 0,fun x hx he => (hp ⟨x,hx,he⟩).elim,fun _ _ _ _ γ _ => by rw [Pathwise.agrees,map_zero,map_zero]⟩
  choose K hK hk using hv
  let C := fun x => K (label s x) (u x) (belongs x rfl)
  have eqn x v (he : label s x = v) : C x = K v (u x) (belongs x he) := by subst v; rfl
  refine ⟨C,fun x hx => hK _ _ hx rfl,fun x y γ hγ => ?_⟩
  have he : label s y = label s x := by simpa using hγ 1
  rw [eqn y _ he]
  exact hk _ _ _ _ _ (γ.map u.continuous) (fun i => belongs _ (hγ i))

end Subdivides

end Extension

/-! ## Semialgebraic tests for the new pieces -/

section Tests

open SharpLN.LN Boxes Volumes Stokes.Description

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X} {I : Type}
  {k b : ℕ} (A : Sections p f k I) {D : Set (RealSpace b)} (u : C(D,Point S))

theorem cuts_of_signs {m : ℕ} (s : Finset (RPoly b)) (V : Set (RealSpace (b+m))) (hV : Described (· ∈ V)) :
    ∃ r : Finset (RPoly (b+m)), CutDomain r V (Pattern.signs s ∘ initial) := by
  let F : Option (Pattern.Code s) → Set (RealSpace (b+m)) :=
    fun v => v.elim V (fun a => initial ⁻¹' Pattern.piece s a)
  have hf (v) : Described (· ∈ F v) := by
    cases v with
    | none => exact hV
    | some a => exact (Pattern.described s a).pull (Tuple.copy (Copy.left b m))
  obtain ⟨t,ht⟩ := Pattern.simultaneous hf
  refine ⟨t,fun x y h => ?_⟩
  have he : Agrees t x y := fun q hq => (h.signs q hq).1
  exact ⟨ht none x y he,fun _ => (ht (some (Pattern.signs s (initial x))) x y he).mp rfl⟩

/-- A finite subdivision of the parameter incidence, chosen
before the initial Betti classes and their scalar periods. -/
structure Grid where
  signs : Finset (RPoly b)
  choice : Subdivides u p f signs
  covers : ∀ x, u x ∈ A.support
  tests : ∀ i, Finset (RPoly (b+(A.atlas i).slots))
  cuts : ∀ i, CutDomain (tests i) ((A.atlas i).incidence u) (Pattern.signs signs ∘ initial)

theorem grid [Fintype I] [∀ i, IsOpenImmersion (A.patch i).enter.left]
    (hc : ∀ x, u x ∈ A.support) (hd : ∀ i, Described (· ∈ (A.atlas i).incidence u)) : Nonempty (Grid A u) := by
  obtain ⟨s,hs⟩ := A.subdivide u hc hd
  choose t ht using fun i => cuts_of_signs s _ (hd i)
  exact ⟨⟨s,hs,hc,t,ht⟩⟩

end Tests

/-! ## Realization by a period on the scheme fibers -/

section Periods

open SharpLN.LN Boxes
namespace Grid

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X} {I : Type} {k b : ℕ}
  {A : Sections p f k I} {D : Set (RealSpace b)} {u : C(D,Point S)} (G : Grid A u)

abbrev classes := ∀ x : D, betti p f (u x) k
abbrev label := Subdivides.label G.signs (D := D)

def Flat (z : classes (p := p) (f := f) (k := k) (u := u)) :=
  ∀ x y (γ : Path x y), (∀ i, G.label (γ i) = G.label x) → Follows p f k u γ (z x) (z y)

variable (ha : A.Compatible) (z : classes (p := p) (f := f) (k := k) (u := u))

def scalar (x : RealSpace b) := if h : x ∈ D then A.values (u ⟨x,h⟩) (z ⟨x,h⟩) else 0

theorem on_domain (x : D) : scalar (A := A) z x.val = A.values (u x) (z x) := dite_eq_left x.2

def realize (hz : G.Flat z) : Branch A b 2 where
  Label := Pattern.Code G.signs
  label := Pattern.signs G.signs
  domain := D
  base := u
  covers := G.covers
  extra _ := 0
  tests := G.tests
  cuts := G.cuts
  output := Cycles.coord
  coordinates := le_rfl
  values := A.values
  glues := A.local_eq ha
  scalar := scalar (A := A) z
  continued := flat _ _ _ _ z hz (fun x => (on_domain z x).symm)

include ha in
/-- The cuts and the class on each algebraic chart are fixed.
One can prescribe arbitrary initial Betti classes on the pieces. -/
theorem initial_values (Q : Set D) (hq : InjOn G.label Q) (a : ∀ x : D, x ∈ Q → betti p f (u x) k) :
    ∃ z, ∃ hz : G.Flat z, ∀ x hx, z x = a x hx ∧
      (G.realize ha z hz).scalar x.val = A.values (u x) (a x hx) := by
  obtain ⟨C,hC,h⟩ := G.choice.extend Q hq a
  exact ⟨C,h,fun x hx => ⟨hC x hx,(on_domain C x).trans (congrArg _ (hC x hx))⟩⟩

end Grid

end Periods

/-! ## Uniform format and degree in the initial values -/

section Uniform

open SharpLN SharpLN.LN SharpLN.Filtration Boxes
namespace Grid

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X} {I : Type} [Fintype I] {k b : ℕ}
  {A : Sections p f k I} {D : Set (RealSpace b)} {u : C(D,Point S)} (G : Grid A u)

def budget (_G : Grid A u) :=
  max (b+2) (Finset.univ.sup (fun i => max (b+(A.atlas i).slots+2) ((A.atlas i).bound (A.sectionAt i))))

def degree := ∑ i, testBudget (G.tests i)

variable (ha : A.Compatible) (z : classes (p := p) (f := f) (k := k) (u := u)) (hz : G.Flat z)

theorem size_eq : (G.realize ha z hz).size = G.budget := rfl

theorem degree_eq : (G.realize ha z hz).degree = G.degree := rfl

attribute [local irreducible] Counts.upper periodFormat

/-- The template and the degree are independent of all
choices of initial Betti classes in the grid. -/
theorem cost [IsClosedImmersion f.left] :
    Cost (Schemes.Generated periodFormat) (b+2) (G.realize ha z hz).graph (periodFormat G.budget) G.degree := by
  have hl : G.budget ≤ periodFormat G.budget := (by omega : G.budget ≤ 2^20+G.budget) |>.trans
    ((Counts.initial 582 _).trans (Counts.budget (by omega : 582 ≤ 2^20+G.budget)))
  exact ((G.realize ha z hz).cost periodFormat).enlarge
    ((G.realize ha z hz).format_simple periodFormat_mono hl (fun _ => rfl)) le_rfl

end Grid

end Uniform
end SharpPeriods.LocalPeriods
