module

public import PeriodLocalPeriods.Price
public import PeriodLocalPeriods.Value
public import PeriodSchemePeriods.Pullback
public import PeriodAffineSphere.Results

@[expose] public section

/-!
# Intrinsic algebraic periods over nonaffine bases
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

/-! ## The language of periods of local classes -/

section Generators

open SharpLN.LN SharpLN.Filtration Converse

/-- The language of scalar periods of locally agreeing algebraic
classes. Parameters can cross between affine opens. -/
inductive Generated (J : ℕ → ℕ) : Assignment
  | graph {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X}
    [LocallyOfFiniteType p.left] [IsSeparated p.left] [QuasiCompact p.left] [IsClosedImmersion f.left]
    {I : Type} [Fintype I] {k b m : ℕ} {A : Sections p f k I} [∀ i, IsOpenImmersion (A.patch i).enter.left]
    (Z : Branch A b m) (ha : A.LocalAgreement) : Generated J (b+m) Z.graph (Z.format J) Z.degree

theorem included (J : ℕ → ℕ) {L : Assignment} (hl : Integrals L) : Included (Generated J) L := by
  apply of_atoms
  intro n X F D h
  cases h with | graph Z _ => exact Z.definable hl

end Generators

/-! ## Families over a single affine open -/

section Affine

namespace Patch

variable (K : Type) [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]

def whole : Patch (affine K) where
  ring := CommRingCat.of K
  enter := specMap (AlgHom.id ℂ K)

instance : IsOpenImmersion (whole K).enter.left := by
  change IsOpenImmersion (specMap (AlgHom.id ℂ K)).left
  rw [spec_id]
  infer_instance

theorem unchanged (s : Point (affine K)) : (whole K).base s = s := by
  change s ≫ specMap (AlgHom.id ℂ K) = s
  rw [spec_id,Category.comp_id]

end Patch

namespace One

variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
  {X Y : Space} (p : X ⟶ affine K) (f : Y ⟶ X)
  [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  {m : ℕ} {C : Cover X m} (A : Regions C f) (E : AffineRings.Layout (A.covering p).cochains)

def chart : Atlas p f (Patch.whole K) where
  count := m
  cover := Pulled.cover p C (AlgHom.id ℂ K)
  regions := Pulled.regions p f C (AlgHom.id ℂ K)
  layout := Embeddings.layout ((Pulled.regions p f C (AlgHom.id ℂ K)).covering (pr₂ p (specMap (AlgHom.id ℂ K))))
    E.base (fun i => AffineRings.affine ((Pulled.regions p f C (AlgHom.id ℂ K)) i).ring)

variable {k : ℕ} (z : A.Cohomology p k)

def sectionAt : Sections p f k Unit where
  patch _ := Patch.whole K
  atlas _ := chart p f A E
  sectionAt _ := (Pulled.morphism p f C (AlgHom.id ℂ K)).change A (chart p f A E).regions z

instance opened : ∀ i, IsOpenImmersion ((sectionAt p f A E z).patch i).enter.left :=
  fun _ => inferInstanceAs (IsOpenImmersion (Patch.whole K).enter.left)

theorem reads [LocallyOfFiniteType (affine K).hom] : (sectionAt p f A E z).Matches (A.period p E z) := by
  intro _ t
  change (Patch.whole K).parameter at t
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (compare p f (Patch.whole K) t k).surjective x
  have hy := Pulled.period p f (AlgHom.id ℂ K) A (chart p f A E).regions E (chart p f A E).layout z t y
  have ht := (chart p f A E).value_eq ((sectionAt p f A E z).sectionAt ()) t y
  exact ((congrArg (A.period p E z _) (compare_eq p f (Patch.whole K) t k y)).trans hy.symm).trans ht.symm

theorem supported (s : Point (affine K)) : s ∈ (sectionAt p f A E z).support :=
  ((sectionAt p f A E z).supported s).mpr ⟨(),s,Patch.unchanged K s⟩

end One

end Affine

/-! ## The smooth affine sphere periods -/

section Sphere

namespace Primitive

open AlgSphere Boxes
open scoped Schemes

variable {a n q : ℕ} (P : Sphere.System a n q) (hn : 0 < n)

local instance : LocallyOfFiniteType (affine (K a)).hom := inferInstanceAs
  (LocallyOfFiniteType (affine (Patch.whole (K a)).ring).hom)

local instance : LocallyOfFiniteType (proj P).left := by
  let _ := AlgSphere.smooth_family P
  infer_instance

abbrev localClass := One.sectionAt (proj P) (mark P) (regions P) (data P) (intrinsic P hn)
def parametrization : C(P.branch,Point (affine (K a))) :=
  ⟨fun s => basePoint s.val,continuous_base.comp continuous_subtype_val⟩

theorem incidence (i : Unit) :
    ((localClass P hn).atlas i).incidence (parametrization P) = P.diagonal := by
  ext y
  change (∃ h : initial y ∈ P.branch, ∃ t : Point (affine (K a)), atSlot t (baseFrame a) = suffix y ∧
    (Patch.whole (K a)).base t = basePoint (initial y)) ↔ initial y ∈ P.branch ∧ suffix y = initial y
  simp only [Patch.unchanged]
  constructor
  · rintro ⟨h,t,ht,rfl⟩
    exact ⟨h,ht.symm.trans (slot_base _)⟩
  rintro ⟨h,he⟩
  exact ⟨h,basePoint _,(slot_base _).trans he.symm,rfl⟩

def exampleBranch : Branch (localClass P hn) (a+a) 2 where
  Label := Unit
  label _ := ()
  domain := P.branch
  base := parametrization P
  covers _ := One.supported _ _ _ _ _ _
  extra _ := 0
  tests _ := P.diagonal_cuts.choose
  cuts i := by rw [incidence]; exact P.diagonal_cuts.choose_spec
  output := Cycles.coord
  coordinates := le_rfl
  values := (regions P).period (proj P) (data P) (intrinsic P hn)
  glues := One.reads _ _ _ _ _
  scalar s := P.period (Sphere.read s)
  continued := flat _ _ _ _ (AlgSphere.betti P)
    (fun x y γ _ => betti_travels P x y (γ.map continuous_subtype_val) (fun i => (γ i).2))
    (fun x => betti_period P x hn)

theorem graph_eq : (exampleBranch P hn).graph = P.graph := rfl

theorem generated (J : ℕ → ℕ) :
    Generated J _ P.graph ((exampleBranch P hn).format J) (exampleBranch P hn).degree := by
  rw [← graph_eq P hn]
  exact .graph _ (fun i j h => (h (Subsingleton.elim i j)).elim)

end Primitive

end Sphere

/-! ## Equivalent first-order definability conditions -/

section Languages

open SharpLN.LN SharpLN.Filtration Converse

variable (J : ℕ → ℕ) (L : Assignment)

theorem contains (h : Included (Generated J) L) : Sphere.Contains L :=
  fun _ _ _ P hn => h.atom (Primitive.generated P hn J)

/-- First-order definability with arbitrary real parameters. -/
theorem period_language : Included (Generated J) L ↔ Integrals L :=
  ⟨fun h => (contains J L h).primitive.integrals,included J⟩

theorem integrals : Integrals (Generated J) :=
  (period_language J _).mp (fun _ _ h => h)

theorem same_sets (H : ℕ → ℕ) (n : ℕ) (X : Set (RealSpace n)) :
    Def (Generated J) X ↔ Def (Templates.Integrals H) X :=
  ⟨included J (Common.scope_integrals H).2.integrals n X,(integrals J).include_templates H n X⟩

theorem same_projective (H : ℕ → ℕ) (n : ℕ) (X : Set (RealSpace n)) :
    Def (Generated J) X ↔ Def (Realized.Projective H) X :=
  (same_sets J H n X).trans (Cyclic.complex_sets H H n X).symm

theorem same_affine (H : ℕ → ℕ) (n : ℕ) (X : Set (RealSpace n)) :
    Def (Generated J) X ↔ Def (Schemes.Generated H) X :=
  (same_sets J H n X).trans (AlgSphere.same_sets H H n X).symm

theorem scope : Common.Scope (Generated J) :=
  (Common.scope_integrals J).of_equivalent (fun n X => (same_sets J J n X).mpr)
    (fun n X => (same_sets J J n X).mp)

theorem scope_iff : Common.Scope L ↔ Included (Generated J) L ∧ Included L Boxes.Leaves := by
  rw [Realized.scope_iff J,Realized.Projective,Cyclic.complex_language,period_language]

theorem conclusion : Realized.Conclusion (Generated J) := Realized.conclusion (scope J)

end Languages

/-! ## Simultaneous sharp estimates -/

section Bounds

open SharpLN SharpLN.LN SharpLN.Filtration Converse Boxes Counts
variable {J K G : ℕ → ℕ} {B L : Assignment}

attribute [local irreducible] upper periodFormat

/-- The estimate works also for affine tests that are not
open immersions whenever their functionals already agree. -/
def Bounds (B : Assignment) (G K : ℕ → ℕ) :=
  ∀ (S X Y : Space) [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X) [IsClosedImmersion f.left]
    (I : Type) [Fintype I] (k b m : ℕ) (A : Sections p f k I) (Z : Branch A b m),
    Z.Bound B G K ∧ (Monotone K → Z.Price K)

theorem estimates (h : Common.Sharp L B G) (hL : Integrals L) (hk : ∀ n, upper 582 n ≤ K n) : Bounds B G K := by
  intro S X Y _ p f _ I _ k b m A Z
  exact ⟨Z.estimate h.structureTheorem (h.keep (AlgSphere.bounded hk) (Schemes.included K hL)),fun hm => Z.price hm hk⟩

/-- One common filtration and one exponent for parameterized
periods on nonaffine bases, intrinsic affine periods and
all the graphs in the projective and real integral theorem. -/
def FullConclusion (L : Assignment) : Prop :=
  ∃ B G, Common.Sharp L B G ∧ Realized.Results B G periodFormat ∧ Realized.Results B G (upper 630) ∧
    (∀ K, Primrec K → (∀ n, upper 630 n ≤ K n) → Realized.Results B G K) ∧
    (∀ K, (∀ n, upper 582 n ≤ K n) → AlgSphere.Bounds B G K ∧ Bounds B G K) ∧
    Bounds B G periodFormat ∧ Bounds B G (upper 582)

theorem full (h : Common.Scope L) : FullConclusion L := by
  obtain ⟨B,G,hs,hu,hv,hw⟩ := Realized.conclusion h
  refine ⟨B,G,hs,hu,hv,hw,fun _ hk => ⟨AlgSphere.estimates hs h.2.integrals hk,estimates hs h.2.integrals hk⟩,
    estimates hs h.2.integrals (fun n => ?_),estimates hs h.2.integrals (fun _ => le_rfl)⟩
  exact Counts.budget (by omega : 582 ≤ 2^20+n)

theorem local_filtration (J : ℕ → ℕ) : FullConclusion (Generated J) := full (scope J)

theorem between (h : Included (Generated J) L) (g : Included L Leaves) :
    FullConclusion L := full ((scope_iff J L).mpr ⟨h,g⟩)

theorem FullConclusion.realized (h : FullConclusion L) : Realized.Conclusion L :=
  let ⟨B,G,hs,hu,hv,hw,_⟩ := h
  ⟨B,G,hs,hu,hv,hw⟩

theorem FullConclusion.affine (h : FullConclusion L) : AlgSphere.FullConclusion L := by
  obtain ⟨B,G,hs,hu,hv,hw,ha,_⟩ := h
  refine ⟨B,G,hs,hu,hv,hw,(ha _ (fun n => ?_)).1,(ha _ (fun _ => le_rfl)).1,fun K hk => (ha K hk).1⟩
  exact Counts.budget (by omega : 582 ≤ 2^20+n)

end Bounds

/-! ## Unquantified tests and larger budgets -/

section Exact

open SharpLN SharpLN.LN SharpLN.Filtration Converse Boxes Counts
variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X} [IsClosedImmersion f.left]
  {I : Type} [Fintype I] {k b m : ℕ} {A : Sections p f k I} (Z : Branch A b m)
  {K G : ℕ → ℕ} {B L : Assignment} {F D : ℕ}

attribute [local irreducible] upper periodFormat

theorem Bounds.enlarge (h : Bounds B G K) (hs : Common.Sharp L B G)
    (hf : Z.format K ≤ F) (hd : Z.degree ≤ D) :
    B (b+m) Z.graph F D ∧ ∀ (g : RPoly (b+m)) d, g.totalDegree ≤ d →
      b₀ (Z.roots g) ≤ (↑((D+d+2)^G F) : ℕ∞) := by
  have hz := (h S X Y p f I k b m A Z).1.1
  have hn : b+m ≤ F := (le_max_left _ _).trans hf
  refine ⟨hs.structureTheorem.closed _ _ _ _ ((Cost.atom hz).enlarge hf hd),fun g d he => ?_⟩
  rw [Z.roots_eq]
  apply hs.structureTheorem.components
  apply hs.structureTheorem.closed
  apply Formula.project_many
  exact ((Cost.atom hz).inter (Cost.poly g)).enlarge (max_le hf hn) (by omega)

/-- An unquantified branch has the manuscript's format
and the unscaled sum of the chart test budgets. -/
theorem Bounds.unquantified (h : Bounds B G K) (hs : Common.Sharp L B G)
    (hm : Monotone K) (hk : Z.size ≤ K Z.size) (hr : ∀ i, Z.extra i = 0) :
    Z.Price K ∧ B (b+m) Z.graph (K Z.size) Z.degree ∧ ∀ (g : RPoly (b+m)) d, g.totalDegree ≤ d →
      b₀ (Z.roots g) ≤ (↑((Z.degree+d+2)^G (K Z.size)) : ℕ∞) :=
  ⟨(h S X Y p f I k b m A Z).2 hm, h.enlarge Z hs (Z.format_simple hm hk hr) le_rfl⟩

end Exact

/-! ## Collected statements -/

section Statements

open SharpLN SharpLN.LN SharpLN.Filtration Converse Boxes Counts

def GluingClaims : Prop :=
  ∀ (S X Y : Space) [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X)
    [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left],
    (∀ [CompactSpace S.left] [QuasiCompact p.left],
      ∃ (I : Type) (_ : Fintype I) (U : I → Patch S),
        (∀ i, IsOpenImmersion (U i).enter.left) ∧ (∀ s : Point S, ∃ i t, (U i).base t = s) ∧
          Nonempty (∀ i, Atlas p f (U i))) ∧
    ∀ (I : Type) (k : ℕ) (A : Sections p f k I) [∀ i, IsOpenImmersion (A.patch i).enter.left],
      (A.Coherent → A.LocalAgreement) ∧
      (A.LocalAgreement → A.Matches A.values ∧ ∀ L, A.Matches L → ∀ s ∈ A.support, L s = A.values s)

theorem gluing_verified : GluingClaims := by
  intro S X Y _ p f _ _ _
  constructor
  · intro _ _
    exact exists_atlases p f
  intro _ _ A _
  exact ⟨A.local_of_coherent,A.gluing⟩

def PeriodClaims : Prop :=
  ∀ J : ℕ → ℕ, (∀ L, Included (Generated J) L ↔ Integrals L) ∧
    (∀ H n (X : Set (RealSpace n)), (Def (Generated J) X ↔ Def (Realized.Projective H) X) ∧
      (Def (Generated J) X ↔ Def (Schemes.Generated H) X)) ∧ FullConclusion (Generated J) ∧
    (∀ L, Included (Generated J) L → Included L Leaves → FullConclusion L)

theorem periods_verified : PeriodClaims :=
  fun J => ⟨period_language J,fun H n X => ⟨same_projective J H n X,same_affine J H n X⟩,
    local_filtration J,fun _ => between⟩

def Claims : Prop := GluingClaims ∧ PeriodClaims

theorem verified : Claims := ⟨gluing_verified,periods_verified⟩

end Statements
end SharpPeriods.LocalPeriods
