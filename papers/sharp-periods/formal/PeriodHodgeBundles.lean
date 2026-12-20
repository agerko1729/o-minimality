module

public import PeriodHodgeComparison.Branches
public import PeriodAlgebraicBundle.Loci
public import PeriodHodgeBundles.Filtration
public import PeriodHodgeComparison.Monodromy
public import PeriodAlgebraicBundle

@[expose] public section

/-! # Transport of Betti cycles on a semialgebraic incidence -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.HodgeBundles.Betti

open AlgebraicGeometry AlgebraicBundle HodgeComparison
open scoped AlgebraicGeometry Schemes
variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}
    {V : Schemes.Point X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {A : Hodge.Germs V} (B : Comparison A F)
    [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

variable {x y : Schemes.Point X}

def Travels (A : Hodge.Germs V) (γ : Path x y) (a : Module.Dual ℂ (V x)) (b : Module.Dual ℂ (V y)) :=
  ∃ w : ∀ t, Module.Dual ℂ (V (γ t)), Carries A γ w ∧ HEq (w 0) a ∧ HEq (w 1) b

private theorem same (h : x = y) (a : Module.Dual ℂ (V x)) (b : Module.Dual ℂ (V y)) :
    HEq a b ↔ HEq (B.cycles x a) (B.cycles y b) := by
  subst y
  exact ⟨fun h => heq_of_eq (congrArg _ (eq_of_heq h)),fun h => heq_of_eq ((B.cycles x).injective (eq_of_heq h))⟩

theorem travels_iff (γ : Path x y) (a : Module.Dual ℂ (V x)) (b : Module.Dual ℂ (V y)) :
    Travels A γ a b ↔ B.cycles y b = parallel F (.mk γ) (B.cycles x a) := by
  constructor
  · rintro ⟨w,hw,ha,hb⟩
    have he := along_monodromy F γ _ ((B.along_iff γ.continuous).mpr hw) ((same B γ.source _ _).mp ha)
    exact eq_of_heq (((same B γ.target _ _).mp hb).symm.trans he)
  intro he
  obtain ⟨u,hu,ha,hb⟩ := path F γ (B.cycles x a)
  let w := fun t => (B.cycles (γ t)).symm (u t)
  refine ⟨w,(B.along_iff γ.continuous).mp ?_,(same B γ.source _ _).mpr ?_,(same B γ.target _ _).mpr ?_⟩
  · simpa only [w,LinearEquiv.apply_symm_apply] using hu
  · simpa only [w,LinearEquiv.apply_symm_apply] using ha
  simpa only [w,LinearEquiv.apply_symm_apply] using hb.trans (heq_of_eq he.symm)

include B in
theorem unique (γ : Path x y) (a : Module.Dual ℂ (V x)) : ∃! b : Module.Dual ℂ (V y), Travels A γ a b := by
  obtain ⟨b,hb⟩ := (B.cycles y).surjective (parallel F (.mk γ) (B.cycles x a))
  exact ⟨b,(travels_iff B γ a b).mpr hb,fun c hc => (B.cycles y).injective (((travels_iff B γ a c).mp hc).trans hb.symm)⟩

variable {k v : ℕ} (U : Locus.Domain X k) (s : SharpLN.LN.RealSpace k → (p : Schemes.Point X) → Fin v → V p)
    (P : SharpLN.LN.RealSpace k → Hodge.Vec v → Prop)

def reading : Locus.Reading M k v := fun z p a i => B.toDR p (s z p i) a

def From (A : Hodge.Germs V) (x : U) (a : Module.Dual ℂ (V x.val.2)) :=
  ∀ y : U, ∀ γ : Path x y, ∀ b : Module.Dual ℂ (V y.val.2), Travels A (γ.map (Locus.up U).continuous) a b →
    P y.val.1 (fun i => b (s y.val.1 y.val.2 i))

theorem from_iff (x : U) (a : Module.Dual ℂ (V x.val.2)) :
    From U s P A x a ↔ Locus.From U (reading B s) F P x (B.cycles x.val.2 a) := by
  have eqn (y : U) b : reading B s y.val.1 y.val.2 (B.cycles y.val.2 b) = fun i => b (s y.val.1 y.val.2 i) :=
    funext fun i => B.pair _ _ _
  constructor
  · intro h y γ
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
    obtain ⟨b,hb⟩ := (B.cycles y.val.2).surjective (Locus.carry U F (.mk p) (B.cycles x.val.2 a))
    rw [← hb,eqn]
    exact h y p b ((travels_iff B _ _ _).mpr hb)
  intro h y γ b hb
  have he : B.cycles y.val.2 b = Locus.carry U F (.mk γ) (B.cycles x.val.2 a) := (travels_iff B _ _ _).mp hb
  rw [← eqn y b,he]
  exact h y (.mk γ)

def Branch (A : Hodge.Germs V) := ∀ x : U, ∃ a, From U s P A x a

theorem branch_iff : Branch U s P A ↔ Locus.Branch U (reading B s) F P := by
  constructor
  · intro h x
    obtain ⟨a,ha⟩ := h x
    exact ⟨_,(from_iff B U s P x a).mp ha⟩
  intro h x
  obtain ⟨b,hb⟩ := h x
  obtain ⟨a,rfl⟩ := (B.cycles x.val.2).surjective b
  exact ⟨a,(from_iff B U s P x a).mpr hb⟩

theorem based {ι : Type*} (x : ι → U) (a : ∀ i, Module.Dual ℂ (V (x i).val.2))
    (cover : ∀ y, ∃ i, Joined (x i) y) (h : ∀ i, From U s P A (x i) (a i)) :
    Locus.Branch U (reading B s) F P :=
  Locus.based U _ F x (fun i => B.cycles _ (a i)) cover (fun i => (from_iff B U s P _ _).mp (h i))

end SharpPeriods.HodgeBundles.Betti


end

/-! ## Period graphs for regular mixed variations on a smooth scheme -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.HodgeBundles

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicBundle HodgeComparison
open scoped AlgebraicGeometry Schemes
variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}
    {V : Schemes.Point X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {A : Hodge.Germs V} {B : Comparison A F} {l : ℕ} {depth : Fin l → ℕ}
    [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

namespace Polarized

variable (P : Polarized B depth) (T : Hodge.LatticeSystem A)
include P T

theorem quasi : AlgebraicBundle.Quasi F := fun _ _ Y => B.of_charts P.system T Y.some

theorem rational (h : RegularSingular F) : Rational F := RegularSingular.rational F h (P.quasi T)

theorem admissible (h : RegularSingular F) : AlgebraicBundle.Admissible F := .inl (P.rational T h)

variable {k v m : ℕ} {U : Locus.Domain X k} {ω : SharpLN.LN.RealSpace k → (p : Schemes.Point X) → Fin v → V p}
    {E : Set (SharpLN.LN.RealSpace ((k+m)+(v+v)))} {R : SharpLN.LN.RealSpace k → SharpLN.LN.RealSpace m → Prop}

/-- The comparison itself need not be definable. -/
theorem stratum (h : RegularSingular F) (hu : Locus.Charted U (Betti.reading B ω)) (he : Converse.Def Boxes.Leaves E)
    (ht : Betti.Branch U ω (fun t w => ∀ z, Bundle.read E t w z ↔ R t z) A) :
    AlgebraicBundle.Stratum R (Locus.domain U) :=
  .scheme (P.admissible T h) hu he ((Betti.branch_iff B U ω _).mp ht)

theorem graph {f : SharpLN.LN.RealSpace k → Hodge.Vec v}
    (h : RegularSingular F) (hu : Locus.Charted U (Betti.reading B ω))
    (ht : Betti.Branch U ω (fun t w => w = f t) A) :
    Converse.Def Boxes.Leaves (Cycles.mapGraph (Locus.domain U) (Grid.split ∘ f)) :=
  Locus.graph (P.admissible T h).frames hu ((Betti.branch_iff B U ω _).mp ht)

theorem global {f : SharpLN.LN.RealSpace k → Hodge.Vec v} (s : Fin v → Γ(M,⊤))
    (h : RegularSingular F) (hu : Locus.Semialgebraic U)
    (ht : Betti.Branch U (fun _ p i => B.sectionClass (s i) p) (fun t w => w = f t) A) :
    Converse.Def Boxes.Leaves (Cycles.mapGraph (Locus.domain U) (Grid.split ∘ f)) := by
  refine P.graph T h ?_ ht
  have he : Betti.reading B (fun (_ : SharpLN.LN.RealSpace k) p i => B.sectionClass (s i) p) = Locus.sections s := by
    funext t p a i
    rw [Betti.reading,Comparison.sectionClass,LinearEquiv.apply_symm_apply]
    rfl
  rw [he]
  exact Locus.Semialgebraic.sections U hu s

theorem local_graph {f : SharpLN.LN.RealSpace k → Hodge.Vec v} (S : Test X k) (s : Fin v → Γ(M,S.O))
    (h : RegularSingular F) (ht : HodgeComparison.Branch A S (fun i => B.sectionClass (s i)) f) :
    Converse.Def Boxes.Leaves (Cycles.mapGraph S.domain (Grid.split ∘ f)) :=
  S.graph s F f (S.sufficient F (P.admissible T h).frames) ((B.branch_iff S s f).mp ht)

end Polarized

structure Conclusions (B : Comparison A F) : Prop where
  parallel : ∀ l (d : Fin l → ℕ) (H : Filtration F d) (L : ∀ x, Hodge.Filtered (V x) l),
    Realizes B H L → ∀ i, Hodge.Parallel A (fun x v => v ∈ (L x).W i)
  charts : ∀ l (d : Fin l → ℕ) (H : Filtration F d) (L : ∀ x, Hodge.Filtered (V x) l),
    Realizes B H L → Hodge.Charts A L Curve d
  transport : ∀ x y (γ : Path x y) (a : Module.Dual ℂ (V x)), ∃! b, Betti.Travels A γ a b
  curves : ∀ l (d : Fin l → ℕ), Polarized B d → Hodge.LatticeSystem A → RegularSingular F → Rational F
  graph : ∀ l (d : Fin l → ℕ), Polarized B d → Hodge.LatticeSystem A → RegularSingular F →
    ∀ k v (U : Locus.Domain X k) (s : Fin v → Γ(M,⊤)) (f : SharpLN.LN.RealSpace k → Hodge.Vec v),
    Locus.Semialgebraic U → Betti.Branch U (fun _ p i => B.sectionClass (s i) p) (fun t w => w = f t) A →
    Converse.Def Boxes.Leaves (Cycles.mapGraph (Locus.domain U) (Grid.split ∘ f))

theorem conclusions (B : Comparison A F) : Conclusions B where
  parallel _ _ _ _ h := h.parallel
  charts _ _ _ _ h := h.charts
  transport _ _ := Betti.unique B
  curves _ _ P := P.rational
  graph _ _ P T h _ _ _ s _ := P.global T s h

structure Claims : Prop where
  split : ∀ (X : Schemes.Space) (N M : X.left.Modules) (f : N ⟶ M) [Mono f]
    [SheafOfModules.IsLocallyFree (cokernel f)] [SheafOfModules.IsFiniteType (cokernel f)], Map.Split f
  left : ∀ (X : Schemes.Space) (M : X.left.Modules) (D : DModule M) l (d : Fin l → ℕ),
    FilteredLeft D d → Nonempty (Filtration D.connection d)
  comparison : ∀ (X : Schemes.Space) (M : X.left.Modules) [Smooth X.hom]
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : Connection M)
    (V : Schemes.Point X → Type) [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    (A : Hodge.Germs V) (B : Comparison A F), Conclusions B

theorem verified : Claims where
  split _ _ _ f _ _ _ := Sheaves.locally_free_quotient f
  left _ _ _ _ _ P := ⟨P.algebraic.filtration⟩
  comparison _ _ _ _ _ _ _ _ _ _ B := conclusions B

end SharpPeriods.HodgeBundles
