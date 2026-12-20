module

public import PeriodAlgebraicBundle.Connection

@[expose] public section

/-! # Semialgebraic restrictions and algebraic evaluations -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle
open SharpLN.LN CategoryTheory AlgebraicGeometry Volumes Stokes.Description
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {k v m : ℕ}

/-- Regular functions on any open are evaluated using the scheme stalk map. -/
def value {O : X.left.Opens} (a : Γ(X.left,O)) (x : Schemes.Point X) :=
  if h : Schemes.origin x ∈ O then Stalk.char x (Stalk.scalar _ h a) else 0

theorem value_res {O : X.left.Opens} (U : Op X) (h : U.val ≤ O) (a : Γ(X.left,O))
    {x : Schemes.Point X} (hx : x ∈ Op.locus U) :
    Op.value U (Stalk.cutRing h a) x = value a x := by
  rw [← Stalk.char_germ x U hx,Stalk.scalar_cut (Schemes.origin x) h hx a,value,dite_eq_left (h hx)]

/-- An incidence in a finite list of regular functions. Taking the generators
of an affine coordinate ring includes every semialgebraic restriction in that chart. -/
structure Test (X : Schemes.Space) (k : ℕ) where
  O : X.left.Opens
  compact : IsCompact (O : Set X.left)
  j : ℕ
  u : Fin j → Γ(X.left,O)
  cut : Set (RealSpace (k+(j+j)))
  semi : Described (· ∈ cut)

namespace Test

variable (T : Test X k)

def slot (p : Schemes.Point X) := fun i => value (T.u i) p
def allowed (x : RealSpace k) (p : Schemes.Point X) :=
  Schemes.origin p ∈ T.O ∧ Bundle.related T.cut x (T.slot p)

def domain := {x | ∃ p, T.allowed x p}

variable (ω : Fin v → Γ(M,T.O))
def read (p : Schemes.Point X) (a : Dual M p) := fun i => a.eval (ω i)

def Period (F : Connection M) (E : Set (RealSpace ((k+m)+(v+v)))) (V : RealSpace k → RealSpace m → Prop) :=
  ∀ x p, T.allowed x p → ∃ a : Dual M p, ∀ (γ : unitInterval → RealSpace k) (δ : unitInterval → Schemes.Point X),
    Continuous γ → Continuous δ → γ 0 = x → δ 0 = p → (∀ t, T.allowed (γ t) (δ t)) →
    ∃ w : ∀ t, Dual M (δ t), HEq (w 0) a ∧ Along F δ w ∧
      ∀ z, Bundle.read E (γ 1) (T.read ω (δ 1) (w 1)) z ↔ V (γ 1) z

variable (F : Connection M) (C : Chart M) (s : C.Pieces) (h : C.U.val ≤ T.O)

def patch : General.Chart T.j v where
  n := C.n
  a := C.Q.a
  r := C.r
  chart := C.part s
  equation := (C.system F s).localMatrix
  map i := fraction C.Q (Stalk.cutRing h (T.u i))
  regular _ _ _ := regular_fraction _ _ _
  pairing i := C.repr (Stalk.cut M h (ω i))

theorem base {z : C.Ambient} (hz : z ∈ C.full.part) :
    (T.patch ω F C s h).base z = T.slot (C.enter s z) := by
  funext i
  exact (value_fraction _ _ _).trans ((C.enter_value s hz _).symm.trans (value_res _ h _ (C.mem s z)))

theorem pairing {z : C.Ambient} (hz : z ∈ C.full.part) (w : Dual M (C.enter s z)) :
    (T.patch ω F C s h).value z (C.vector _ w) = T.read ω _ w := by
  funext i
  exact (C.eval_repr s hz _ w).symm.trans (w.restrict h (C.mem s z) (ω i))

end Test

end SharpPeriods.AlgebraicBundle


end

/-! ## Continuation gives definable scalar pairings -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Test
open SharpLN.LN CategoryTheory AlgebraicGeometry Volumes Stokes.Description
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {k v m : ℕ}

open Boxes Converse

variable (T : Test X k) (ω : Fin v → Γ(M,T.O)) (F : Connection M)
    (C : Chart M) (s : C.Pieces) (h : C.U.val ≤ T.O)
    {E : Set (RealSpace ((k+m)+(v+v)))} {V : RealSpace k → RealSpace m → Prop}

private theorem same {x y : Schemes.Point X} (e : x = y) {a : Dual M x} {b : Dual M y} (f : HEq a b) :
    C.vector x a = C.vector y b := by
  subst y
  rw [eq_of_heq f]

theorem enters {x : RealSpace (Descent.size k C.n C.Q.a)} (hx : x ∈ (T.patch ω F C s h).incidence T.cut) :
    T.allowed (initial x) (C.enter s (Grid.join x)) := by
  refine ⟨h (C.mem s _),?_⟩
  exact (congrArg (Bundle.related T.cut (initial x)) (T.base ω F C s h (C.part_sub s hx.1))).mp hx.2

theorem continued (hp : T.Period ω F E V) :
    Descent.Continued (C.part s) (C.system F s).localMatrix ((T.patch ω F C s h).incidence T.cut)
      ((T.patch ω F C s h).read ⁻¹' E) V := by
  intro x hx
  obtain ⟨a,ha⟩ := hp _ _ (T.enters ω F C s h hx)
  refine ⟨C.vector _ a,fun y γ hγ => ?_⟩
  let b : unitInterval → RealSpace k := fun t => initial (γ t)
  let z : unitInterval → C.Ambient := fun t => Grid.join (γ t)
  let δ := C.enter s ∘ z
  have hb : Continuous b := continuous_pi fun i => (continuous_apply _).comp γ.continuous
  have hz : Continuous z := Grid.join_continuous.comp γ.continuous
  have he (t) : z t ∈ (C.part s).part := (hγ t).1
  have hd : Continuous δ := (C.enter_cont s).comp_continuous hz (fun t => C.part_sub s (he t))
  have h₀ : δ 0 = C.enter s (Grid.join x) := by simp [δ,z]
  obtain ⟨w,hw,ht,hv⟩ := ha b δ hb hd (by simp [b]) h₀ (fun t => T.enters ω F C s h (hγ t))
  refine ⟨fun t => C.vector _ (w t),C.germs s z hz he w ht,same C h₀ hw,fun u => ?_⟩
  have hh := T.pairing ω F C s h (C.part_sub s (he 1)) (w 1)
  change (T.patch ω F C s h).value (z 1) (C.vector (δ 1) (w 1)) = T.read ω (δ 1) (w 1) at hh
  simp only [z,Path.target] at hh
  let P := T.patch ω F C s h
  have h' : P.read (Fin.append (Fin.append y u) (Grid.split (C.vector (δ 1) (w 1)))) =
      Fin.append (Fin.append (initial y) u) (Grid.split (T.read ω (δ 1) (w 1))) :=
    (P.read_at y u _).trans (congrArg (fun a => Fin.append (Fin.append (initial y) u) (Grid.split a)) hh)
  exact (iff_of_eq (congrArg (· ∈ E) h')).trans (by simpa only [Bundle.read,b,Path.target] using hv u)

theorem project (hg : Descent.GraphsOn (C.part s) (C.system F s).localMatrix 1)
    (he : Def Leaves E) (hp : T.Period ω F E V) :
    Def Leaves (Continuation.outputs (initial '' (T.patch ω F C s h).incidence T.cut) V) := by
  let P := T.patch ω F C s h
  refine Continuation.outputs_image _ _ (Copy.left ..) ?_
  exact General.continued (C.regular F s) hg (P.test (C.part_signs s) T.semi) (fun _ hx => hx.1)
    (Bundle.pull_def P.read_scalar he) (T.continued ω F C s h hp)

end SharpPeriods.AlgebraicBundle.Test


end

/-! ## Assembling finite affine covers -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle
open SharpLN.LN CategoryTheory AlgebraicGeometry Volumes Stokes.Description
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {k v m : ℕ}

open Boxes Converse

def DefinableFrames (F : Connection M) :=
  ∀ (C : Chart M) (s : C.Pieces), Descent.GraphsOn (C.part s) (C.system F s).localMatrix 1

namespace Test

variable (T : Test X k) (ω : Fin v → Γ(M,T.O)) (F : Connection M)
    {E : Set (RealSpace ((k+m)+(v+v)))} {V : RealSpace k → RealSpace m → Prop}

theorem to_patch {x : RealSpace k} {p : Schemes.Point X} (hx : T.allowed x p)
    (C : Chart M) (h : C.U.val ≤ T.O) (hc : p ∈ Op.locus C.U) :
    ∃ s : C.Pieces, x ∈ initial '' (T.patch ω F C s h).incidence T.cut := by
  let z := C.loc p
  have hz := C.loc_mem hc
  let s : C.Pieces := sheet C.full ⟨z,hz⟩
  have hs : z ∈ (C.part s).part := by rw [C.part_eq]; exact mem_connectedComponentIn hz
  refine ⟨s,?_⟩
  rw [General.Chart.image]
  refine ⟨_,⟨z,hs,rfl⟩,?_⟩
  rw [T.base ω F C s h hz,C.enter_loc s hc]
  exact hx.2

/-- One good local frame near each scheme point is enough. -/
def Sufficient :=
  ∀ x ∈ T.O, ∃ C : Chart M, x ∈ C.U.val ∧ C.U.val ≤ T.O ∧
    ∀ s : C.Pieces, Descent.GraphsOn (C.part s) (C.system F s).localMatrix 1

theorem assemble (ha : T.Sufficient F) (he : Def Leaves E) (hp : T.Period ω F E V) :
    Def Leaves (Continuation.outputs T.domain V) := by
  choose C hc hs hg using fun x : T.O => ha x x.property
  obtain ⟨J,hJ⟩ := T.compact.elim_finite_subcover (fun x => ((C x).U.val : Set X.left))
    (fun x => (C x).U.val.isOpen) (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hc ⟨x,h⟩⟩)
  let L := (j : J) × (C j.val).Pieces
  let A (i : L) := T.patch ω F (C i.1.val) i.2 (hs _)
  have hu : T.domain = ⋃ i, initial '' (A i).incidence T.cut := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨p,hx⟩
      obtain ⟨j,hj,hp'⟩ := mem_iUnion₂.mp (hJ hx.1)
      obtain ⟨s,h⟩ := T.to_patch ω F hx (C j) (hs j) hp'
      exact ⟨⟨⟨j,hj⟩,s⟩,h⟩
    rintro ⟨⟨j,s⟩,y,hy,rfl⟩
    exact ⟨_,T.enters ω F (C j.val) s (hs _) hy⟩
  exact General.outputs_union hu fun i => T.project ω F (C i.1.val) i.2 (hs _) (hg _ _) he hp

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem sufficient (ha : DefinableFrames F) : T.Sufficient F := by
  intro x hx
  obtain ⟨C,hc,h⟩ := shrink M T.O x hx
  exact ⟨C,hc,h,ha C⟩

end Test

end SharpPeriods.AlgebraicBundle


end

/-! ## Single-valued branches over semialgebraic restrictions -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle
open SharpLN.LN CategoryTheory AlgebraicGeometry Volumes Stokes.Description
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {k v m : ℕ}

open Boxes Converse
namespace Test

variable (T : Test X k) (ω : Fin v → Γ(M,T.O)) (F : Connection M) (f : RealSpace k → Space v)

/-- Single-valuedness concerns the scalar outputs. The initial functional
at a slot need not be fixed by the monodromy of the entire bundle. -/
def Single :=
  ∀ x p, T.allowed x p → ∃ a : Dual M p, ∀ (γ : unitInterval → RealSpace k) (δ : unitInterval → Schemes.Point X),
    Continuous γ → Continuous δ → γ 0 = x → δ 0 = p → (∀ t, T.allowed (γ t) (δ t)) →
    ∃ w : ∀ t, Dual M (δ t), HEq (w 0) a ∧ Along F δ w ∧ T.read ω (δ 1) (w 1) = f (γ 1)

theorem period (hf : T.Single ω F f) :
    T.Period ω F (Bundle.outputEquals k v) (fun t y => y = Grid.split (f t)) := by
  intro x p hx
  obtain ⟨a,ha⟩ := hf x p hx
  refine ⟨a,fun γ δ hγ hδ hx hp ht => ?_⟩
  obtain ⟨w,hw,h,he⟩ := ha γ δ hγ hδ hx hp ht
  exact ⟨w,hw,h,fun y => by simp [Bundle.outputEquals,Bundle.read,he]⟩

theorem graph (ha : T.Sufficient F) (hf : T.Single ω F f) :
    Def Leaves (Cycles.mapGraph T.domain (Grid.split ∘ f)) :=
  T.assemble ω F ha (Def.signs Leaves (Bundle.output_test k v).choose_spec) (T.period ω F f hf)

/-- A branch represented locally by horizontal sections, including when
it is only defined on the semialgebraic incidence. -/
def Local (w : RealSpace k → DualSection M) :=
  ∀ (x : RealSpace k) (p : Schemes.Point X), T.allowed x p → ∃ U : Set (Schemes.Point X), IsOpen U ∧ p ∈ U ∧ ∃ g : DualSection M, Horizontal F U g ∧
    ∀ᶠ y : RealSpace k × Schemes.Point X in 𝓝 (x,p), T.allowed y.1 y.2 → w y.1 y.2 = g y.2

theorem single {w : RealSpace k → DualSection M} (hw : T.Local F w)
    (he : ∀ x p, T.allowed x p → T.read ω p (w x p) = f x) : T.Single ω F f := by
  intro x p hx
  refine ⟨w x p,fun γ δ hγ hδ e h hT => ⟨fun t => w (γ t) (δ t),?_,?_,he _ _ (hT 1)⟩⟩
  · subst x; subst p; rfl
  intro t
  obtain ⟨U,hU,hx,g,hg,hy⟩ := hw _ _ (hT t)
  exact ⟨U,hU,hx,g,hg,((hγ.prodMk hδ).continuousAt.eventually hy).mono fun i hi => hi (hT i)⟩

end Test

end SharpPeriods.AlgebraicBundle
