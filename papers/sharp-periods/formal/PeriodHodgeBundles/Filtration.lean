module

public import PeriodHodgeBundles.Flat
public import PeriodAlgebraicBundle.Operators

@[expose] public section

/-! # Algebraic subbundles and the filtration on each graded piece -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.HodgeBundles

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicBundle HodgeComparison
open scoped AlgebraicGeometry Schemes
variable {X : Schemes.Space}

/-- A subbundle of the given algebraic vector bundle. -/
structure Part (M : X.left.Modules) where
  N : X.left.Modules
  [free : SheafOfModules.IsLocallyFree N]
  [finite : SheafOfModules.IsFiniteType N]
  i : N ⟶ M
  [mono : Mono i]
  split : Map.Split i

attribute [instance] Part.free Part.finite Part.mono

variable {M N : X.left.Modules} {F : Connection M}
    {V : Schemes.Point X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {A : Hodge.Germs V} (B : Comparison A F)

namespace Part

/-- The usual local freeness assumptions on the sheaf and its quotient
suffice to construct a subbundle. -/
def ofQuotient [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
    (f : N ⟶ M) [Mono f] [SheafOfModules.IsLocallyFree (cokernel f)] [SheafOfModules.IsFiniteType (cokernel f)] :
    Part M := ⟨N,f,Sheaves.locally_free_quotient f⟩

variable (S T : Part M)

def sections (U : Op X) := (Map.app S.i U.val).range
def space (x : Schemes.Point X) := Map.space S.i x B

instance : LE (Part M) := ⟨fun S T => ∀ U, S.sections U ≤ T.sections U⟩

def Lowers (F : Connection M) := Map.Lowers S.i T.i F

theorem Lowers.mem (h : Lowers S T F) (U : Op X) (δ : Derivation ℂ (Op.ring U) (Op.ring U))
    {a : Op.sections U M} (ha : a ∈ S.sections U) : (F.affine U).apply δ a ∈ T.sections U := by
  obtain ⟨b,rfl⟩ := ha
  exact h U δ b

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem le_space (h : S ≤ T) (x : Schemes.Point X) : S.space B x ≤ T.space B x := by
  obtain ⟨C,hc,⟨E⟩⟩ := Flat.joint M S.N x
  rw [space,Map.Frame.spans S.i x B E hc,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  obtain ⟨w,he⟩ := h C.U (LinearMap.mem_range_self (Map.app S.i C.U.val) (E.frame le_rfl i))
  change B.sectionClass (Map.app S.i C.U.val (E.frame le_rfl i)) x ∈ T.space B x
  rw [← he]
  exact Map.section_mem _ _ _ _

end Part

variable {l : ℕ} (F : Connection M) (depth : Fin l → ℕ)

/-- The inverse images of the Hodge steps in each weight piece.
The differential conditions refer only to the algebraic sheaf. -/
structure Filtration where
  W : Fin (l+1) → Part M
  H : Fin l → ℕ → Part M
  stable : ∀ i, (W i).Lowers (W i) F
  lower : ∀ i j, j ≤ depth i → (H i (j+1)).Lowers (H i j) F
  upper : ∀ i j, j ≤ depth i+1 → H i j ≤ W i.succ
  decreasing : ∀ i j, j ≤ depth i → H i (j+1) ≤ H i j

variable {F depth}

structure Realizes (B : Comparison A F) (S : Filtration F depth) (L : ∀ x, Hodge.Filtered (V x) l) : Prop where
  weight : ∀ x i, (S.W i).space B x = (L x).W i
  step : ∀ x i j, j ≤ depth i+1 → (S.H i j).space B x = (L x).step i j

end SharpPeriods.HodgeBundles


end

/-! ## Algebraic filtrations give holomorphic Griffiths charts -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.HodgeBundles.Realizes

open AlgebraicGeometry CategoryTheory AlgebraicBundle HodgeComparison
open scoped AlgebraicGeometry Schemes
variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}
    {V : Schemes.Point X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {A : Hodge.Germs V} {B : Comparison A F} {l : ℕ} {depth : Fin l → ℕ}
    [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    {L : ∀ x, Hodge.Filtered (V x) l} {S : Filtration F depth} (h : Realizes B S L)
include h

theorem parallel (i : Fin (l+1)) : Hodge.Parallel A (fun x v => v ∈ (L x).W i) := by
  simp only [← h.weight]
  exact Map.parallel (S.stable i) B

theorem fixed {x : Schemes.Point X} (D : Local F) (hx : x ∈ D.O) (i : Fin (l+1)) :
    ∀ᶠ y in 𝓝 x, Flat.pull B D y ((L y).W i) = Flat.pull B D x ((L x).W i) := by
  simp only [← h.weight]
  exact Flat.fixed B D _ (S.W i).split (Map.parallel (S.stable i) B) hx

theorem upper (x : Schemes.Point X) (i : Fin l) (j : ℕ) (hj : j ≤ depth i+1) :
    (L x).step i j ≤ (L x).W i.succ := by
  rw [← h.weight,← h.step _ _ _ hj]
  exact Part.le_space B _ _ (S.upper i j hj) x

theorem charts : Hodge.Charts A L Curve depth := by
  intro p z hp i
  let x := p z
  obtain ⟨D,hx,_⟩ := solutions F x univ_mem
  let W := fun k => Flat.pull B D x ((L x).W k)
  let H := fun j t => Flat.pull B D (p t) ((L (p t)).step i j)
  obtain ⟨T⟩ := coordinate_slice (W i.castSucc) (W i.succ)
  let E := (Flat.frame B D).comp T.lift
  refine ⟨T.d,E,fun v => Flat.flat B D hx (T.lift v),?_,?_⟩
  · refine ⟨fun v => T.high_mem v,fun v hv => T.adapted.independent v hv,fun v hv => ?_⟩
    obtain ⟨a,rfl⟩ := Flat.onto B D hx v
    obtain ⟨s,hs⟩ := T.adapted.spans a hv
    change Flat.evaluate B D x (a - T.lift s) ∈ (L x).W i.castSucc at hs
    rw [map_sub] at hs
    exact ⟨s,hs⟩
  intro j hj
  have hh (b : ℕ) (hb : b ≤ depth i+1) : ∀ᶠ t in 𝓝 z, W i.castSucc ≤ H b t ∧ H b t ≤ W i.succ := by
    filter_upwards [(curve_continuous hp).eventually (h.fixed D hx i.castSucc),
      (curve_continuous hp).eventually (h.fixed D hx i.succ)] with t ht ht'
    unfold W
    rw [← ht,← ht']
    exact ⟨fun _ h' => (L (p t)).contains i b h',fun _ h' => h.upper _ _ _ hb h'⟩
  have h₁ := hh (j+1) (Nat.succ_le_succ hj)
  have h₀ := (hh j (hj.trans (Nat.le_succ _))).self_of_nhds
  have hq : Projection (H (j+1)) (H j z) z := by
    unfold H
    simp only [← h.step _ i (j+1) (Nat.succ_le_succ hj),← h.step _ i j (hj.trans (Nat.le_succ _))]
    exact Flat.projector B D _ _ hp hx (S.H i (j+1)).split (Part.le_space B _ _ (S.decreasing i j hj) x)
      (S.lower i j hj)
  have hproj := hq.descend T h₁ h₀.1 h₀.2
  exact Projection.step (S := fun k w => (H k w).comap T.lift) hproj

end SharpPeriods.HodgeBundles.Realizes


end

/-! ## Inducing the Hodge filtration from a pair of algebraic filtrations -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.HodgeBundles

open AlgebraicGeometry CategoryTheory AlgebraicBundle
open scoped AlgebraicGeometry

variable {X : Schemes.Space} {M : X.left.Modules} {l : ℕ} (F : Connection M) (depth : Fin l → ℕ)

/-- A weight filtration and a descending Hodge filtration. `H` is the
inverse image of the induced step on the graded piece. Its sections on
affine opens are the indicated sum of the intersection and the lower
weight. The offset permits any finite range of Hodge indices. -/
structure Bifiltered where
  W : Fin (l+1) → Part M
  G : ℤ → Part M
  H : Fin l → ℕ → Part M
  shift : Fin l → ℤ
  induced : ∀ (i : Fin l) (j : ℕ), j ≤ depth i+1 → ∀ U,
    (H i j).sections U = (W i.castSucc).sections U ⊔ ((W i.succ).sections U ⊓ (G (shift i+j)).sections U)
  increases : ∀ i : Fin l, W i.castSucc ≤ W i.succ
  decreases : ∀ p, G (p+1) ≤ G p
  stable : ∀ i, (W i).Lowers (W i) F
  griffiths : ∀ p, (G (p+1)).Lowers (G p) F

variable {F depth} (B : Bifiltered F depth)

namespace Bifiltered

variable (i : Fin l) (j : ℕ)

theorem upper (h : j ≤ depth i + 1) : B.H i j ≤ B.W i.succ := by
  intro U
  rw [B.induced i j h U]
  exact sup_le (B.increases i U) inf_le_left

theorem decreasing (h : j ≤ depth i) : B.H i (j+1) ≤ B.H i j := by
  intro U
  rw [B.induced i (j+1) (Nat.succ_le_succ h) U,B.induced i j (h.trans (Nat.le_succ _)) U,
    Nat.cast_add,Nat.cast_one,← add_assoc]
  exact sup_le_sup_left (inf_le_inf_left _ (B.decreases _ U)) _

theorem lower (h : j ≤ depth i) : (B.H i (j+1)).Lowers (B.H i j) F := by
  intro U δ w
  let a := Map.app (B.H i (j+1)).i U.val w
  change (F.affine U).apply δ a ∈ (B.H i j).sections U
  have e : a ∈ (B.H i (j+1)).sections U := ⟨w,rfl⟩
  rw [B.induced i (j+1) (Nat.succ_le_succ h) U,Nat.cast_add,Nat.cast_one,← add_assoc] at e
  obtain ⟨x,hx,y,hy,ha⟩ := Submodule.mem_sup.mp e
  rw [B.induced i j (h.trans (Nat.le_succ _)) U,← ha,map_add]
  exact Submodule.add_mem_sup ((B.stable i.castSucc).mem _ _ U δ hx)
    ⟨(B.stable i.succ).mem _ _ U δ hy.1,(B.griffiths _).mem _ _ U δ hy.2⟩

def filtration : Filtration F depth := ⟨B.W,B.H,B.stable,B.lower,B.upper,B.decreasing⟩

end Bifiltered

end SharpPeriods.HodgeBundles


end

/-! ## Filtered left differential modules on the smooth stratum -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.HodgeBundles

open AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry
variable {X : Schemes.Space} {M : X.left.Modules} (D : DModule M)

/-- A differential operator of order at most `n` takes descending
Hodge step `p+n` into step `p`. -/
def Respects (G : ℤ → Part M) := ∀ (U : Op X) (P : Operators.ring (Op.ring U))
    (n : ℕ), Operators.Order (n+1) P.val → ∀ p, ∀ s ∈ (G (p+n)).sections U,
      (D.affine U).act P s ∈ (G p).sections U

def Preserves (S : Part M) := ∀ (U : Op X) (P : Operators.ring (Op.ring U)),
    ∀ s ∈ S.sections U, (D.affine U).act P s ∈ S.sections U

theorem Preserves.stable {S : Part M} (h : Preserves D S) : S.Lowers S D.connection :=
  fun U δ s => h U (Operators.field δ) _ (LinearMap.mem_range_self _ s)

theorem Respects.griffiths {G : ℤ → Part M} (h : Respects D G) (p : ℤ) :
    (G (p+1)).Lowers (G p) D.connection := by
  intro U δ s
  exact h U (Operators.field δ) 1 (Operators.Order.deriv δ) p _ (LinearMap.mem_range_self _ s)

variable {l : ℕ} (depth : Fin l → ℕ)

/-- Algebraic filtrations of a left differential module with their
steps on the weight quotients, written as inverse images. -/
structure FilteredLeft where
  W : Fin (l+1) → Part M
  G : ℤ → Part M
  H : Fin l → ℕ → Part M
  shift : Fin l → ℤ
  induced : ∀ (i : Fin l) (j : ℕ), j ≤ depth i+1 → ∀ U,
    (H i j).sections U = (W i.castSucc).sections U ⊔ ((W i.succ).sections U ⊓ (G (shift i+j)).sections U)
  increases : ∀ i : Fin l, W i.castSucc ≤ W i.succ
  decreases : ∀ p, G (p+1) ≤ G p
  submodule : ∀ i, Preserves D (W i)
  compatible : Respects D G

variable {D depth}
def FilteredLeft.algebraic (P : FilteredLeft D depth) : Bifiltered D.connection depth :=
  ⟨P.W,P.G,P.H,P.shift,P.induced,P.increases,P.decreases,fun i => Preserves.stable D (P.submodule i),
    Respects.griffiths D P.compatible⟩

end SharpPeriods.HodgeBundles


end

/-! ## Constructing a mixed variation from algebraic filtrations and fiber polarizations -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.HodgeBundles

open AlgebraicGeometry CategoryTheory AlgebraicBundle HodgeComparison
open scoped AlgebraicGeometry Schemes
variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}
    {V : Schemes.Point X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {A : Hodge.Germs V} (B : Comparison A F) {l : ℕ} {depth : Fin l → ℕ}

/-- The algebraic filtration, its realization on Betti fibers, and
a parallel polarization on each weight quotient. -/
structure Polarized (B : Comparison A F) (depth : Fin l → ℕ) where
  algebraic : Filtration F depth
  L : ∀ x, Hodge.Filtered (V x) l
  realizes : Realizes B algebraic L
  form : ∀ i x, ∀ a ∈ A x, ∀ b ∈ A x, a x ∈ (L x).W i.succ → b x ∈ (L x).W i.succ →
    ∀ᶠ y in 𝓝 x, (L y).form i (a y) (b y) = (L x).form i (a x) (b x)
  point : ∀ x i, ∃ (d : ℕ) (s : Hodge.Vec d →ₗ[ℂ] V x),
    (L x).BasisMod i s ∧ Nonempty ((L x).Presentation i (depth i) s)

variable {B} [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

def Polarized.system (S : Polarized B depth) : Hodge.MixedSystem A Curve l :=
  ⟨depth,S.L,S.realizes.parallel,S.form,S.point,S.realizes.charts⟩

end SharpPeriods.HodgeBundles
