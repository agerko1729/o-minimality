module

public import PeriodSpread.Diagram
public import PeriodSpread.Transition

@[expose] public section

/-!
# The geometric nilpotence criterion
-/

namespace SharpPeriods.Spread

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## From smooth equations and algebraic pullbacks to a differential diagram
-/

section Family

open SharpPeriods.Lattice Cartan
open scoped Classical

variable {J : Type} [Fintype J] (K : Type) [Field K] (B : Cartan.Index J)
  (R : J → Type) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]

/-- A finite algebraic diagram of smooth presentations. On
logarithmic patches the boundary pulls back to regular monomials. -/
structure Family where
  patch : ∀ j, Smooth K (R j)
  map : ∀ {i j}, B.below i j → (R i →ₐ[K] R j)
  comp : ∀ {i j k} (h : B.below i j) (g : B.below j k), (map g).comp (map h) = map (B.trans i j k h g)
  preserves : ∀ {i j} (g : B.below i j), (patch i).Preserves (patch j) (map g)

namespace Family

variable {K B R} (A : Family K B R) {H : Type} [Fintype H] {D : Calculus K H}

abbrev I := fun i => (A.patch i).Index

def atlas : Atlas K R := fun i => (A.patch i).toLocal

omit [Fintype H] in
theorem compatible {i j} (g : B.below i j) : (A.patch i).Compatible (A.patch j) D (A.map g) :=
  (A.preserves g).compatible _ _ _ _

variable (h : Commuting D)

def data : Cartan.Data B (total H A.I) R where
  frame i := (A.patch i).frame D
  commute i := (A.patch i).commutes h
  map g := (A.compatible (D := D) g).transition
  closed g := (A.compatible g).closed h
  comp g f := by
    have e := A.comp g f
    have u := A.compatible (D := D) (B.trans _ _ _ g f)
    rw [← e] at u
    rw [(A.compatible g).composition (A.compatible f) u]
    congr 1

theorem absolute : (A.data h).Absolute D where
  adapted _ _ g := (A.compatible g).adapted
  scalar _ _ g a := (A.map g).commutes a
  const j i k := (A.patch j).frame_const D i k
  lift j i k := (A.patch j).frame_lift D i k

def connection := (A.absolute h).connection

theorem connecting {w : Cochains (total H A.I) R} (hw : Alternates w)
    (hc : Cartan.base w ∈ (A.absolute h).groups.closed) (i : H) :
    (A.connection h).op i ((A.absolute h).groups.quotient (Cartan.base w)) =
      (A.absolute h).groups.quotient (one i ((A.data h).differential w)) :=
  (A.absolute h).connecting hw hc i

variable {n : ℕ} {U : Calculus K (Fin n)} (hu : Commuting U)

theorem straight : A.atlas.Straight (T := A.data hu) := by
  intro i j b
  change Fin (A.patch j).patch.m at b
  change ((A.patch j).frame U (.inl i)).op (((A.patch j).frame U (.inl i)).op ((A.patch j).toLocal.param b)) = 0
  rw [(A.patch j).frame_param,map_zero]

def Coherent := A.atlas.Coherent (A.absolute hu)

end Family

end Family

/-!
## The geometric nilpotence criterion
-/

section Theorem

open SharpPeriods.Lattice Descent Horizontal.Principal AlgebraicChart
open scoped Classical

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n a r d : ℕ}
  {D : Calculus K (Fin n)} (B : Descent.Connection D M)

/-- The geometric input consists of affine presentations, algebraic
restriction maps and finiteness of the ordinary Čech cohomology
of forms at fixed degree. No lift or arithmetic equations are
supplied. -/
def Origin : Prop :=
  ∃ (J : Type) (_ : Fintype J) (R : J → Type) (_ : ∀ j, CommRing (R j))
    (_ : ∀ j, Algebra K (R j)) (N : Cartan.Index J) (T : Family K N R) (h : Commuting D),
    T.Coherent h ∧ Nonempty (Gauss.Subquotient (T.connection h) B)

variable {B} [Algebra (FunctionField n) K] (E : Descent.Basis (FunctionField n) K d) (hD : Extends D ordinary)

include E hD in
theorem Origin.cartan (h : Origin B) : Cartan.Origin B := by
  obtain ⟨_,_,_,_,_,_,T,p,hc,⟨Q⟩⟩ := h
  exact T.atlas.origin (T.absolute p) E hD Q (T.straight p) hc

include E hD in
theorem Origin.arithmetic (F : Descent.Basis K M r) (h : Origin B) : B.Arithmetic F := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap (FunctionField n) K).injective
  exact (h.cartan E hD).arithmetic F

def Geometric (A : Affine n a) (Y : LocalCoeffs n a r) : Prop :=
  ∃ (d : ℕ) (K M : Type) (_ : Field K) (_ : Algebra (FunctionField n) K)
    (_ : AddCommGroup M) (_ : Module K M) (_ : Module (FunctionField n) M)
    (_ : IsScalarTower (FunctionField n) K M) (D : Calculus K (Fin n)) (G : Generic D A)
    (_ : Descent.Basis (FunctionField n) K d) (B : Descent.Connection D M)
    (F : Descent.Basis K M r) (T : ∀ i, Entries G (B.matrix F i)), G.Generates ∧ Origin B ∧ actual T = Y

theorem Geometric.cartan {A : Affine n a} {Y : LocalCoeffs n a r} (h : Geometric A Y) : Cartan.Geometric A Y := by
  obtain ⟨d,K,M,_,_,_,_,_,_,D,G,E,B,F,T,g,ha,rfl⟩ := h
  exact ⟨d,K,M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,D,G,E,B,F,T,
    g,ha.cartan E G.liftDeriv,rfl⟩

theorem Geometric.intrinsic {A : Affine n a} {Y : LocalCoeffs n a r} (h : Geometric A Y) : Intrinsic A Y :=
  h.cartan.intrinsic

structure Claims : Prop where
  base : ∀ (n d : ℕ) (K : Type) [Field K] [Algebra (FunctionField n) K] (D : Calculus K (Fin n))
    (_ : Descent.Basis (FunctionField n) K d), Extends D ordinary →
      Commuting D ∧ ∀ V : Set K, V.Finite → ∃ S, Supports D S ∧ V ⊆ S
  arithmetic : ∀ (n d r : ℕ) (K M : Type) [Field K] [Algebra (FunctionField n) K] [AddCommGroup M] [Module K M]
    (D : Calculus K (Fin n)) (_ : Descent.Basis (FunctionField n) K d) (B : Descent.Connection D M)
    (F : Descent.Basis K M r), Extends D ordinary → Origin B → B.Arithmetic F
  graph : ∀ n a r (A : Affine n a) (Y : LocalCoeffs n a r), Geometric A Y → Regular A Y ∧ PrincipalGraphs A Y

theorem verified : Claims where
  base _ _ _ _ _ _ E h := ⟨commute_base E h,fun _ hv => base E h hv⟩
  arithmetic _ _ _ _ _ _ _ _ _ _ E _ F hD h := h.arithmetic E hD F
  graph _ _ _ _ _ h := h.intrinsic.open_graph

end Theorem

end
end SharpPeriods.Spread
