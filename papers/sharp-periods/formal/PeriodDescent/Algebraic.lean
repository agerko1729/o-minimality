module

public import PeriodDescent.Embedding
public import PeriodDescent.Generic

@[expose] public section

/-!
# Graph theorem for an intrinsic algebraic differential module
-/

namespace SharpPeriods.Descent

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Specializing restriction of scalars on an ordinary étale patch
-/

section Data

open SharpLN.LN Boxes AlgebraicChart Horizontal Horizontal.Principal SharpPeriods.Lattice Matrix MvPolynomial

variable {n a m r s : ℕ} {L : Type} [Field L] [Algebra (FunctionField n) L]
  {H : Calculus L (Fin n)} {A : Affine n a} (G : Generic H A)

/-- Fractions representing a field matrix at every point of the
chosen patch. -/
structure Entries (Q : Matrix (Fin m) (Fin r) L) where
  map : Fin m → Fin r → Fraction (n+a)
  regular : ∀ x ∈ A.part, ∀ i j, (map i j).regular x
  represents : ∀ i j, Represents G.pol (map i j) (Q i j)

namespace Entries

variable {G} {Q : Matrix (Fin m) (Fin r) L} (E : Entries G Q)

def actual := values E.map

theorem eval {x : Space (n+a)} (hx : x ∈ A.part) (i j) : Eval G.pol x (Q i j) (E.actual x i j) :=
  ⟨_,E.regular x hx i j,E.represents i j,rfl⟩

theorem analytic (i j) : AnalyticOnNhd ℂ (fun x => E.actual x i j) A.part :=
  fun x hx => (E.map i j).analytic (E.regular x hx i j)

theorem diff {x : Space (n+a)} (hx : x ∈ A.part) (i j k) :
    Eval G.pol x (H.diff i (Q j k)) (derivative A E.actual i x j k) :=
  G.derivative hx _ (E.represents j k) (E.regular _ hx j k)

end Entries

variable {M : Type*} [AddCommGroup M] [Module L M] [Module (FunctionField n) M] [IsScalarTower (FunctionField n) L M]
  (B : Connection H M) (E : Basis (FunctionField n) M m) (F : Basis L M r)
  {P : CPoly n} {C : Ordinary.Numerators n m}
  (R : Realization (B.restrict G.liftDeriv) E P C)

/-- The three matrices are algebraic expressions for the original
connection and two frames of its space of rows. The differential
identities between them are consequences of these expressions. -/
structure Algebraic where
  coeff : ∀ i, Entries G (B.matrix F i)
  forward : Entries G (rows E F)
  inverse : Entries G (back E F)

namespace Algebraic

variable {B E F G} (Z : Algebraic G B E F)

def localEquation : LocalCoeffs n a r := fun i => (Z.coeff i).actual

theorem cancel {x : Space (n+a)} (hx : x ∈ A.part) : Z.inverse.actual x * Z.forward.actual x = 1 := by
  ext i j
  have h : Eval G.pol x ((back E F * rows E F) i j) ((Z.inverse.actual x * Z.forward.actual x) i j) :=
    Eval.sum fun t => (Z.inverse.eval hx i t).mul (Z.forward.eval hx t j)
  rw [identity] at h
  apply Eval.equal (G.points _ hx) h
  simp only [Matrix.one_apply]
  split <;> first | exact Eval.one | exact Eval.zero

theorem rule {x : Space (n+a)} (hx : x ∈ A.part) (hp : eval (A.u x) P ≠ 0) (i : Fin n) :
    derivative A Z.forward.actual i x + Z.forward.actual x * Z.localEquation i x =
      lifted A R.system i x * Z.forward.actual x := by
  ext p q
  have h₁ := Z.forward.diff hx i p q
  have h₂ := Eval.sum fun t => (Z.forward.eval hx p t).mul ((Z.coeff i).eval hx t q)
  have h₃ := Eval.sum fun t => (G.entry hx C hp i p t).mul (Z.forward.eval hx t q)
  have he := congrArg (fun T => T p q) (intertwines E F B G.liftDeriv i)
  rw [← R.matrix] at he
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.map_apply,Matrix.of_apply] at he
  rw [← he] at h₃
  exact Eval.equal (G.points _ hx) (h₁.add h₂) h₃

def embedding (hp : ∀ x ∈ A.part, eval (A.u x) P ≠ 0) : Embedding A Z.localEquation R.system where
  rows := Z.forward.actual
  recover := Z.inverse.map
  regular := Z.inverse.regular
  inverse _ h := Z.cancel h
  analytic := Z.forward.analytic
  rule x h := Z.rule R h (hp x h)

end Algebraic

end Data

/-!
## Restricting to the regular part of the projection
-/

section Cut

open SharpLN SharpLN.LN Boxes AlgebraicChart Horizontal Horizontal.Principal SharpPeriods.Lattice Matrix MvPolynomial
open Converse (Def)
open Stokes.Description

variable {n a m r k v : ℕ} {A : Affine n a} {S : Set (Space (n+a))} (ho : IsOpen S)
  {Y : LocalCoeffs n a r} {W : Set (RealSpace (size k n a))}
  {Q : Fin v → Fin r → Fraction (n+a)} {f : RealSpace k → Space v}

theorem Solves.cut {U : Set (Space (n+a))} {X : Space (n+a) → Horizontal.Vector r}
    (h : Solves A Y U X) : Solves (A.cut S ho) Y U X := by
  have hm : (A.cut S ho).part ∩ U ⊆ A.part ∩ U := fun _ hx => ⟨(Affine.cut_part.mp hx.1).1,hx.2⟩
  exact ⟨fun j x hx => h.1 j x (hm hx),fun x hx => h.2 x (hm hx)⟩

theorem Germs.cut {α : Type*} [TopologicalSpace α] {p : α → Space (n+a)} {w : α → Horizontal.Vector r}
    (h : Germs A Y p w) : Germs (A.cut S ho) Y p w := by
  intro t
  obtain ⟨U,hU,hp,X,hX,he⟩ := h t
  exact ⟨U,hU,hp,X,hX.cut ho,he⟩

theorem Single.cut (h : Single A Y W Q f) : Single (A.cut S ho) Y W Q f := by
  intro x hx
  obtain ⟨c,hc⟩ := h x hx
  refine ⟨c,fun y γ hγ => ?_⟩
  obtain ⟨w,hw,h₀,h₁⟩ := hc y γ hγ
  exact ⟨w,hw.cut ho,h₀,h₁⟩

variable {L : Type} [Field L] [Algebra (FunctionField n) L] {H : Calculus L (Fin n)}
  (G : Generic H A)

def Generic.cut : Generic H (A.cut S ho) :=
  ⟨G.pol,G.constants,G.params,G.equations,fun _ hx => G.points _ (Affine.cut_part.mp hx).1,G.liftDeriv⟩

variable {G}

def Entries.cut {Q : Matrix (Fin m) (Fin r) L} (T : Entries G Q) : Entries (G.cut ho) Q :=
  ⟨T.map,fun _ hx => T.regular _ (Affine.cut_part.mp hx).1,T.represents⟩

variable {M : Type*} [AddCommGroup M] [Module L M] [Module (FunctionField n) M] [IsScalarTower (FunctionField n) L M]
  {B : Connection H M} {E : Basis (FunctionField n) M m} {F : Basis L M r}

def Algebraic.cut (Z : Algebraic G B E F) : Algebraic (G.cut ho) B E F :=
  ⟨fun i => (Z.coeff i).cut ho,Z.forward.cut ho,Z.inverse.cut ho⟩

variable {P : CPoly n} {C : Ordinary.Numerators n m} (R : Realization (B.restrict G.liftDeriv) E P C)
  (Z : Algebraic G B E F)

def locus (A : Affine n a) (P : CPoly n) := {x | eval (A.u x) P ≠ 0}

theorem locus_open (A : Affine n a) (P : CPoly n) : IsOpen (locus A P) :=
  isOpen_ne_fun ((continuous_eval P).comp (continuous_pi A.u_continuous)) continuous_const

include R in
theorem Algebraic.graph (ha : (B.restrict G.liftDeriv).Arithmetic E)
    (hW : Described (· ∈ W)) (hm : MapsTo Grid.join W A.part)
    (hb : ∀ x ∈ W, eval (A.u (Grid.join x)) P ≠ 0)
    (hc : Single A Z.localEquation W Q f) : Def Leaves (Descent.graph W f) := by
  have ho := locus_open A P
  let Z' := Z.cut ho
  let T := Z'.embedding R (fun _ h => (Affine.cut_part.mp h).2)
  have hv : Single (A.cut _ ho) Z'.localEquation W Q f := hc.cut ho
  exact T.graph R.nonzero R.onPrincipal (R.nilModel ha).some hW
    (fun _ h => Affine.cut_part.mpr ⟨hm h,hb _ h⟩) hb hv

end Cut

/-!
## Graph theorem for an intrinsic algebraic differential module
-/

section Bound

open SharpLN SharpLN.LN Boxes AlgebraicChart Horizontal Horizontal.Principal SharpPeriods.Lattice Matrix MvPolynomial
open Converse (Def)
open Stokes.Description

variable {n a d r k v : ℕ} {A : Affine n a}
  {L : Type} [Field L] [Algebra (FunctionField n) L] {H : Calculus L (Fin n)}
  {G : Generic H A} {M : Type*} [AddCommGroup M] [Module L M] [Module (FunctionField n) M]
  [IsScalarTower (FunctionField n) L M] {B : Connection H M} {E : Basis (FunctionField n) L d} {F : Basis L M r}
  {P : CPoly n} {C : Ordinary.Numerators n (r*d)}
  (R : Realization (B.restrict G.liftDeriv) (induced E F) P C)
  (Z : Algebraic G B (induced E F) F)
  {W : Set (RealSpace (size k n a))} {Q : Fin v → Fin r → Fraction (n+a)} {f : RealSpace k → Space v}

include R in
theorem Algebraic.graph_of_arithmetic (ha : B.Arithmetic F)
    (hW : Described (· ∈ W)) (hm : MapsTo Grid.join W A.part)
    (hb : ∀ x ∈ W, eval (A.u (Grid.join x)) P ≠ 0)
    (hc : Single A Z.localEquation W Q f) : Def Leaves (Descent.graph W f) :=
  Z.graph R (restrict_arithmetic E B F G.liftDeriv ha) hW hm hb hc

theorem Algebraic.principal_graph (ha : B.Arithmetic F) :
    ∃ P : CPoly n, P ≠ 0 ∧ ∀ k v (W : Set (RealSpace (size k n a))) (Q : Fin v → Fin r → Fraction (n+a))
      (f : RealSpace k → Space v), Described (· ∈ W) → MapsTo Grid.join W A.part →
      (∀ x ∈ W, eval (A.u (Grid.join x)) P ≠ 0) → Single A Z.localEquation W Q f → Def Leaves (Descent.graph W f) := by
  obtain ⟨P,C,R⟩ := exists_realization (B.restrict G.liftDeriv) (induced E F)
  exact ⟨P,R.nonzero,fun _ _ _ _ _ => Z.graph_of_arithmetic R ha⟩

end Bound

end
end SharpPeriods.Descent
