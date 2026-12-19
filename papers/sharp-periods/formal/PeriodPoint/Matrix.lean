module

public import PeriodPoint.Calculus

@[expose] public section

/-!
# Flat rational matrices and their intrinsic generic connection
-/

namespace SharpPeriods.Point

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Detecting field identities by analytic specialization
-/

section Reflect

open Descent AlgebraicChart Boxes Horizontal.Principal SharpPeriods.Lattice SharpLN.LN MvPolynomial

variable {n a : ℕ} {A : Affine n a} {L : Type} [Field L] [Algebra (FunctionField n) L]
  {D : Calculus L (Fin n)} (G : Generic D A)

theorem witness {P : Space (n+a) → Prop} (hne : A.part.Nonempty) (h : OnOpen A P) :
    ∃ x ∈ A.part, P x := by
  obtain ⟨q,hq,h⟩ := h
  by_contra! he
  apply hq
  apply independent A hne
  refine (mem_iff _ _).mpr fun x hx => ?_
  rw [params_eval]
  exact not_ne_iff.mp fun hn => he x hx (h x hx hn)

variable [Module.Finite (FunctionField n) L] (g : G.Generates) (hne : A.part.Nonempty)

include g hne in
theorem zero {z : L} (h : OnOpen A (fun x => Eval G.pol x z 0)) : z = 0 := by
  by_contra hn
  obtain ⟨p,hp,hd⟩ := g z
  have hu : G.pol p.num ≠ 0 := by rw [show G.pol p.num = _ from hp]; exact mul_ne_zero hd hn
  obtain ⟨x,hx,ht,hq⟩ := witness hne (h.both (G.avoids hu))
  have hv := (Eval.poly p.den).mul ht
  rw [← hp,mul_zero] at hv
  exact hq (Eval.equal (G.points _ hx) (Eval.poly p.num) hv)

include g hne in
theorem equal {z w : L} (h : OnOpen A (fun x => ∃ c, Eval G.pol x z c ∧ Eval G.pol x w c)) : z = w := by
  apply sub_eq_zero.mp
  apply zero G g hne
  exact h.mono fun _ _ ⟨_,hz,hw⟩ => by simpa only [sub_self] using hz.sub hw

include hne in
theorem kernel : RingHom.ker G.pol = vanishing A := by
  apply le_antisymm
  · exact fun p hp => (mem_iff A p).mpr (fun x hx => G.points x hx p hp)
  · intro p hp
    change G.pol p = 0
    by_contra he
    obtain ⟨x,hx,hn⟩ := witness hne (G.avoids he)
    exact hn ((mem_iff A p).mp hp x hx)

theorem Component.ideal_eq (T : Component A) : T.ideal = vanishing A := by
  rw [← kernel T.generic T.nonempty]
  exact Ideal.ext fun p => (T.zero_iff p).symm

end Reflect

/-!
## Flat rational matrices and their intrinsic generic connection
-/

section Equation

open Descent AlgebraicChart Boxes Horizontal.Principal SharpPeriods.Lattice SharpLN.LN Matrix MvPolynomial

variable {n a : ℕ} (A : Affine n a) (r : ℕ)

structure Equation where
  map : Fin n → Fin r → Fin r → Fraction (n+a)
  regular : ∀ x ∈ A.part, ∀ i j k, (map i j k).regular x

namespace Equation

variable {A r} (P : Equation A r) (T : Component A)

def localMatrix : LocalCoeffs n a r := fun i => values (P.map i)

def atPoint (i : Fin n) : Matrix (Fin r) (Fin r) T.K :=
  fun j k => T.pol (P.map i j k).num / T.pol (P.map i j k).den

theorem nonsingular (i j k) : T.pol (P.map i j k).den ≠ 0 := by
  obtain ⟨x,hx⟩ := T.nonempty
  exact fun h => P.regular x hx i j k (T.root hx _ h)

def entries (i : Fin n) : Entries T.generic (P.atPoint T i) where
  map := P.map i
  regular x hx := P.regular x hx i
  represents j k := (mul_div_cancel₀ _ (P.nonsingular T i j k)).symm

theorem evaluates {x : Space (n+a)} (hx : x ∈ A.part) (i j : Fin n) (p q : Fin r) :
    Eval T.pol x (T.D.diff i (P.atPoint T j p q) + (P.atPoint T j * P.atPoint T i) p q)
      ((derivative A (P.localMatrix j) i x + P.localMatrix j x * P.localMatrix i x) p q) :=
  ((P.entries T j).diff hx i p q).add
    (Eval.sum fun l => ((P.entries T j).eval hx p l).mul ((P.entries T i).eval hx l q))

theorem flat_iff : T.D.Flat (P.atPoint T) ↔ Regular A P.localMatrix := by
  constructor
  · intro h
    refine ⟨fun i => (P.entries T i).analytic,fun x hx i j => ?_⟩
    ext p q
    have he := P.evaluates T hx i j p q
    rw [h i j p q] at he
    exact Eval.equal (T.root hx) he (P.evaluates T hx j i p q)
  · intro h i j p q
    apply equal T.generic T.generates T.nonempty
    refine OnOpen.everywhere fun x hx => ?_
    have he := P.evaluates T hx i j p q
    rw [h.flat x hx i j] at he
    exact ⟨_,he,P.evaluates T hx j i p q⟩

def connection (h : Regular A P.localMatrix) : Connection T.D (Row T.K r) where
  op := T.D.row (P.atPoint T)
  product := T.D.field_smul _
  commute := T.D.flat_commutes _ T.commutes ((P.flat_iff T).mpr h)

theorem matrix (h : Regular A P.localMatrix) (i : Fin n) :
    (P.connection T h).matrix (LinearEquiv.refl T.K _) i = P.atPoint T i :=
  funext fun t => T.D.acts_standard _ i t

end Equation

end Equation

end
end SharpPeriods.Point
