module

public import PeriodDescent.Algebraic

@[expose] public section

/-!
# Integrability on the whole smooth patch
-/

namespace SharpPeriods.Descent

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Removing finitely many projected algebraic exceptional sets
-/

section Regular

open SharpLN.LN Boxes AlgebraicChart Horizontal Horizontal.Principal SharpPeriods.Lattice Matrix MvPolynomial

variable {n a : ℕ} (A : Affine n a)

/-- Away from a proper algebraic set in parameter space. -/
def OnOpen (P : Space (n+a) → Prop) := ∃ q : CPoly n, q ≠ 0 ∧ ∀ x ∈ A.part, eval (A.u x) q ≠ 0 → P x

variable {A} {P Q : Space (n+a) → Prop}

namespace OnOpen

theorem everywhere (h : ∀ x ∈ A.part, P x) : OnOpen A P := ⟨1,one_ne_zero,fun x hx _ => h x hx⟩

theorem mono (h : OnOpen A P) (hf : ∀ x ∈ A.part, P x → Q x) : OnOpen A Q :=
  ⟨h.choose,h.choose_spec.1,fun x hx hp => hf x hx (h.choose_spec.2 x hx hp)⟩

theorem both (h : OnOpen A P) (g : OnOpen A Q) : OnOpen A (fun x => P x ∧ Q x) := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,g⟩ := g
  refine ⟨p*q,mul_ne_zero hp hq,fun x hx he => ?_⟩
  rw [map_mul] at he
  exact ⟨h x hx (left_ne_zero_of_mul he),g x hx (right_ne_zero_of_mul he)⟩

theorem all {I : Type*} [Fintype I] {P : I → Space (n+a) → Prop} (h : ∀ i, OnOpen A (P i)) :
    OnOpen A (fun x => ∀ i, P i x) := by
  classical
  choose p hp he using h
  refine ⟨∏ i, p i,Finset.prod_ne_zero_iff.mpr (fun i _ => hp i),fun x hx hy i => ?_⟩
  rw [map_prod] at hy
  exact he i x hx (Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ _))

end OnOpen

variable {L : Type} [Field L] [Algebra (FunctionField n) L] {H : Calculus L (Fin n)} (G : Generic H A)

namespace Generic

def usable (z : L) := OnOpen A (fun x => ∃ t, Eval G.pol x z t)

theorem usable_poly (p : CPoly (n+a)) : G.usable (G.pol p) :=
  OnOpen.everywhere fun _ _ => ⟨_,Eval.poly p⟩

theorem usable_ground (u : FunctionField n) : G.usable (algebraMap (FunctionField n) L u) := by
  obtain ⟨b,c,hc,rfl⟩ := IsFractionRing.div_surjective (CPoly n) u
  rw [map_div₀]
  exact ⟨c,nonZeroDivisors.ne_zero hc,fun x hx hn => ⟨_,(G.ground b).div (G.ground c) (G.points x hx) hn⟩⟩

variable {G} {z w : L}

theorem usable.add (h : G.usable z) (g : G.usable w) : G.usable (z+w) := by
  refine (OnOpen.both h g).mono fun _ _ ⟨⟨_,hz⟩,⟨_,hw⟩⟩ => ⟨_,hz.add hw⟩

theorem usable.mul (h : G.usable z) (g : G.usable w) : G.usable (z*w) := by
  refine (OnOpen.both h g).mono fun _ _ ⟨⟨_,hz⟩,⟨_,hw⟩⟩ => ⟨_,hz.mul hw⟩

theorem usable.aeval (h : G.usable z) (p : Polynomial (FunctionField n)) : G.usable (Polynomial.aeval z p) := by
  induction p using Polynomial.induction_on with
  | C c => rw [Polynomial.aeval_C]; exact G.usable_ground c
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial k c ih => rw [pow_succ,← mul_assoc,map_mul,Polynomial.aeval_X]; exact ih.mul h

theorem usable.inv (h : G.usable z) (hi : IsIntegral (FunctionField n) z) : G.usable z⁻¹ := by
  have hm := hi.inv_mem_adjoin
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hm
  obtain ⟨p,hp⟩ := hm
  exact hp ▸ h.aeval p

variable (G)

theorem avoids [Module.Finite (FunctionField n) L] {p : CPoly (n+a)} (hp : G.pol p ≠ 0) :
    OnOpen A (fun x => eval x p ≠ 0) := by
  have hi := (G.usable_poly p).inv (IsIntegral.of_finite (FunctionField n) _)
  refine OnOpen.mono hi fun x hx ⟨t,ht⟩ => ?_
  have he := (Eval.poly p).mul ht
  rw [mul_inv_cancel₀ hp] at he
  have hh := Eval.equal (G.points x hx) he Eval.one
  exact left_ne_zero_of_mul (hh.symm ▸ one_ne_zero)

end Generic

end Regular

/-!
## Graph theorem with automatically constructed rational frames
-/

section Auto

open SharpLN SharpLN.LN Boxes AlgebraicChart Horizontal Horizontal.Principal SharpPeriods.Lattice Matrix MvPolynomial
open Converse (Def)
open Stokes.Description

variable {n a d m r : ℕ} (A : Affine n a) (Y : LocalCoeffs n a r)

def GraphsOn (P : CPoly n) :=
  ∀ k v (W : Set (RealSpace (size k n a))) (Q : Fin v → Fin r → Fraction (n+a))
    (f : RealSpace k → Space v), Described (· ∈ W) → MapsTo Grid.join W A.part →
    (∀ x ∈ W, eval (A.u (Grid.join x)) P ≠ 0) → Single A Y W Q f → Def Leaves (graph W f)

def PrincipalGraphs := ∃ P, P ≠ 0 ∧ GraphsOn A Y P

variable {A Y} {L : Type} [Field L] [Algebra (FunctionField n) L] {H : Calculus L (Fin n)} (G : Generic H A)

def Generic.Generates := ∀ z : L, ∃ f : Fraction (n+a), Represents G.pol f z ∧ G.pol f.den ≠ 0

theorem Generic.generically_regular [Module.Finite (FunctionField n) L] (g : G.Generates)
    (Q : Matrix (Fin m) (Fin r) L) :
    ∃ q : Fin m → Fin r → Fraction (n+a), (∀ i j, Represents G.pol (q i j) (Q i j)) ∧
      OnOpen A (fun x => ∀ i j, (q i j).regular x) := by
  choose f hf hh using g
  refine ⟨fun i j => f (Q i j),fun _ _ => hf _,?_⟩
  exact OnOpen.all fun _ => OnOpen.all fun _ => G.avoids (hh _)

variable {G} {M : Type*} [AddCommGroup M] [Module L M] [Module (FunctionField n) M]
  [IsScalarTower (FunctionField n) L M] {B : Connection H M} {F : Basis L M r}
  (T : ∀ i, Entries G (B.matrix F i))

def actual : LocalCoeffs n a r := fun i => (T i).actual

/-- Global nilpotence on the original algebraic field suffices on
the inverse image of a principal open in the parameter space.
A common denominator, restricted basis, recovery and integral
model of the larger equation are constructed internally. -/
theorem principal_graphs (E : Basis (FunctionField n) L d) (g : G.Generates) (ha : B.Arithmetic F) :
    PrincipalGraphs A (actual T) := by
  let : Module.Finite (FunctionField n) L := E.symm.finiteDimensional
  let E' := induced E F
  obtain ⟨P,C,R⟩ := exists_realization (B.restrict G.liftDeriv) E'
  obtain ⟨u,hu,hw⟩ := G.generically_regular g (rows E' F)
  obtain ⟨v,hv,hz⟩ := G.generically_regular g (back E' F)
  obtain ⟨Q,hQ,hk⟩ := hw.both hz
  have ho := locus_open A Q
  let Z : Algebraic (G.cut ho) B E' F :=
    ⟨fun i => (T i).cut ho,⟨u,fun _ hx => (hk _ (Affine.cut_part.mp hx).1 (Affine.cut_part.mp hx).2).1,hu⟩,
      ⟨v,fun _ hx => (hk _ (Affine.cut_part.mp hx).1 (Affine.cut_part.mp hx).2).2,hv⟩⟩
  refine ⟨P*Q,mul_ne_zero R.nonzero hQ,fun _ _ W _ _ hW hm hb hc => ?_⟩
  simp only [map_mul,mul_ne_zero_iff] at hb
  exact Z.graph_of_arithmetic R ha hW (fun _ hx => Affine.cut_part.mpr ⟨hm hx,(hb _ hx).2⟩)
    (fun _ hx => (hb _ hx).1) (hc.cut ho)

end Auto

/-!
## Integrability on the whole smooth patch
-/

section Flat

open SharpLN SharpLN.LN Boxes AlgebraicChart Horizontal Horizontal.Principal SharpPeriods.Lattice Matrix MvPolynomial

variable {n a r : ℕ} (A : Affine n a) (Y : LocalCoeffs n a r)

structure Regular : Prop where
  analytic : ∀ i, HolMat (Y i) A.part
  flat : ∀ x ∈ A.part, ∀ i j, derivative A (Y j) i x + Y j x * Y i x =
    derivative A (Y i) j x + Y i x * Y j x

variable {A Y} {L : Type} [Field L] [Algebra (FunctionField n) L] {H : Calculus L (Fin n)}
  {G : Generic H A} {M : Type*} [AddCommGroup M] [Module L M] {B : Connection H M} {F : Basis L M r}
  (T : ∀ i, Entries G (B.matrix F i))

theorem regular : Regular A (actual T) := by
  refine ⟨fun i => (T i).analytic,fun x hx i j => ?_⟩
  ext p q
  have hu (e t : Fin n) :
      Eval G.pol x (H.diff e (B.matrix F t p q) + (B.matrix F t * B.matrix F e) p q)
        ((derivative A (actual T t) e x + actual T t x * actual T e x) p q) :=
    ((T t).diff hx e p q).add (Eval.sum fun l => ((T t).eval hx p l).mul ((T e).eval hx l q))
  have he := hu i j
  rw [B.flat F i j p q] at he
  exact Eval.equal (G.points _ hx) he (hu j i)

end Flat

end
end SharpPeriods.Descent
