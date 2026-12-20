module

public import PeriodCurveTest.Change
public import PeriodNearby.Valued

@[expose] public section

/-!
# Simultaneous descent from a finite family of ramified pullbacks
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open Nearby Submodule

section Family

variable {S N J : Type} [CommRing S] [AddCommGroup N] [Module S N]
  (a : ℚ →+* S) (t : S) (D : J → EulerOp S N) (h : ∀ j, (D j).t = t)

def family : EulerOp S (J → N) where
  constants := a
  t := t
  op :=
    { toFun x j := (D j).op (x j)
      map_zero' := by ext j; exact map_zero _
      map_add' x y := by ext j; exact map_add _ _ _ }
  linear b x := by
    ext j
    change (D j).op (a b • x j) = a b • (D j).op (x j)
    rw [show a = (D j).constants from Subsingleton.elim _ _,(D j).linear]
  shift x := by
    ext j
    change (D j).op (t • x j) = t • x j + t • (D j).op (x j)
    rw [← h j,(D j).shift]

theorem family_run (p : List ℚ) (x : J → N) (j : J) :
    (family a t D h).run p x j = (D j).run p (x j) := by
  induction p generalizing x with
  | nil => rfl
  | cons b p ih =>
    rw [EulerOp.run,AddMonoidHom.comp_apply,ih]
    change (D j).run p ((D j).op (x j) - a b • x j) = _
    rw [show a = (D j).constants from Subsingleton.elim _ _]
    rfl

theorem common (P : J → Submodule S N) (q : J → List ℚ) (hd : ∀ j, (D j).Tame (P j) (q j))
    (s : Finset J) : ∃ p : List ℚ, ∀ j ∈ s, (D j).Tame (P j) p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | insert j s _ ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨p ++ q j,fun i hi => ⟨(hd i).stable,fun x hx => ?_⟩⟩
    rw [EulerOp.run_append]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (hd i).factors ((D i).run_mem (hd i).stable _ hx)
    · exact (D i).run_mem ((D i).lower_stable (hd i).stable) _ ((hp i hi).factors hx)

theorem regular_family [Fintype J] (hd : ∀ j, Regular (D j)) : Regular (family a t D h) := by
  choose P q g f w using hd
  obtain ⟨p,hp⟩ := common D P q w Finset.univ
  refine ⟨Submodule.pi Set.univ P,p,Submodule.fg_pi g,?_,?_,?_⟩
  · intro x
    choose m hm using fun j => f j (x j)
    let k := Finset.univ.sup m
    have hk (j) : m j ≤ k := Finset.le_sup (Finset.mem_univ j)
    refine ⟨k,fun j _ => ?_⟩
    change t^k • x j ∈ P j
    rw [← h j]
    exact increase (hm j) (hk j)
  · exact fun x hx j _ => (w j).stable (hx j (Set.mem_univ j))
  · intro x hx
    choose y hy he using fun j => (hp j (Finset.mem_univ _)).factors (hx j (Set.mem_univ _))
    refine ⟨y,fun j _ => hy j,funext fun j => ?_⟩
    change t • y j = (family a t D h).run p x j
    rw [family_run,← h j]
    exact he j

end Family

variable {R K S L J : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [IsDiscreteValuationRing R] [CommRing S] [IsDomain S] [Field L] [Algebra S L]
  [IsFractionRing S L] [IsDiscreteValuationRing S] [Algebra R S] [Algebra R L] [IsScalarTower R S L]
  [Fintype J] {r s e : ℕ}

/-- A finite family of pullbacks detects the full system if the
combined map has a left inverse after scalar extension. The
extension of valuation rings need not be finite. -/
theorem descend (E : EulerOp R (Row K r)) (D : J → EulerOp S (Row L s))
    (g : K →ₐ[R] L) (f : Row K r →ₗ[R] (J → Row L s)) (v : (J → Row L s) →ₗ[L] Row L r)
    (hv : ∀ x i, v (f x) i = g (x i)) (ht : Irreducible E.t) {w : S} (hw : Irreducible w)
    (he : 0 < e) {u : Sˣ} (hu : algebraMap R S E.t = (u:S)*w^e)
    (h : ∀ j, (D j).t = algebraMap R S E.t)
    (ho : ∀ j x, f (E.op x) j = (D j).op (f x j)) (hd : ∀ j, Regular (D j)) : Regular E := by
  let a := (algebraMap R S).comp E.constants
  let U := family a (algebraMap R S E.t) D h
  have hn : algebraMap R S E.t ≠ 0 := by rw [hu]; exact mul_ne_zero u.ne_zero (pow_ne_zero _ hw.ne_zero)
  have H : Ramified E U f 1 := by
    refine ⟨Nat.zero_lt_one,⟨1,by simp [U,family]⟩,fun x => ?_⟩
    simp only [Nat.cast_one,inv_one,map_one,one_smul]
    exact funext fun j => ho j x
  refine H.descend (punctured ht.ne_zero).2 ?_ ?_ (regular_family a _ D h hd)
  · intro x y eq
    funext j
    apply (punctured (K := L) hn).1
    change algebraMap R S E.t • x j = algebraMap R S E.t • y j
    rw [IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul]
    exact congrFun eq j
  · intro P gP
    refine bounded g ht hw he hu (gP.map (v.restrictScalars S)) ?_
    exact fun x hx => ⟨f x,hx,funext (hv x)⟩

end SharpPeriods.CurveTest
