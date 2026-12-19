module

public import SharpLN.MorseBox
public import SharpLN.CompactSources
public import SharpLN.SmoothBoundedExpr

@[expose] public section

/-!
# Independent products for the regular real zero criterion

The coordinates of each input box occur among the output coordinates.
The hypotheses on zeros concern only square polynomial systems on
these products. Free variables may be truncated to any bounded box.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Criterion

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set SmoothSA

open scoped ContDiff

variable {n m k l : ℕ}

structure Param (n m : ℕ) where
  lo : RealSpace n
  hi : RealSpace n
  map : RealSpace n → RealSpace m
  base : Fin n ↪ Fin m
  recover : ∀ x, project base (map x) = x

namespace Param

def box (P : Param n m) := Morse.box P.lo P.hi
def graph (P : Param n m) := P.map '' P.box

def free (a b : RealSpace n) : Param n n :=
  ⟨a,b,id,Function.Embedding.refl _,fun _ => rfl⟩

def value (a b : RealSpace n) (f : RealSpace n → RealSpace k) : Param n (n+k) :=
  ⟨a,b,fun x => join (x,f x),left n k,fun _ => left_join _ _⟩

def mul (P : Param n m) (Q : Param k l) : Param (n+k) (m+l) where
  lo := join (P.lo,Q.lo)
  hi := join (P.hi,Q.hi)
  map x := join (P.map (project (left n k) x),Q.map (project (right n k) x))
  base := joinIndex P.base Q.base
  recover x := by rw [project_join,P.recover,Q.recover,join_split]

theorem mul_box (P : Param n m) (Q : Param k l) :
    (P.mul Q).box = joinSet P.box Q.box := by
  ext x
  change (∀ i, Fin.append P.lo Q.lo i < x i ∧ x i < Fin.append P.hi Q.hi i) ↔
    (∀ i, P.lo i < x (Fin.castAdd k i) ∧ x (Fin.castAdd k i) < P.hi i) ∧
    (∀ i, Q.lo i < x (Fin.natAdd n i) ∧ x (Fin.natAdd n i) < Q.hi i)
  constructor
  · intro h
    exact ⟨fun i => by simpa using h (Fin.castAdd k i),fun i => by simpa using h (Fin.natAdd n i)⟩
  · rintro ⟨h,g⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · simpa using h i
    · simpa using g i

theorem mul_graph (P : Param n m) (Q : Param k l) :
    (P.mul Q).graph = joinSet P.graph Q.graph := by
  ext y
  unfold graph
  rw [mul_box]
  constructor
  · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    exact ⟨⟨_,hx,(left_join _ _).symm⟩,⟨_,hx',(right_join _ _).symm⟩⟩
  · rintro ⟨⟨x,hx,he⟩,⟨z,hz,hf⟩⟩
    refine ⟨join (x,z),?_,?_⟩
    · simpa only [joinSet,mem_inter_iff,mem_preimage,left_join,right_join] using And.intro hx hz
    · simp only [mul,left_join,right_join,he,hf,join_split]

end Param

/-- A list with a common denominator for the coordinate equations. -/
structure Entry (n k : ℕ) where
  lo : RealSpace n
  hi : RealSpace n
  val : RealSpace n → RealSpace k
  level : ℕ
  degree : ℕ
  smooth : ∀ x ∈ Morse.box lo hi, ContDiffAt ℝ ∞ val x
  den : RealSpace (n+k) → ℝ
  num : Fin k → Fin n → RealSpace (n+k) → ℝ
  den_cost : BExpr degree den
  num_cost : ∀ i j, BExpr degree (num i j)
  nonzero : ∀ x ∈ Morse.box lo hi, den (join (x,val x)) ≠ 0
  equation : ∀ x ∈ Morse.box lo hi, ∀ i w,
    fderiv ℝ (fun y => val y i) x w * den (join (x,val x)) =
      ∑ j, num i j (join (x,val x)) * w j

def Entry.param (A : Entry n k) := Param.value A.lo A.hi A.val

abbrev Family := ∀ n k, Entry n k → Prop

/-- Count list occurrences and free coordinates separately. Repetitions are allowed. -/
inductive Products (C : Family) (F : ℕ) : {n m : ℕ} → Param n m → ℕ → ℕ → Prop where
  | free {n : ℕ} (a b : RealSpace n) : Products C F (.free a b) 0 n
  | list {n k : ℕ} (A : Entry n k) : C n k A → A.level ≤ F → Products C F A.param 1 0
  | mul {n m k l b c r s : ℕ} {P : Param n m} {Q : Param k l} :
      Products C F P b r → Products C F Q c s → Products C F (P.mul Q) (b+c) (r+s)

def ZeroBound (C : Family) (e : ℕ → ℕ) : Prop :=
  ∀ F, 0 < F → ∀ n m (P : Param n m) b r, Products C F P b r → b ≤ F → r ≤ F →
    ∀ d (p : Fin n → MvPolynomial (Fin m) ℝ), (∀ i, (p i).totalDegree ≤ d) →
      (Morse.regular P.box (fun x i => MvPolynomial.eval (P.map x) (p i)) 0).encard ≤
        (↑((d+2)^e F) : ℕ∞)

def DegreeBound (C : Family) (g : ℕ → ℕ) : Prop :=
  ∀ n k (A : Entry n k), C n k A → A.degree ≤ g (max (n+k) A.level)

end SharpPeriods.Criterion
