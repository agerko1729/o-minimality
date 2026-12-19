module

public import PeriodFiltered.Pair

@[expose] public section

/-!
# Finite projective diagrams and the geometricity of relative Gauss–Manin connections
-/

namespace SharpPeriods.Filtered

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## The total-degree sign of a Čech–de Rham complex
-/

section Twist

open Cartan

variable {J : Type} [Fintype J] (B : Index J) {I R : J → Type}
  [∀ i, Fintype (I i)] [∀ i, CommRing (R i)]

def parity : Cochains I R →+ Cochains I R where
  toFun x j := sign B j • x j
  map_zero' := funext fun _ => smul_zero _
  map_add' _ _ := funext fun _ => smul_add _ _ _

def twist : Cochains I R →+ Cochains I R := (signs _ _).comp (parity B)

omit [∀ i, Fintype (I i)] in
theorem twist_alternates {x : Cochains I R} (hx : Alternates x) : Alternates (twist B x) :=
  Alternates.signs (show Alternates (parity B x) from fun j => (forms (I j) (R j)).toAddSubgroup.zsmul_mem (show x j ∈ (forms (I j) (R j)).toAddSubgroup from hx j) (sign B j))

variable (x : Cochains I R)

omit [∀ i, Fintype (I i)] in
theorem parity_signs : parity B (signs _ _ x) = signs _ _ (parity B x) :=
  funext fun j => (map_zsmul (signMap _ _) _ (x j)).symm

theorem neg_square (S : Type) [CommRing S] (k : ℕ) : (-1:S)^k * (-1:S)^k = 1 := by
  rw [← mul_pow,neg_mul_neg,mul_one,one_pow]

omit [∀ i, Fintype (I i)] in
theorem twist_involutive : twist B (twist B x) = x := by
  unfold twist
  simp only [AddMonoidHom.comp_apply,parity_signs]
  have hp : parity B (parity B x) = x := by
    funext j
    change sign B j • sign B j • x j = _
    rw [smul_smul,sign,neg_square,one_smul]
  rw [hp]
  funext j t
  change (-1:R j)^t.length * ((-1:R j)^t.length * x j t) = _
  rw [← mul_assoc,neg_square,one_mul]

variable {B} (T : Data B I R)

theorem parity_internal : T.internal (parity B x) = parity B (T.internal x) :=
  funext fun j => map_zsmul (exterior (T.frame j)) _ (x j)

theorem parity_boundary : T.boundary (parity B x) = -parity B (T.boundary x) := by
  funext j
  change (∑ i, B.sign j i • T.diagram.send j i (sign B i • x i)) =
    -(sign B j • ∑ i, B.sign j i • T.diagram.send j i (x i))
  rw [Finset.smul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : B.sign j i = 0
  · simp [h]
  have he : sign B j = -sign B i := by rw [sign,← (B.lower _ _ h).2,pow_succ,mul_neg_one]; rfl
  rw [he,map_zsmul,neg_smul,neg_neg,smul_comm]

theorem twist_diff : T.differential (twist B x) = -twist B (T.differential x) := by
  simp only [twist,AddMonoidHom.comp_apply,Data.differential_apply,T.internal_sign,T.boundary_sign,
    parity_internal,parity_boundary,parity_signs,map_add,map_neg,neg_add_rev]
  exact add_comm ..

end Twist

/-!
## Identifying the two-column differential with the shifted mapping cone
-/

section Cone

open Koszul Cartan
open scoped Classical

variable {ι : Type} [LinearOrder ι] [Fintype ι]

theorem bridge (a : Face ι) : (relative ι).below ⟨0,a⟩ ⟨1,a⟩ := ⟨(by decide : (0 : Fin 2) ≤ 1),le_rfl⟩

theorem tail_boundary {V : Product (Fin 2) (Face ι) → Type} [∀ j, AddCommGroup (V j)]
    (T : Diagram (relative ι) V) (x : ∀ j, V j) (a : Face ι) :
    T.boundary x ⟨1,a⟩ = sign (index ι) a • T.map (bridge a) (x ⟨0,a⟩) +
      (relative_ordered.column T 1).boundary (fun b => x ⟨1,b⟩) a := by
  change ∑ j, (relative ι).sign ⟨1,a⟩ j • T.send ⟨1,a⟩ j (x j) = _
  rw [Fintype.sum_sigma,Fin.sum_univ_two]
  congr 1
  · rw [Finset.sum_eq_single a]
    · rw [relative_sign,ite_eq_left rfl,Diagram.send,dite_eq_left (bridge a)]
    · intro b _ hb; rw [relative_sign,ite_eq_right hb.symm,zero_smul]
    · simp
  · exact Finset.sum_congr rfl fun j _ => relative_ordered.term T 1 a j _

variable {I R : Product (Fin 2) (Face ι) → Type} [∀ i, Fintype (I i)] [∀ i, CommRing (R i)]
  (T : Data (relative ι) I R)

def cross (x : Ordered.terms I R 0) : Ordered.terms I R 1 := fun a => (T.map (bridge a)).pull (x a)

def column := relative_ordered.data T

def source (x : Cochains I R) := Ordered.take 0 x

def target (x : Cochains I R) := twist (index ι) (Ordered.take 1 x)

theorem head (x : Cochains I R) : source (T.differential x) = (column T 0).differential (source x) :=
  relative_ordered.differential T 0 fun _ h => (Fin.not_lt_zero _ h).elim

theorem tail (x : Cochains I R) :
    Ordered.take 1 (T.differential x) = twist (index ι) (cross T (source x)) +
      (column T 1).differential (Ordered.take 1 x) := by
  funext a
  change exterior _ _ + signMap _ _ (T.diagram.boundary x ⟨1,a⟩) = _
  rw [tail_boundary,map_add,add_left_comm]
  rfl

theorem cone (x : Cochains I R) :
    source (T.differential x) = (column T 0).differential (source x) ∧
      target (T.differential x) = cross T (source x) - (column T 1).differential (target x) := by
  refine ⟨head T x,?_⟩
  unfold target
  rw [tail,map_add,twist_involutive,twist_diff,sub_neg_eq_add]

end Cone

/-!
## The mapping cone identification is invertible
-/

section Equiv

open Koszul Cartan
open scoped Classical

variable {ι : Type} [LinearOrder ι] [Fintype ι]
  {I R : Product (Fin 2) (Face ι) → Type} [∀ i, CommRing (R i)]

def split (x : Cochains I R) := (source x,target x)

def union (x : Ordered.terms I R 0 × Ordered.terms I R 1) : Cochains I R :=
  Ordered.put 0 x.1 + Ordered.put 1 (twist (index ι) x.2)

omit [LinearOrder ι] [Fintype ι] in
theorem take_add (i : Fin 2) (x y : Cochains I R) :
    Ordered.take i (x+y) = Ordered.take i x + Ordered.take i y := rfl

theorem split_union (x : Ordered.terms I R 0 × Ordered.terms I R 1) : split (union x) = x := by
  have h : (0:Fin 2) ≠ 1 := by decide
  simp only [split,source,target,union,take_add,Ordered.take_zero _ h,Ordered.take_zero _ h.symm,
    Ordered.take_put,zero_add,add_zero,twist_involutive]

theorem union_split (x : Cochains I R) : union (split x) = x := by
  have h := split_union (split x)
  have h₀ : Ordered.take 0 (union (split x)) = Ordered.take 0 x := congrArg Prod.fst h
  have h₁ : target (union (split x)) = target x := congrArg Prod.snd h
  have ht := congrArg (twist (index ι)) h₁
  simp only [target,twist_involutive] at ht
  funext j
  obtain ⟨k,l⟩ := j
  fin_cases k
  · exact congrFun h₀ l
  · exact congrFun ht l

def coneEquiv : Cochains I R ≃+ Ordered.terms I R 0 × Ordered.terms I R 1 where
  toFun := split
  invFun := union
  left_inv := union_split
  right_inv := split_union
  map_add' x y := by
    change (Ordered.take 0 (x+y),twist (index ι) (Ordered.take 1 (x+y))) = _
    rw [take_add,take_add,map_add]; rfl

theorem alternates (x : Cochains I R) :
    Alternates x ↔ Alternates (coneEquiv x).1 ∧ Alternates (coneEquiv x).2 := by
  constructor
  · exact fun h => ⟨fun i => h ⟨0,i⟩,twist_alternates _ (fun i => h ⟨1,i⟩)⟩
  · intro h
    rw [← union_split x]
    exact (Ordered.put_alternates _ h.1).add (Ordered.put_alternates _ (twist_alternates _ h.2))

theorem total [∀ i, Fintype (I i)] (T : Data (relative ι) I R) (x : Cochains I R) :
    coneEquiv (T.differential x) =
      ((column T 0).differential (coneEquiv x).1,cross T (coneEquiv x).1 - (column T 1).differential (coneEquiv x).2) :=
  Prod.ext (cone T x).1 (cone T x).2

end Equiv

/-!
## Finite projective diagrams and the geometricity of relative Gauss–Manin connections
-/

section Claims

open Cartan Koszul Spread SharpPeriods.Lattice
open AlgebraicChart Descent
open scoped Classical

structure Claims : Prop where
  projective : ∀ (K : Type) [Field K] (n s : ℕ) (ι : Fin s → Type) [∀ i, LinearOrder (ι i)] [∀ i, Fintype (ι i)]
    (B : Index (Σ i, Face (ι i))) (R : (Σ i, Face (ι i)) → Type) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
    (T : Spread.Family K B R) (D : Calculus K (Fin n)) (u : Commuting D),
    Projective T → Mixed.Origin (T.connection u)
  pair : ∀ (K ι : Type) [Field K] [LinearOrder ι] [Fintype ι]
    (R : Product (Fin 2) (Face ι) → Type) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
    (T : SmoothPair (K := K) R) (n : ℕ) (D : Calculus K (Fin n)) (u : Commuting D),
    Mixed.Origin (T.family.connection u)
  cone : ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (I R : Product (Fin 2) (Face ι) → Type)
    [∀ i, Fintype (I i)] [∀ i, CommRing (R i)] (T : Data (relative ι) I R) (x : Cochains I R),
    (Alternates x ↔ Alternates (coneEquiv x).1 ∧ Alternates (coneEquiv x).2) ∧
    coneEquiv (T.differential x) =
      ((column T 0).differential (coneEquiv x).1,cross T (coneEquiv x).1 - (column T 1).differential (coneEquiv x).2)
  sections : ∀ (n a r : ℕ) (A : Affine n a) (S : Point.Component A) (P : Point.Equation A r)
    (s : ℕ) (ι : Fin s → Type) [∀ i, LinearOrder (ι i)] [∀ i, Fintype (ι i)]
    (B : Index (Σ i, Face (ι i))) (R : (Σ i, Face (ι i)) → Type) [∀ j, CommRing (R j)] [∀ j, Algebra S.K (R j)]
    (T : Spread.Family S.K B R),
    General.Semialgebraic A → Projective T → Point.Sections (T.connection S.commutes) (P.atPoint S) →
    GraphsOn A P.localMatrix 1

theorem verified : Claims where
  projective _ _ _ _ _ _ _ _ _ _ _ _ _ u h := h.origin u
  pair _ _ _ _ _ _ _ _ T _ _ u := T.origin u
  cone _ _ _ _ _ _ _ T x := ⟨alternates x,total T x⟩
  sections _ _ _ _ S P _ _ _ _ _ _ _ _ _ hA h Z := (admissible S P hA h Z).unrestricted

end Claims

end
end SharpPeriods.Filtered
