module

public import PeriodLocalPeriods.Union
public import PeriodDomains.Consequences

@[expose] public section

/-!
# Sharp and analytic estimates on the union
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

/-! ## The maximum format and sum of branch degrees over the local charts -/

section Cost

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

open SharpLN SharpLN.LN SharpLN.Filtration Converse Boxes

variable {B : Assignment} {n F : ℕ}

theorem union_cost {I : Type} [Fintype I] (X : I → Set (RealSpace n)) (D : I → ℕ)
    (hn : n ≤ F) (h : ∀ i, Cost B n (X i) F (D i)) : Cost B n (⋃ i, X i) F (∑ i, D i) := by
  simpa using Boxes.union_cost Finset.univ X D hn (fun i _ => h i)

namespace Branch

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X} {I : Type} [Fintype I]
  {k b m : ℕ} {A : Sections p f k I} (Z : Branch A b m) (K : ℕ → ℕ)

def format := max (b+m) (Finset.univ.sup (fun i : I => max (K (Z.charge i)) (b+(A.atlas i).slots+Z.extra i)))

def degree := ∑ i, (Z.piece i).branch.degree

theorem piece_format (i : I) : max (K (Z.charge i)) (b+(A.atlas i).slots+Z.extra i) ≤ Z.format K :=
  (Finset.le_sup (f := fun j => max (K (Z.charge j)) (b+(A.atlas j).slots+Z.extra j)) (Finset.mem_univ i)).trans
    (le_max_right _ _)

variable [IsClosedImmersion f.left]

theorem cost : Cost (Schemes.Generated K) (b+m) Z.graph (Z.format K) Z.degree := by
  rw [Z.union]
  exact union_cost (fun i => (Z.piece i).graph) _ (le_max_left _ _) (fun i =>
    (Cost.atom (Cycles.Periods.graph (Z.piece i).branch (Z.member i))).enlarge (Z.piece_format K i) le_rfl)

end Branch

end Cost

/-! ## Polynomial zero-set and graph estimates across changes of chart -/

section Estimate

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

open SharpLN SharpLN.LN SharpLN.Filtration Boxes
namespace Branch

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X} {I : Type}
  {k b m : ℕ} {A : Sections p f k I} (Z : Branch A b m)

def roots (g : RPoly (b+m)) := {x | x ∈ Z.domain ∧ MvPolynomial.eval (Fin.append x (Z.value x)) g = 0}

theorem roots_eq (g : RPoly (b+m)) : Z.roots g = initial '' (Z.graph ∩ zeros g) := by
  ext x
  constructor
  · rintro ⟨hx,hg⟩
    refine ⟨Fin.append x (Z.value x),⟨?_,hg⟩,initial_append _ _⟩
    change initial _ ∈ _ ∧ suffix _ = Z.value (initial _)
    rw [initial_append,suffix_append]
    exact ⟨hx,rfl⟩
  · rintro ⟨y,⟨⟨hy,he⟩,hg⟩,rfl⟩
    refine ⟨hy,?_⟩
    change suffix y = Z.value (initial y) at he
    rw [← he,append_split]
    exact hg

variable [Fintype I] {B L : Assignment} {G K : ℕ → ℕ}

def Bound (B : Assignment) (G K : ℕ → ℕ) :=
  B (b+m) Z.graph (Z.format K) Z.degree ∧
  ∀ (g : RPoly (b+m)) d, g.totalDegree ≤ d →
    b₀ (Z.roots g) ≤ (↑((Z.degree+d+2)^G (Z.format K)) : ℕ∞)

theorem bound_of (h : Reduct.Sharp L B G) (hz : B (b+m) Z.graph (Z.format K) Z.degree) : Z.Bound B G K := by
  refine ⟨hz,fun g d hd => ?_⟩
  rw [Z.roots_eq]
  apply h.components
  apply h.closed
  apply Formula.project_many
  exact ((Cost.atom hz).inter (Cost.poly g)).enlarge (max_le le_rfl (le_max_left _ _)) (by omega)

variable [IsClosedImmersion f.left]

theorem estimate (h : Reduct.Sharp L B G) (hp : ∀ n X F D, Schemes.Generated K n X F D → B n X F D) :
    Z.Bound B G K := by
  apply Z.bound_of h
  apply h.closed
  rw [Z.union]
  refine union_cost _ _ (le_max_left _ _) (fun i => ?_)
  have hi := hp _ _ _ _ (.graph (Z.piece i).branch (Z.member i))
  exact (Cost.atom hi).enlarge (Z.piece_format K i) le_rfl

end Branch

end Estimate

/-! ## The cost on the union of the parameter patches -/

section Price

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

open SharpLN SharpLN.LN SharpLN.Filtration Boxes
namespace Branch

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X} {I : Type} [Fintype I]
  {k b m : ℕ} {A : Sections p f k I} (Z : Branch A b m)

def size := max (b+m) (Finset.univ.sup Z.charge)
def arity := Finset.univ.sup (fun i : I => b+(A.atlas i).slots+Z.extra i)

theorem format_le {K : ℕ → ℕ} (hm : Monotone K) (hk : Z.size ≤ K Z.size) :
    Z.format K ≤ max (K Z.size) Z.arity := by
  refine max_le (((le_max_left _ _).trans hk).trans (le_max_left _ _)) ?_
  apply Finset.sup_le
  intro i hi
  exact max_le_max (hm ((Finset.le_sup hi).trans (le_max_right _ _))) (Finset.le_sup (f := fun j => b+(A.atlas j).slots+Z.extra j) hi)

theorem format_simple {K : ℕ → ℕ} (hm : Monotone K) (hk : Z.size ≤ K Z.size)
    (he : ∀ i, Z.extra i = 0) : Z.format K ≤ K Z.size := by
  refine (Z.format_le hm hk).trans (max_le le_rfl (?_ : Z.arity ≤ K Z.size))
  apply Finset.sup_le
  intro i hi
  have ha : b+(A.atlas i).slots+2 ≤ Z.charge i := le_max_left _ _
  have hb : Z.charge i ≤ Z.size := (Finset.le_sup hi).trans (le_max_right _ _)
  rw [he]
  omega

def Price (K : ℕ → ℕ) := Psi (b+m) Z.graph (K Z.size)
  ((K Z.size+3) * ((K Z.size+3)*Z.degree)^cadExponent Z.arity)

theorem price {K : ℕ → ℕ} (hm : Monotone K) (hk : ∀ n, Counts.upper 582 n ≤ K n) : Z.Price K := by
  have hn : b+m ≤ K Z.size :=
    (le_max_left _ _).trans ((by omega : Z.size ≤ 2^20 + Z.size) |>.trans ((Counts.initial 582 _).trans (hk _)))
  have h := combined_cost Finset.univ (fun i => (Z.piece i).graph) (fun i => Counts.upper 582 (Z.charge i))
    (fun i => (Z.piece i).branch.degree) (fun i => b+(A.atlas i).slots+Z.extra i)
    (N := Z.arity) hn
    (fun i hi => (hk _).trans (hm ((Finset.le_sup hi).trans (le_max_right _ _))))
    (fun i _ => testBudget_pos _) (fun _ hi => Finset.le_sup (f := fun j => b+(A.atlas j).slots+Z.extra j) hi) (fun i _ => (Z.piece i).estimate.1)
  unfold Price degree
  rw [Z.union]
  simpa using h

end Branch

end Price

end SharpPeriods.LocalPeriods
