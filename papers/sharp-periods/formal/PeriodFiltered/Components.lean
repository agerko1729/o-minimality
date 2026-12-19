module

public import PeriodFiltered.Incidence
public import PeriodMixed.Theorem

@[expose] public section

/-!
# Geometric origin and branch graphs for projective diagrams
-/

namespace SharpPeriods.Filtered

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Composing logarithmic restriction maps
-/

section Preserve

open Spread
open scoped Classical

variable {K R S U : Type} [Field K] [CommRing R] [CommRing S] [CommRing U]
  [Algebra K R] [Algebra K S] [Algebra K U] {P : Smooth K R} {Q : Smooth K S} {T : Smooth K U}
  {f : R →ₐ[K] S} {g : S →ₐ[K] U}

theorem monomial (h : P.Preserves Q f) {x : R} (hx : x ∈ P.monomials) :
    IsLeftRegular (f x) ∧ f x ∈ Q.monomials := by
  have ho : IsLeftRegular (1:S) ∧ (1:S) ∈ Q.monomials := ⟨isUnit_one.isRegular.left,Q.monomials.one_mem⟩
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨j,rfl⟩
    · have hu := (show IsUnit x from hx).map f
      exact ⟨hu.isRegular.left,Submonoid.subset_closure (Or.inl hu)⟩
    · by_cases he : j ∈ P.logarithmic
      · rw [Smooth.weight,ite_eq_left he]; exact h j he
      · rw [Smooth.weight,ite_eq_right he,map_one]; exact ho
  | one => rw [map_one]; exact ho
  | mul x y _ _ hx hy => rw [map_mul]; exact ⟨hx.1.mul hy.1,Q.monomials.mul_mem hx.2 hy.2⟩

theorem preserves (hf : P.Preserves Q f) (hg : Q.Preserves T g) : P.Preserves T (g.comp f) :=
  fun i hi => monomial hg (hf i hi).2

end Preserve

/-!
## Algebraic diagrams of smooth projective components
-/

section System

open Cartan Koszul Spread
open scoped Classical

variable {s : ℕ} (A : Index (Fin s)) {ι K : Type} [LinearOrder ι] [Fintype ι] [Field K]
  (R : Product (Fin s) (Face ι) → Type) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]

/-- One common set of projective chart labels, with natural
algebraic restrictions between components over each chart. -/
structure Components where
  refl : Reflexive A
  later : Later A
  space : ∀ i, Sheaves.Space K (part R i)
  quotient : ∀ i, (space i).Quotient
  localized : ∀ i, (space i).Localized
  patch : ∀ j, Spread.Smooth K (R j)
  boundary : ∀ i, Proper.Boundary (space i) (fun b => patch ⟨i,b⟩)
  map : ∀ {i j}, A.below i j → ∀ a, R ⟨i,a⟩ →ₐ[K] R ⟨j,a⟩
  identity : ∀ i a, map (refl i) a = AlgHom.id K (R ⟨i,a⟩)
  comp : ∀ {i j k} (f : A.below i j) (g : A.below j k) a, (map g a).comp (map f a) = map (A.trans _ _ _ f g) a
  natural : ∀ {i j} (f : A.below i j) {a b : Face ι} (g : a ≤ b),
    (map f b).comp ((space i).res g) = ((space j).res g).comp (map f a)
  compatible : ∀ {i j} (f : A.below i j) a, (patch ⟨i,a⟩).Preserves (patch ⟨j,a⟩) (map f a)

namespace Components

variable {A R} (T : Components (K := K) A R)

def index := product A (Koszul.index ι) T.refl cech_refl

theorem ordered : Ordered T.index (fun _ => Koszul.index ι) := Filtered.ordered _ _ _ _ T.later

def change {x y : Product (Fin s) (Face ι)} (f : T.index.below x y) : R x →ₐ[K] R y :=
  ((T.space y.1).res f.2).comp (T.map f.1 x.2)

theorem composition {x y z : Product (Fin s) (Face ι)} (f : T.index.below x y) (g : T.index.below y z) :
    (T.change g).comp (T.change f) = T.change (T.index.trans _ _ _ f g) := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  obtain ⟨k,c⟩ := z
  have he (u) : T.map g.1 b ((T.space j).res f.2 u) = (T.space k).res f.2 (T.map g.1 a u) :=
    DFunLike.congr_fun (T.natural g.1 f.2) u
  have hc (u) : T.map g.1 a (T.map f.1 a u) = T.map (A.trans _ _ _ f.1 g.1) a u :=
    DFunLike.congr_fun (T.comp f.1 g.1 a) u
  refine AlgHom.ext fun x => ?_
  change (T.space k).res g.2 (T.map g.1 b ((T.space j).res f.2 (T.map f.1 a x))) = _
  rw [he,hc]
  exact (T.space k).comp (show a ≤ b from f.2) (show b ≤ c from g.2) _

def family : Spread.Family K T.index R where
  patch := T.patch
  map f := T.change f
  comp := T.composition
  preserves {x y} f := Filtered.preserves (T.compatible f.1 x.2) ((T.boundary y.1).forward _ _ f.2)

end Components

end System

/-!
## Geometric origin and branch graphs for projective diagrams
-/

section Geometric

open Cartan Koszul Spread SharpPeriods.Lattice
open scoped Classical

namespace Components

variable {s : ℕ} {A : Index (Fin s)} {ι K : Type} [LinearOrder ι] [Fintype ι] [Field K]
  {R : Product (Fin s) (Face ι) → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
  (T : Components (K := K) A R) (i : Fin s)

theorem same {a b : Face ι} (g : a ≤ b) :
    (T.ordered.family T.family i).map (i := a) (j := b) g = (T.space i).res g := by
  change ((T.space i).res g).comp (T.map (T.refl i) a) = _
  rw [T.identity,AlgHom.comp_id]

def projective : Proper.Atlas (T.ordered.family T.family i) where
  space := T.space i
  quotient := T.quotient i
  localized := T.localized i
  same _ _ := T.same i
  backwards a b g := by rw [T.same]; exact (T.boundary i).backward a b g

theorem geometric : Projective T.family := ⟨T.ordered,fun i => ⟨T.projective i⟩⟩

variable {n : ℕ} {D : Calculus K (Fin n)} (h : Commuting D)

theorem origin : Mixed.Origin (T.family.connection h) := T.geometric.origin h

end Components

open AlgebraicChart Descent

variable {n a r : ℕ} {A : Affine n a} (S : Point.Component A) (P : Point.Equation A r)
  {s : ℕ} {ι : Fin s → Type} [∀ i, LinearOrder (ι i)] [∀ i, Fintype (ι i)]
  {B : Cartan.Index (Σ i, Face (ι i))} {R : (Σ i, Face (ι i)) → Type} [∀ j, CommRing (R j)] [∀ j, Algebra S.K (R j)]
  {T : Spread.Family S.K B R}

theorem sections (h : Projective T) (Z : Point.Sections (T.connection S.commutes) (P.atPoint S)) :
    Mixed.Geometric A P.localMatrix :=
  Mixed.sections P S _ (h.origin S.commutes) Z

theorem admissible (hA : General.Semialgebraic A) (h : Projective T)
    (Z : Point.Sections (T.connection S.commutes) (P.atPoint S)) :
    General.Admissible A P.localMatrix :=
  (sections S P h Z).admissible hA

end Geometric

end
end SharpPeriods.Filtered
