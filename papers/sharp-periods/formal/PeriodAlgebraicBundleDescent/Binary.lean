module

public import PeriodAlgebraicBundleGrid
public import PeriodAlgebraicBundleCurve.Excision

@[expose] public section

/-! # The filtration of a binary principal cover -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleDescent

open AlgebraicBundleLine AlgebraicBundleGrid AlgebraicBundleGM
inductive Place | left | right | middle deriving DecidableEq
instance : Fintype Place := ⟨{.left,.right,.middle},by intro i;cases i <;> simp⟩
def cell {X : Type*} (a b c : X) : Place → X
  | .left => a
  | .right => b
  | .middle => c

def flag : Flag Place where
  order := cell 0 1 2
  inj i j h := by cases i <;> cases j <;> simp [cell] at *
  weight := cell 1 1 (-1)
  nz i := by cases i <;> simp [cell]

variable {A B C : System} (p : Map A C) (q : Map B C)
abbrev target := (p.difference q).cone

def pack (x : (target p q).E) : Rows (cell A B C)
  | .left => x.1.1
  | .right => x.1.2
  | .middle => x.2

def layers : Layers (cell A B C) flag (target p q) where
  code := {
    toFun := pack p q
    invFun := fun u => ((u .left,u .right),u .middle)
    left_inv _ := rfl
    right_inv u := by funext i; cases i <;> rfl
    map_add' u v := by funext i; cases i <;> rfl
    map_smul' a u := by funext i; cases i <;> rfl }
  step i v h := by
    cases i with
    | left => exact (one_smul ℂ _).symm
    | right => exact (one_smul ℂ _).symm
    | middle =>
      have ha : v.1.1=0 := h .left (by decide)
      have hb : v.1.2=0 := h .right (by decide)
      change p.f v.1.1 - q.f v.1.2 - C.d v.2 = (-1:ℂ) • C.d v.2
      rw [ha,hb,map_zero,map_zero,sub_zero,zero_sub,neg_one_smul]

variable {A' B' C' : System} {K : Type} [CommRing K] [Algebra ℂ K] {n : ℕ}
    {D : Coframe.Coordinates ℂ K (Fin n)}
    (a : Family D A A') (b : Family D B B') (c : Family D C C')
    (p' : Map A' C') (q' : Map B' C')

def triple : ∀ i,Family D (cell A B C i) (cell A' B' C' i)
  | .left => a
  | .right => b
  | .middle => c

abbrev totalπ := π (triple a b c) (layers p q) (layers p' q')
abbrev totalω := ω (triple a b c) (layers p q)
abbrev totalAct := act (triple a b c) (layers p q)

theorem π_apply (v) : totalπ p q a b c p' q' v = ((a.π.f v.1.1,b.π.f v.1.2),c.π.f v.2) := rfl
theorem ω_apply (i v) : totalω p q a b c i v = ((a.ω i v.1.1,b.ω i v.1.2),-c.ω i v.2) := by
  exact Prod.ext (Prod.ext (one_smul ℂ _) (one_smul ℂ _)) (neg_one_smul ℂ _)
theorem act_apply (s v) : totalAct p q a b c s v = ((a.act s v.1.1,b.act s v.1.2),c.act s v.2) := rfl
theorem sum_apply (u) : expand (totalω p q a b c) u =
    ((a.O.sum fun j => (u j).1.1,b.O.sum fun j => (u j).1.2),-c.O.sum fun j => (u j).2) := by
  apply (layers p q).equal;intro i
  rw [expand_eq]
  cases i with
  | left => exact one_smul ℂ _
  | right => exact one_smul ℂ _
  | middle => exact neg_one_smul ℂ _

end SharpPeriods.AlgebraicBundleDescent


end

/-! ## Gauss–Manin operator on a binary cover -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleDescent

open AlgebraicBundleLine AlgebraicBundleGrid AlgebraicBundleGM
variable {S S' A B C A' B' C' : System} {K : Type} [CommRing K] [Algebra ℂ K] {n : ℕ}
    {D : Coframe.Coordinates ℂ K (Fin n)}
    {s : Family D S S'} {a : Family D A A'} {b : Family D B B'} {c : Family D C C'}
    {p : Map A C} {q : Map B C} {p' : Map A' C'} {q' : Map B' C'}
    (hp : a.Compatible c p p') (hq : b.Compatible c q q')
include hp hq in
theorem binary : AlgebraicBundleGrid.Compatible (triple a b c) (layers p q) (layers p' q') where
  chain v := by
    refine Prod.ext (Prod.ext (a.π.chain _) (b.π.chain _)) ?_
    change p'.f (a.π.f v.1.1) - q'.f (b.π.f v.1.2) - C'.d (c.π.f v.2) = c.π.f (p.f v.1.1 - q.f v.1.2 - C.d v.2)
    rw [map_sub,map_sub,hp.projection,hq.projection,c.π.chain]
  anti i v := by
    change (target p q).d (totalω p q a b c i v) = -totalω p q a b c i ((target p q).d v)
    rw [ω_apply,ω_apply]
    refine Prod.ext (Prod.ext (a.anti _ _) (b.anti _ _)) ?_
    change p.f (a.ω i v.1.1) - q.f (b.ω i v.1.2) - C.d (-c.ω i v.2) =
      - -c.ω i (p.f v.1.1 - q.f v.1.2 - C.d v.2)
    rw [neg_neg,map_sub,map_sub,map_neg,hp.exterior,hq.exterior,c.anti,neg_neg]
  product r v := by
    change (target p q).d (totalAct p q a b c r v) = expand (totalω p q a b c)
      (fun i => totalAct p q a b c (diff D i r) v) + totalAct p q a b c r ((target p q).d v)
    rw [sum_apply]
    refine Prod.ext (Prod.ext (a.product _ _) (b.product _ _)) ?_
    change p.f (a.act r v.1.1) - q.f (b.act r v.1.2) - C.d (c.act r v.2) =
      -expand c.ω (fun i => c.act (diff D i r) v.2) + c.act r (p.f v.1.1 - q.f v.1.2 - C.d v.2)
    rw [map_sub,map_sub,hp.algebra,hq.algebra,c.product]
    abel
abbrev joint := combine (triple a b c) (layers p q) (layers p' q') (binary hp hq)
variable {f : Map S A} {g : Map S B} {f' : Map S' A'} {g' : Map S' B'}
  (hf : s.Compatible a f f') (hg : s.Compatible b g g')
  (e : Map.Commutes f q g p) (e' : Map.Commutes f' q' g' p')
include hf hg in
theorem relates : s.Compatible (joint hp hq) e.mv e'.mv where
  projection v := Prod.ext (Prod.ext (hf.projection v) (hg.projection v)) (map_zero c.π.f)
  exterior i v := by
    change totalω p q a b c i (e.mv.f v) = e.mv.f (s.ω i v)
    rw [ω_apply]
    exact Prod.ext (Prod.ext (hf.exterior i v) (hg.exterior i v))
      (show -c.ω i 0 = 0 by rw [map_zero,neg_zero])
  algebra r v := Prod.ext (Prod.ext (hf.algebra r v) (hg.algebra r v)) (map_zero (c.act r))
include hp hq hf hg e in
theorem gluing (he : Injective e'.mv.h) (ha : a.Regular) (hb : b.Regular) (hc : c.Regular) : s.Regular := by
  apply embedding (relates hp hq hf hg e e').relates.linear he
  exact AlgebraicBundleGrid.regular (triple a b c) (layers p q) (layers p' q') (binary hp hq) fun i => by
    cases i with
    | left => exact ha
    | right => exact hb
    | middle => exact hc

end SharpPeriods.AlgebraicBundleDescent
