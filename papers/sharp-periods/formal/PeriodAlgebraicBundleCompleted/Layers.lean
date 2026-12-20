module

public import PeriodAlgebraicBundleCuts
public import PeriodAlgebraicBundleCech.Class
public import PeriodBaseChange.Functorial

@[expose] public section

/-! # The completed Čech total complex -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCompleted
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleUnion AlgebraicBundleSaturated AlgebraicBundleAdic
open AlgebraicBundleDiagram (flag forward)
open AlgebraicPairs Cech
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    (A : Covering m K)
abbrev scalar : Module ℂ A.cochains.Cochain :=
  Module.compHom _ (algebraMap ℂ K)
attribute [local instance] scalar
local instance : IsScalarTower ℂ K A.cochains.Cochain := IsScalarTower.of_algebraMap_smul (R:=ℂ) (A:=K) (M:=A.cochains.Cochain) (fun _ _ => rfl)
abbrev whole : Data K where
  C := { unmarked (A.cochains.D.restrictScalars ℂ) (A.cochains.squared A.cancel) with
    E:=A.cochains.Cochain,add:=inferInstance,scalar:=scalar A }
  act := Algebra.lsmul ℂ ℂ A.cochains.Cochain (A:=K)
  diff b x := A.cochains.D.map_smul b x
theorem times (b : K) (x : (whole A).C.E) (n : ℕ) (i : Index m) :
    (whole A).act b x n i = algebraMap K (A.ring i) b • x n i :=
  (algebraMap_smul (A.ring i) b (x n i)).symm
variable [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
abbrev node (i : Index m) := complex K (A.ideal i)
def swap : (whole A).C.E ≃ₗ[ℂ] (∀i,((node A i).C.E)) where
  toFun x i n := x n i
  invFun x n i := x i n
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' b x := by
    funext i n
    change (whole A).act (algebraMap ℂ K b) x n i=b • x n i
    rw [times,← IsScalarTower.algebraMap_apply ℂ K,algebraMap_smul]

def parts : AlgebraicBundleGrid.Layers (fun i => (node A i).C) (flag (shape m)) (whole A).C where
  code := swap A
  step i x h := by
    funext n
    have he : A.cochains.horizontal n i x=0 := by
      unfold Hartshorne.Algebras.horizontal
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun e _ => ?_
      have hz : x n j=0 := congrFun (h j (forward _ e)) n
      rw [hz,map_zero,smul_zero]
    have hs : A.cochains.sign i=algebraMap ℂ (A.ring i) ((shape m).sign i) := by
      simp [Hartshorne.Algebras.sign,Diagram.Shape.sign]
    change A.cochains.D x n i=_
    rw [A.cochains.D_eq x]
    change _ • A.cochains.vertical i x n+A.cochains.horizontal n i x=_
    rw [he,add_zero,hs,algebraMap_smul]
    cases n <;> rfl

end SharpPeriods.AlgebraicBundleCompleted


end

/-! ## Removing the row signs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCompleted
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleUnion AlgebraicBundleSaturated AlgebraicBundleAdic
open AlgebraicBundleDiagram (flag forward)
open AlgebraicPairs Cech
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    (A : Covering m K) [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
abbrev mark (i : Index m) (n : ℕ) := (shape m).sign i ^ n
theorem norm (i : Index m) : (shape m).sign i * (shape m).sign i = 1 := by
  simp only [Diagram.Shape.sign,← mul_pow,neg_mul_neg,one_mul,one_pow]
theorem repeat' (i : Index m) (n) : mark i n * mark i n = 1 := by
  rw [mark,← mul_pow,norm,one_pow]
def adjust (i : Index m) : (node A i).C.E ≃ₗ[ℂ] (node A i).C.E where
  toFun v n := mark i n • v n
  invFun v n := mark i n • v n
  left_inv v := funext fun n => by
    change mark i n • mark i n • v n = v n
    rw [smul_smul,repeat',one_smul]
  right_inv v := funext fun n => by
    change mark i n • mark i n • v n = v n
    rw [smul_smul,repeat',one_smul]
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' b x := funext fun n => smul_comm (mark i n) b (x n)

theorem step (i : Index m) (v : (node A i).C.E) :
    adjust A i ((shape m).sign i • (node A i).C.d v) = (node A i).C.d (adjust A i v) := by
  funext n
  cases n with
  | zero =>
    change mark i 0 • (shape m).sign i • (0:DeRham.Completed K (A.ideal i) 0)=0
    rw [smul_zero,smul_zero]
  | succ n =>
    let f := (node A i).C.d
    have he : f (adjust A i v) (n+1) = f (mark i n • v) (n+1) := rfl
    change mark i (n+1) • (shape m).sign i • f v (n+1) = f (adjust A i v) (n+1)
    rw [he,map_smul,smul_smul,mark,pow_succ,mul_assoc,norm,mul_one];rfl

def grouped : Grouped (flag (shape m)) (node A) (whole A) where
  parts := {
    code := (swap A).trans (LinearEquiv.piCongrRight (adjust A))
    step := fun i x h => by
      have e := (parts A).step i x (fun j hj => (adjust A j).injective ((h j hj).trans (map_zero _).symm))
      change adjust A i ((parts A).code ((whole A).C.d x) i) = 1 • (node A i).C.d (adjust A i (swap A x i))
      rw [e,one_smul]
      exact step A i _ }
  times i b x := by
    change Index m at i
    funext n
    change mark i n • ((whole A).act b x n i)=algebraMap K (A.ring i) b • (mark i n • x n i)
    rw [times]
    exact smul_comm _ _ _

end SharpPeriods.AlgebraicBundleCompleted


end

/-! ## Change of coefficients on the filtered total complex -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCompleted
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleUnion AlgebraicBundleSaturated AlgebraicBundleAdic
open AlgebraicBundleDiagram (flag forward)
open AlgebraicPairs Cech
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    {L : Type} [CommRing L] [Algebra ℂ L] {A : Covering m K} {B : Covering m L}
    {p : K →ₐ[ℂ] L} (u : RelativeBase.Arrow p A B)
attribute [local instance] scalar
def shift : Map (whole A).C (whole B).C where
  f := { toFun := u.total
         map_add' := map_add _
         map_smul' := fun b x => by
           change u.total (algebraMap ℂ K b • x)=algebraMap ℂ L b • u.total x
           exact (map_smulₛₗ u.total _ _).trans (congrArg (· • _) (p.commutes b)) }
  chain x := (u.differential x).symm
theorem semi : (whole A).Linear (whole B) p (shift u) := map_smulₛₗ u.total

variable [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    [∀i,Algebra ℂ (B.ring i)] [∀i,IsScalarTower ℂ L (B.ring i)]
def point (i : Index m) : Map (node A i).C (node B i).C :=
  arrow (u.atNode i) (u.along i)
theorem same : (grouped A).Agrees (grouped B) (shift u) (point u) := by
  intro i x
  change Index m at i
  funext n
  exact (congrFun ((point u i).f.map_smul (mark i n) (swap A x i)) n).symm
theorem unit (i) : (node A i).Linear (node B i) p (point u i) := linear _ _
theorem test [Algebra K L] [Module.Flat K L] (e : AlgebraicBundleSaturated.Agrees L p.toRingHom)
    (h : ∀i,(node A i).Test (node B i) (point u i) L) :
    (whole A).Test (whole B) (shift u) L := (same u).localized (unit u) e h

end SharpPeriods.AlgebraicBundleCompleted
