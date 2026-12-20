module

public import PeriodAlgebraicBundle.Fields

public import PeriodAlgebraicBundleAction.Restriction

@[expose] public section

/-! # Equivalence between connections and full left differential actions on smooth schemes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAction

open AlgebraicBundle CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry Schemes
variable {X : Schemes.Space} {M N : X.left.Modules}

theorem connection_ext {F H : Connection M} (e : ∀U,F.affine U=H.affine U) : F=H := by
  have q := funext e
  cases F;cases H;cases q;rfl
theorem dModule_ext {P Q : DModule M} (e : ∀U,P.affine U=Q.affine U) : P=Q := by
  have q := funext e
  cases P;cases Q;cases q;rfl

variable [Smooth X.hom]
def lift (F : Connection M) : DModule M where
  affine U := Affine.lift (F.affine U)
  res {U V} h p q e := by
    let A := Affine.lift (F.affine U)
    let B := Affine.lift (F.affine V)
    let t := Stalk.cut M (show V.val≤U.val from h)
    have hs : Restriction.Linear (Op.res U V h) t := M.map_smul (homOfLE (show V.val≤U.val from h))
    have hd : Restriction.Horizontal (Op.res U V h) A B t := by
      unfold Restriction.Horizontal
      rw [Affine.underlying,Affine.underlying]
      exact fun _ _ he => F.res h he
    exact (Restriction.all_iff _ A B t hs (Op.etale _ _ h)).mpr hd p q e
theorem underlying (F : Connection M) : (lift F).connection = F :=
  connection_ext fun _ => Affine.underlying _
theorem unique {P Q : DModule M} (e : P.connection=Q.connection) : P=Q :=
  dModule_ext fun U => Affine.unique (congrArg (fun F : Connection M => F.affine U) e)
def equivalence (M : X.left.Modules) : DModule M ≃ Connection M where
  toFun := DModule.connection
  invFun := lift
  left_inv _ := unique (underlying _)
  right_inv := underlying

end SharpPeriods.AlgebraicBundleAction


end

/-! ## Which sheaf morphisms preserve a differential action -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAction

open AlgebraicBundle CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry Schemes
variable {X : Schemes.Space} {M N : X.left.Modules}

open Operators
def Linear (P : DModule M) (Q : DModule N) (f : N ⟶ M) :=
  ∀ (U : AlgebraicBundle.Op X) (p : ring (Op.ring U)) (a : Op.sections U N),
    (P.affine U).act p (f.app U.val a) = f.app U.val ((Q.affine U).act p a)
def Flat (P : Connection M) (Q : Connection N) (f : N ⟶ M) :=
  ∀ (U : AlgebraicBundle.Op X) (d : Vec (Op.ring U)) (a : Op.sections U N),
    (P.affine U).apply d (f.app U.val a) = f.app U.val ((Q.affine U).apply d a)
def Isomorphism (P : DModule M) (Q : DModule N) (e : N ≅ M) :=
  Linear P Q e.hom ∧ Linear Q P e.inv


theorem affine_map {K Y W : Type} [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K]
    [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module K W]
    (P : Left K Y) (Q : Left K W) (t : W →ₗ[K] Y)
    (h : ∀d a,P.act (field d) (t a) = t (Q.act (field d) a)) :
    ∀p a,P.act p (t a) = t (Q.act p a) := by
  let A := P.act
  let B := Q.act
  change ∀p a,A p (t a) = t (B p a)
  apply induction
  · intro b a
    rw [P.scalar,Q.scalar,map_smul]
  · intro d a; exact h d a
  · intro p q hp hq a
    rw [map_add,map_add]
    change A p (t a)+A q (t a)=t (B p a+B q a)
    rw [map_add,hp,hq]
  · intro p q hp hq a
    rw [map_mul,map_mul]
    change A p (A q (t a)) = t (B p (B q a))
    rw [hq,hp]

variable [Smooth X.hom]
theorem linear_iff (P : DModule M) (Q : DModule N) (f : N ⟶ M) :
    Linear P Q f ↔ Flat P.connection Q.connection f := by
  constructor
  · exact fun h U d => h U (field d)
  intro h U
  let t : Op.sections U N →ₗ[Op.ring U] Op.sections U M := (f.val.app (.op U.val)).hom
  exact affine_map (P.affine U) (Q.affine U) t (h U)
theorem morphism (F : Connection M) (G : Connection N) (f : N ⟶ M) :
    Linear (lift F) (lift G) f ↔ Flat F G f := by rw [linear_iff,underlying,underlying]
theorem iso (F : Connection M) (G : Connection N) (e : N ≅ M) :
    Isomorphism (lift F) (lift G) e ↔ Flat F G e.hom ∧ Flat G F e.inv :=
  and_congr (morphism F G e.hom) (morphism G F e.inv)
theorem uniquely (F : Connection M) (G : Connection N) (P : (N ≅ M) → Prop) :
    (∃! e,P e ∧ Isomorphism (lift F) (lift G) e) ↔ (∃! e,P e ∧ Flat F G e.hom ∧ Flat G F e.inv) := by
  simp only [iso]

end SharpPeriods.AlgebraicBundleAction
