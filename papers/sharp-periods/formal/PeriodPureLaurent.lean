module

public import PeriodPureLaurent.Twists

@[expose] public section

/-! # Serre-dual sums of line twists and the genus formula -/

noncomputable section

open Function Set
open scoped Classical
namespace SharpPeriods.PureLaurent
open PureCurve PureTwoRows
variable {J:Type} (d:J→ℤ)

variable {R S A:Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] [CommRing A] [Algebra ℂ A]
    (f:R→ₐ[ℂ]A) (g:S→ₐ[ℂ]A)

open DeRham LaurentPolynomial
attribute [local instance] AlgebraicBundleRelative.scalar

def transpose (J:Type) : ((J→P) × (J→P)) ≃ₗ[ℂ] (J→P×P) where
  toFun x i:=(x.1 i,x.2 i)
  invFun x:=(fun i=>(x i).1,fun i=>(x i).2)
  left_inv _:=rfl
  right_inv _:=rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

structure Split (n:ℕ) where
  w : Omega ℂ R n ≃ₗ[ℂ] (J→P)
  e : Omega ℂ S n ≃ₗ[ℂ] (J→P)
  o : Omega ℂ A n ≃ₗ[ℂ] (J→L)
  west : ∀x i,o (pull f n x) i=incl (w x i)
  east : ∀x i,o (pull g n x) i=T (d i)*reverse (e x i)

variable {d f g} {n:ℕ}
def Split.coords (s:Split d f g n) : PureDuo.Coordinates f g n (Diff d) where
  w:=(s.w.prodCongr s.e).trans (transpose J)
  j:=s.o.trans (LinearEquiv.neg ℂ)
  eq x y:=by
    funext i
    change -(s.o (pull g n y - pull f n x) i)=delta (d i) (s.w x i,s.e y i)
    rw [map_sub,Pi.sub_apply,s.west,s.east,delta_eq,neg_sub]

variable [Fintype J]
theorem Split.row (s:Split d f g n) : PureDuo.Row f g n (left d) (right d):=
  s.coords.row (dimensions d)

theorem table (H:∀n,1<n → Subsingleton (Omega ℂ R n) ∧ Subsingleton (Omega ℂ S n) ∧ Subsingleton (Omega ℂ A n))
    (s:Split d f g 0) {e:J≃J} (t:Split (dual d e) f g 1) (v:left d=1) :
    PureDuo.Data f g (right d) where
  forms:=H
  functions:=by rw [←v];exact s.row
  differentials:=by
    have h:=t.coords.row (duality d e)
    rwa [v] at h

end SharpPeriods.PureLaurent

end

noncomputable section

open Function Set
open scoped Classical
namespace SharpPeriods.PureLaurent
open PureCurve PureTwoRows

def weights (m d:ℕ) (i:Fin (m+1)) := - (i.val:ℤ) * d
def genus (m d:ℕ) := right (weights m d)

theorem reversed (m d:ℕ) (i:Fin (m+1)) :
    dual (weights m d) Fin.revPerm i = (m:ℤ)*d-2+weights m d i := by
  have v:(Fin.revPerm i).val+i.val=m:=by
    change m+1-(i.val+1)+i.val=m
    omega
  have k:((Fin.revPerm i).val:ℤ)=m-i.val:=by omega
  unfold dual weights
  rw [k];ring

theorem functions (m d:ℕ) (hd:0<d) : left (weights m d)=1:=by
  rw [left,Finset.sum_eq_single 0]
  · simp [weights,Length]
  · intro i _ h
    have hi:0<(i.val:ℤ):=by have := Fin.pos_iff_ne_zero.mpr h; omega
    have hp:0<(d:ℤ):=by omega
    have p:=mul_pos hi hp
    simp only [Length,weights,neg_mul]
    omega
  simp

theorem formula (m d:ℕ) (hd:0<d) : 2*(genus m d:ℤ)=(m:ℤ)*((m+1)*d-2) := by
  induction m with
  | zero=>simp [genus,right,weights,Width]
  | succ m ih =>
    have h:genus (m+1) d = genus m d + Width (-((m:ℤ)+1)*d) := by
      unfold genus right
      rw [Fin.sum_univ_castSucc]
      simp only [weights,Fin.val_castSucc,Fin.val_last,Nat.cast_add,Nat.cast_one]
    rw [h,Nat.cast_add]
    have p:0<((m:ℤ)+1)*d:=mul_pos (by omega) (by omega)
    have e:(Width (-((m:ℤ)+1)*d):ℤ)=((m:ℤ)+1)*d-1:=by simp only [Width,neg_mul];omega
    rw [e,Nat.cast_add,Nat.cast_one]
    linear_combination ih

structure Claims : Prop where
  dimension : ∀ {J : Type} [Fintype J] (d : J → ℤ),
    Dimensions (Diff d) (left d) (right d) ∧ ∀e:J≃J,Dimensions (Diff (dual d e)) (right d) (left d)
  genus : ∀m d:ℕ, 0<d → left (weights m d)=1 ∧ 2*(genus m d:ℤ)=(m:ℤ)*((m+1)*d-2)
  compute : ∀ {J : Type} [Fintype J] (d:J→ℤ) (e:J≃J) {R S A:Type}
    [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] [CommRing A] [Algebra ℂ A]
    (f:R→ₐ[ℂ]A) (g:S→ₐ[ℂ]A),
    (∀n,1<n → Subsingleton (DeRham.Omega ℂ R n) ∧ Subsingleton (DeRham.Omega ℂ S n) ∧
      Subsingleton (DeRham.Omega ℂ A n)) → Nonempty (Split d f g 0) →
    Nonempty (Split (dual d e) f g 1) → left d=1 → PureDuo.Data f g (right d)

theorem verified : Claims where
  dimension d:=⟨dimensions d,duality d⟩
  genus m d h:=⟨functions m d h,formula m d h⟩
  compute := by
    intro J _ d e R S A _ _ _ _ _ _ f g h a b c
    exact table h a.some b.some c

end SharpPeriods.PureLaurent
