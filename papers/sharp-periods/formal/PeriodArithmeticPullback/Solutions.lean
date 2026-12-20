module

public import PeriodArithmeticPullback.Points

@[expose] public section

/-!
# The canonical local pullback on the solution sheaves
-/

namespace SharpPeriods.ArithmeticPullback

open Set Function Filter AlgebraicBundle AffineArithmetic

set_option autoImplicit false

noncomputable section

/-!
## Coordinate matrices related by an algebraic change of variables
-/

section pbRel

open scoped Classical Topology AlgebraicGeometry Schemes
open AlgebraicGeometry
variable {X Y : Schemes.Space} {M : X.left.Modules} {N : Y.left.Modules}
  {F : Connection M} {G : Connection N}
open SharpLN.LN
open FreeConnection (space read model standard)
variable (C : Chart M) {A : Type} [CommRing A] [Algebra ℂ A] (f : C.ring →ₐ[ℂ] A)
variable {n : ℕ} (E : Coframe.Coordinates ℂ A (Fin n))
  (B : FormalConnection.Flat A (Fin C.r → A))

def Relates (F : Connection M) : Prop :=
  ∀ i j k, matrix E B i j k = ∑ u, E.component i (f (C.t u)) * f (C.matrix F u j k)

def connection (F : Connection M) := pulled (coframe C.coordinates) (free (F.affine C.U) C.frame) f

theorem relates : Relates C f E (connection C f F) F := by
  intro i j k
  rw [connection,entry,chart_matrix]
  rfl

theorem identity : Relates C (AlgHom.id ℂ C.ring) (coframe C.coordinates) (free (F.affine C.U) C.frame) F := by
  intro i j k
  rw [chart_matrix,AffineArithmetic.component]
  simp only [AlgHom.id_apply,C.coordinates.dual,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

variable {l : ℕ} (p : Space l → Schemes.Point (space A)) (x v : Space l)

def speed (a : A) := fderiv ℂ (FreeConnection.evaluateAt p a) x v

theorem chain (h : Probe p x) (a : A) :
    speed p x v a = ∑ i, speed p x v (E.x i) * read (p x) (E.component i a) := by
  let U := FreeConnection.full A
  have hx : p x ∈ Op.locus U := FreeConnection.at_full _
  let q := Op.char U hx
  let e := FreeConnection.fromRing U
  let z := Probe.rate U p x v
  have he (b) : speed p x v b = z (e b) :=
    DFunLike.congr_fun (FreeConnection.scalar p x U hx h.continuous b).fderiv_eq.symm v
  have hr (b) : read (p x) b = q (e b) := DFunLike.congr_fun (FreeConnection.chars U hx).symm b
  let g := read (p x)
  let W : Spread.Cross g.toRingHom := {
    op := AddMonoidHom.mk' (speed p x v) (by
      intro b c
      simp only [he,map_add]
      exact h.sum U v hx _ _)
    product := by
      intro b c
      change speed p x v (b*c) = speed p x v b * read (p x) c + read (p x) b * speed p x v c
      simp only [he,hr,map_mul]
      have hy := h.product U v hx (e b) (e c)
      change z (e b * e c) = q (e b) * z (e c) + q (e c) * z (e b) at hy
      rw [hy];ring }
  apply E.chain W
  intro c
  change speed p x v (algebraMap ℂ A c) = 0
  have h' : FreeConnection.evaluateAt p (algebraMap ℂ A c) = fun _ => c :=
    funext fun y => (read (p y)).commutes _
  simp only [speed,h',fderiv_const_apply,zero_apply]

end pbRel

/-!
## Solving the pulled-back differential equation
-/

section pbSlope

open scoped Classical Topology AlgebraicGeometry Schemes
open AlgebraicGeometry
variable {X Y : Schemes.Space} {M : X.left.Modules} {N : Y.left.Modules}
  {F : Connection M} {G : Connection N}
open SharpLN.LN
open FreeConnection (space read model standard)
variable (C : Chart M) {A : Type} [CommRing A] [Algebra ℂ A] (f : C.ring →ₐ[ℂ] A)
variable {n : ℕ} (E : Coframe.Coordinates ℂ A (Fin n))
  (B : FormalConnection.Flat A (Fin C.r → A))
variable (h : Relates C f E B F) {l : ℕ} (p : Space l → Schemes.Point (space A)) (x v : Space l)

include h in
theorem coefficients (hp : Probe p x) (j k) :
    (∑ i, speed p x v (E.x i) * read (p x) (matrix E B i j k)) =
      ∑ i, speed p x v (f (C.t i)) * read (p x) (f (C.matrix F i j k)) := by
  have he (i) := h i j k
  simp only [he,map_sum,map_mul,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => by rw [← Finset.sum_mul,← chain E p x v hp]

include h in
theorem slope (hp : Probe p x) (j) (u : Dual M (base C f (p x))) :
    FreeConnection.slope E B p x v (C.vector _ u) (standard A C.r j) =
      ∑ i, Probe.rate C.U (base C f ∘ p) x v (C.t i) * u.eval ((F.affine C.U).apply (C.d i) (C.frame j)) := by
  have he (i) : Probe.rate C.U (base C f ∘ p) x v (C.t i) = speed p x v (f (C.t i)) := by
    unfold Probe.rate speed; rw [evaluate]
  have hv (i) : u.eval ((F.affine C.U).apply (C.d i) (C.frame j)) =
      ∑ k, read (p x) (f (C.matrix F i j k)) * C.vector _ u k := by
    rw [u.coordinates C.U (mem C f _) C.basis]; simp only [value];rfl
  simp only [he,hv]
  change (∑ i, speed p x v (E.x i) * ∑ k, read (p x) (matrix E B i j k) * C.vector _ u k) = _
  simp only [Finset.mul_sum,← mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul,← Finset.sum_mul,coefficients C f E B h p x v hp]

include h in
theorem solves {O : Set (Schemes.Point X)} {w : DualSection M} (hw : AlgebraicBundle.Horizontal F O w) :
    FreeConnection.Solves E B (base C f ⁻¹' O) (fun y => C.vector _ (w (base C f y))) := by
  intro _ p x hp hx j
  have hv (v : _) := hw.frame C (probe C f hp) hx (mem C f _) (v := v) j
  exact ⟨(hv 0).1,fun v => ((hv v).2).trans (slope C f E B h p x v hp j (w _)).symm⟩

end pbSlope

/-!
## The canonical local pullback on the solution sheaves
-/

section pbLocal

open scoped Classical Topology AlgebraicGeometry Schemes
open AlgebraicGeometry
variable {X Y : Schemes.Space} {M : X.left.Modules} {N : Y.left.Modules}
  {F : Connection M} {G : Connection N}
open SharpLN.LN
open FreeConnection (space read model standard)
variable (C : Chart M) {A : Type} [CommRing A] [Algebra ℂ A] (f : C.ring →ₐ[ℂ] A)
variable {n : ℕ} (E : Coframe.Coordinates ℂ A (Fin n))
  (B : FormalConnection.Flat A (Fin C.r → A))

def related (h : Relates C f E B F) : Pull F (model E B) (base C f) where
  continuous := continuous C f
  equiv y := (C.linear _ (mem C f y)).trans (FreeConnection.row y C.r).symm
  solutions hw := FreeConnection.Solves.horizontal (solves C f E B h hw)

def affine (F : Connection M) : Pull F (model E (connection C f F)) (base C f) :=
  related C f E _ (relates C f E)

abbrev inclusion := base C (AlgHom.id ℂ C.ring)

def restricted (F : Connection M) : Pull F (restriction C F) (inclusion C) :=
  related _ _ _ _ (identity C)

end pbLocal

end
end SharpPeriods.ArithmeticPullback
