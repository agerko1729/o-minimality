module

public import PeriodAlgebraicBundleResidue.Jacobi
public import PeriodProper.Reverse
public import PeriodAlgebraicBundleResidue.Ordering

@[expose] public section

/-! # Constructing commuting differential frames from coordinate functions -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleResidue

open Cartan Spread SharpPeriods.Lattice
namespace Coordinates

variable {K R I : Type} [Field K] [CommRing R] [Algebra K R]

def construct (W : Frame I R) (x : I → R)
    (base : ∀ i a, (W i).op (algebraMap K R a) = 0)
    (dual : ∀ i j, (W i).op (x j) = if i=j then 1 else 0)
    (kills : ∀ {S : Type} [CommRing S] {g : R →+* S} (U : Cross g),
      (∀ a, U.op (algebraMap K R a) = 0) → (∀ i, U.op (x i) = 0) → ∀ a, U.op a = 0) :
    Coframe.Coordinates K R I where
  frame := W
  x := x
  base := base
  dual := dual
  unique U V a b u := sub_eq_zero.mp (kills (U.diff V) (fun c => sub_eq_zero.mpr (a c))
    (fun i => sub_eq_zero.mpr (b i)) u)
  commute i j u := by
    let D := Gauss.bracket (W i) (W j)
    apply sub_eq_zero.mp
    refine kills (Cross.fromTarget (RingHom.id R) D) (fun c => ?_) (fun k => ?_) u
    · change (W i).op ((W j).op (algebraMap K R c)) - (W j).op ((W i).op (algebraMap K R c)) = 0
      simp [base]
    change (W i).op ((W j).op (x k)) - (W j).op ((W i).op (x k)) = 0
    simp only [dual,apply_ite,(W i).one,(W j).one,map_zero,ite_self,sub_self]

variable (X : Coframe.Coordinates K R I) (y : I → R)
def matrix : Matrix I I R := fun i j => (X.frame j).op (y i)

variable [Fintype I]
def field (j : I) : RingDerivative R :=
  let W := Cross.fromSource (RingHom.id R) (fun k => (matrix X y)⁻¹ k j) X.frame
  ⟨W.op,W.product⟩

def change (h : IsUnit (matrix X y).det) : Coframe.Coordinates K R I :=
  construct (field X y) y (by
    intro i a
    change ∑ k, _ * (X.frame k).op (algebraMap K R a) = 0
    simp [X.base]) (by
    intro i j
    have hh := congrArg (fun V : Matrix I I R => V j i) (Matrix.mul_nonsing_inv _ h)
    rw [Matrix.mul_apply,Matrix.one_apply] at hh
    change ∑ k, (matrix X y)⁻¹ k i * matrix X y j k = _
    simpa only [mul_comm,eq_comm] using hh) (by
    intro S _ g U hb hy a
    let T := (matrix X y).map g
    let v := fun j => U.op (X.x j)
    have hT : T.mulVec v = 0 := by
      funext j
      change (∑ k, g ((X.frame k).op (y j)) * U.op (X.x k)) = 0
      simpa only [mul_comm] using (X.chain U hb (y j)).symm.trans (hy j)
    have hi : IsUnit T.det := by
      change IsUnit (g.mapMatrix _).det
      rw [← g.map_det]
      exact h.map g
    have eq := congrArg T⁻¹.mulVec hT
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hi,Matrix.one_mulVec,Matrix.mulVec_zero] at eq
    rw [X.chain U hb]
    exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left (congrFun eq j) _)

end Coordinates

end SharpPeriods.AlgebraicBundleResidue


end

/-! ## A coframe on a principal open of polynomial space -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleResidue

open Cartan Spread SharpPeriods.Lattice MvPolynomial
namespace Coordinates

variable {K I : Type} [Field K]

def partial' (i : I) : RingDerivative (MvPolynomial I K) :=
  ⟨(pderiv i).toLinearMap.toAddMonoidHom,fun _ _ => pderiv_mul⟩

def polynomial : Coframe.Coordinates K (MvPolynomial I K) I := construct partial' X
  (fun _ _ => pderiv_C) (by
    intro i j
    change pderiv i (X j) = _
    by_cases h : i=j <;> simp [h]) (by
    intro S _ g U hb hx p
    induction p using MvPolynomial.induction_on with
    | C c => exact hb c
    | add p q h k => rw [map_add,h,k,add_zero]
    | mul_X p j h => rw [U.product,h,hx,zero_mul,mul_zero,add_zero])

variable {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (B : Coframe.Coordinates K R I) (f : R →ₐ[K] S) {q : R} (h : Proper.Localized f.toRingHom q)

def extended (i : I) : RingDerivative S := (h.extends_derivative (B.frame i)).choose

theorem extension (i : I) (a : R) : (extended B f h i).op (f a) = f ((B.frame i).op a) :=
  (h.extends_derivative (B.frame i)).choose_spec a

def localized [Fintype I] : Coframe.Coordinates K S I :=
  construct (extended B f h) (f ∘ B.x) (by
    intro i a
    rw [← f.commutes,extension,B.base,map_zero]) (by
    intro i j
    rw [comp_apply,extension,B.dual]
    split <;> simp) (by
    intro T _ g U hb hx a
    let V := Coframe.restrict U f.toRingHom
    have hc (b : R) : U.op (f b) = 0 := by
      change V.op b = 0
      rw [B.chain V (fun c => by change U.op (f _) = 0; rw [f.commutes,hb])]
      exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (hx i) _
    obtain ⟨j,b,he⟩ := h.lift a
    have hv := hc b
    change f b = f q ^ j * a at he
    rw [he,U.product,← map_pow,hc,zero_mul,zero_add,map_pow] at hv
    exact ((h.unit.pow j).map g).mul_left_cancel (hv.trans (mul_zero _).symm))

theorem away (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (q : R) [IsLocalization.Away q S] :
    Proper.Localized (algebraMap R S) q where
  unit := IsLocalization.Away.algebraMap_isUnit q
  lift y := by
    obtain ⟨n,x,he⟩ := IsLocalization.Away.surj q y
    exact ⟨n,x,he.symm.trans (mul_comm _ _)⟩
  kill x hx := by
    obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq q (hx.trans (map_zero _).symm)
    exact ⟨n,hn.trans (mul_zero _)⟩

end Coordinates

end SharpPeriods.AlgebraicBundleResidue


end

/-! ## The canonical residue model on the Jacobian open -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleResidue

open AlgebraicBundleShear MvPolynomial
namespace Etale

variable {K I : Type} [Field K] [Fintype I] {n : ℕ} (G : Graph K n I I)

def matrix : Matrix I I (MvPolynomial I K) := fun i j => pderiv j (G.polynomial i)
def det := (matrix G).det
abbrev Ambient := Localization.Away (det G)

def embed : MvPolynomial I K →ₐ[K] Ambient G := IsScalarTower.toAlgHom _ _ _

def old : Coframe.Coordinates K (Ambient G) I :=
  Coordinates.localized Coordinates.polynomial (embed G) (Coordinates.away _ _ (det G))

def y (i : I) : Ambient G := embed G (G.polynomial i)

theorem scalar : aeval (old G).x = embed G := (aeval_unique _).symm

theorem ambient_matrix : Coordinates.matrix (old G) (y G) = (embed G).mapMatrix (matrix G) := by
  ext i j
  change ((old G).frame j).op (embed G (G.polynomial i)) = embed G (pderiv j (G.polynomial i))
  rw [← scalar,coordinate_polynomial]

theorem regular : IsUnit (Coordinates.matrix (old G) (y G)).det := by
  rw [ambient_matrix,← AlgHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit (det G)

def patch : Patch G (Ambient G) where
  old := old G
  new := Coordinates.change (old G) (y G) (regular G)
  rule i := by rw [scalar]; rfl

theorem patch_det : (Jacobi.jac (patch G).old (patch G).new).det = embed G (det G) := by
  change (Coordinates.matrix (old G) (y G)).det = _
  rw [ambient_matrix,← AlgHom.map_det]; rfl

theorem clear (p : MvPolynomial I K) : (patch G).ordered (G.lift (p * det G)) = embed G p := by
  rw [Patch.ordered_lift]
  change aeval (old G).x _ * Jacobi.rho _ _ = _
  rw [scalar,map_mul,mul_assoc,← patch_det,Jacobi.unit,mul_one]

variable {R : Type} [CommRing R] [Algebra K R] (z : I → R)
  (h : IsUnit (aeval z (det G)))

def map : Ambient G →ₐ[K] R := IsLocalization.Away.liftAlgHom _ h

@[simp] theorem map_embed (p : MvPolynomial I K) : map G z h (embed G p) = aeval z p :=
  IsLocalization.Away.lift_eq _ h p

def residue : Poly K n →ₗ[K] R := (map G z h).toLinearMap.comp (patch G).ordered

theorem clear_residue (p : MvPolynomial I K) : residue G z h (G.lift (p * det G)) = aeval z p := by
  change map G z h ((patch G).ordered _) = _
  rw [clear,map_embed]

theorem tangent (j : I) (p : Poly K n) : residue G z h (G.module'.d (G.tangent j) p) = 0 := by
  change map G z h ((patch G).ordered _) = _
  rw [Patch.ordered_tangent,map_zero]

theorem position (j : I) (p : Poly K n) :
    residue G z h (G.module'.x (G.normal j) p) = aeval z (G.polynomial j) * residue G z h p := by
  change map G z h ((patch G).ordered _) = _
  rw [Patch.ordered_x,map_mul]
  change map G z h (embed G _) * _ = _
  rw [map_embed]; rfl

theorem direction (j : I) (D : SharpPeriods.Lattice.RingDerivative R)
    (hb : ∀ a, D.op (algebraMap K R a) = 0)
    (hd : ∀ i, D.op (aeval z (G.polynomial i)) = if j=i then 1 else 0) (p : Poly K n) :
    residue G z h (G.module'.d (G.normal j) p) = D.op (residue G z h p) := by
  let f := map G z h
  let W := Spread.Cross.fromTarget f.toRingHom D
  have hw (i : I) : W.op ((patch G).new.x i) = if j=i then 1 else 0 := by
    change D.op (map G z h (embed G _)) = _
    rw [map_embed,hd]
  have ht := (patch G).new.chain W (fun a => by change D.op (f _) = 0; rw [f.commutes,hb]) ((patch G).ordered p)
  simp only [hw,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte] at ht
  change map G z h ((patch G).ordered _) = _
  rw [Patch.ordered_d]
  exact ht.symm

end Etale

end SharpPeriods.AlgebraicBundleResidue
