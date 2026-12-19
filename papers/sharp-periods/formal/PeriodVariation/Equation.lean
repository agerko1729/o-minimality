module

public import PeriodVariation.Direction
public import PeriodConnecting.Lifts
public import PeriodVariation.Product

@[expose] public section

/-! # Reading the differential equation on a one-dimensional base slice -/

noncomputable section
set_option autoImplicit false
open Function SharpPeriods.DeRham SharpPeriods.FormalConnection
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Hartshorne.Algebras
open scoped Classical
namespace SharpPeriods.Variation

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {I : Ideal A} {n : ℕ}

theorem insert_scale (t a : A) (x : Completed R I n) :
    insertD R I t n (a • x) = a • insertD R I t n x := by
  refine Adic.ext (fun r => ?_)
  have h := Adic.lifts I r x
  exact ⟨_,insert_reads t (h.smul a),by rw [map_smul];exact (insert_reads t h).smul a⟩

variable {m k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {B : Covering m K}
    {d : Derivation ℂ K K} (F : Vector d B) (t : K)
    (x y : (absolute B).cochains.Cochain) (h : (quotient B).total x = 0)
    (hy : F.contract x = (quotient B).total y) (i : (shape m).Node)

include h in
theorem vanish (S : Sample ℂ ((absolute B).ring i) ℂ 0) (hs : S.Along ((absolute B).ideal i)) :
    S.evaluate hs (x 0 i) = 0 := by
  let _ : Algebra K ((absolute B).ring i) := B.alg i
  exact degree_zero ((quotient B).atNode i) rfl ((quotient B).along i) S hs (x 0 i) (congrFun (congrFun h 0) i)

def Follows (S : Sample ℂ ((absolute B).ring i) ℂ (n+1)) :=
  ∀ c : K, S.tangent (coefficient B c i) = S.point (coefficient B (d c) i) • S.tangent (coefficient B t i)

include h hy in
theorem transport (S : Sample ℂ ((absolute B).ring i) ℂ (n+1)) (hs : S.Along ((absolute B).ideal i))
    (hf : Follows (d:=d) t i S) :
    S.evaluate hs (x (n+1) i) = S.evaluate hs (prepend B t y (n+1) i) := by
  let _ : Algebra K ((absolute B).ring i) := B.alg i
  let q := (quotient B).atNode i
  let G := F.tangent.defect i
  have he : ∀ c, S.tangent (coefficient B c i) = S.point (G.rate (coefficient B c i)) • S.tangent (coefficient B t i) := by
    intro c
    have hp : G.rate (coefficient B c i) = coefficient B (d c) i := F.rate_base c i
    rw [hp,hf c]
  have ho : (quotient B).cell n i (F.tangent.cell n i (x (n+1) i)) =
      (quotient B).cell n i (twist ℂ i • y n i) := by
    have hh := congrFun (congrFun hy n) i
    change (quotient B).cell n i (twist ℂ i • F.tangent.cell n i (x (n+1) i)) = (quotient B).cell n i (y n i) at hh
    rw [map_smulₛₗ,← hh,← map_smulₛₗ,smul_smul,Homotopy.Flow.twist_sq,one_smul]
  have hu := Direction.evaluate q rfl ((quotient B).along i) (F:=G) (t:=coefficient B t i) he rfl
    (F.tangent.hom.along i) hs (x (n+1) i) (twist ℂ i • y n i) (congrFun (congrFun h (n+1)) i) ho
  rw [hu,prepend]
  congr 1
  unfold insertCell
  simpa only [IsScalarTower.algebraMap_smul] using
    insert_scale (coefficient B t i) (algebraMap ℂ ((absolute B).ring i) (twist ℂ i)) (y n i)

end SharpPeriods.Variation


end

/-! # The algebraic differential system as an identity on tangent samples -/

noncomputable section
set_option autoImplicit false
open Function SharpPeriods.DeRham SharpPeriods.FormalConnection
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Hartshorne.Algebras
open scoped Classical
namespace SharpPeriods.Variation

variable {K : Type} [CommRing K] [Algebra ℂ K] {m n k : ℕ} (A : Covering m K)

def base (c : K) : Section (absolute A) :=
  ⟨coefficient A c,fun i j h => (A.restrict i j h).commutes c⟩

theorem project_base (c : K) (u : (absolute A).cochains.Cochain) :
    (quotient A).total ((base A c).prod u) = c • (quotient A).total u := by
  funext n i
  have hh := ((quotient A).atNode i).scale ((quotient A).along i) (u n i) (coefficient A c i)
  rw [show ((quotient A).atNode i).map (coefficient A c i) = algebraMap K (A.ring i) c from rfl,
    IsScalarTower.algebraMap_smul] at hh
  exact hh

variable {A} {ι κ : Type} [Fintype κ] {d : ι → Derivation ℂ K K}
    {F : ∀ i, Vector (d i) A} {M : ι → κ → κ → K} {z : κ → A.cochains.Cohomology k}
    (P : LiftsSystem F M z) (i : ι) (j : κ)

def rhs := ∑ b,(base A (M i j b)).prod (P.y b)

theorem equation : (F i).contract ((absolute A).cochains.D (P.y j)) = (quotient A).total (rhs P i j) := by
  rw [P.differential]
  simp only [rhs,map_sum,project_base,P.projects]

theorem relative_zero : (quotient A).total ((absolute A).cochains.D (P.y j)) = 0 :=
  Vector.in_kernel (P.projects j)

variable (t : K) (a : (shape m).Node) (S : Sample ℂ ((absolute A).ring a) ℂ (n+1))
    (hs : S.Along ((absolute A).ideal a)) (he : Follows (d:=d i) t a S)

include he in
theorem evaluate :
    S.evaluate hs ((absolute A).cochains.D (P.y j) (n+1) a) =
      twist ℂ a * ∑ b,S.point (coefficient A (M i j b) a) * S.evaluate hs (insertCell A t a n (P.y b n a)) := by
  rw [transport (F i) t _ _ (relative_zero P j) (equation P i j) a S hs he,prepend]
  change S.evaluate hs (((-1:ℂ)^((shape m).level a)) • _) = _
  rw [evaluate_twist]
  congr 1
  simp only [rhs,Finset.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold Section.prod base insertCell
  rw [insert_scale,Sample.scale]

end SharpPeriods.Variation


end

/-! # Horizontal combinations have zero coboundary on a coordinate slice -/

noncomputable section
set_option autoImplicit false
open Function SharpPeriods.DeRham SharpPeriods.FormalConnection
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Hartshorne.Algebras
open scoped Classical
namespace SharpPeriods.Variation

variable {κ : Type} [Fintype κ]

theorem cancel_system (w x : κ → ℂ) (a : κ → κ → ℂ) (s : ℂ) :
    ∑ j,(w j * (s * ∑ b,a j b * x b) + s * (-(∑ b,w b * a b j) * x j)) = 0 := by
  have h : ∑ j,w j * (s * ∑ b,a j b * x b) = ∑ j,s * ((∑ b,w b * a b j) * x j) := by
    simp only [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [Finset.sum_add_distrib,neg_mul,mul_neg,Finset.sum_neg_distrib,h,add_neg_cancel]

variable {K : Type} [CommRing K] [Algebra ℂ K] {m n k : ℕ} {A : Covering m K}
    {ι : Type} {d : ι → Derivation ℂ K K}
    {F : ∀ i, Vector (d i) A} {M : ι → κ → κ → K} {z : κ → A.cochains.Cohomology k}
    (P : LiftsSystem F M z) (i : ι) (t : K) (p : (shape m).Node)

abbrev integrand := weighted (absolute A) P.y
abbrev polys (A : Covering m K) (κ : Type) := extended (absolute A) κ

theorem zero_closed (S : Sample ℂ ((polys A κ).ring p) ℂ 0) (h : S.Along ((polys A κ).ideal p)) :
    S.evaluate h ((polys A κ).cochains.D (integrand P) 0 p) = 0 := by
  rw [weighted_read]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [vanish _ (relative_zero P j),Section.exterior,map_zero,mul_zero,add_zero]

variable (S : Sample ℂ ((polys A κ).ring p) ℂ (n+1)) (hs : S.Along ((polys A κ).ideal p))

def evolution (d : Derivation ℂ K K) (c : K) (N : κ → κ → K) :=
  let R := restrictSample (absolute A) p S
  Follows (d:=d) c p R ∧ ∀ j,
    S.tangent (MvPolynomial.X j) =
      -(∑ b,S.point (MvPolynomial.X b) * R.point (coefficient A (N b j) p)) • R.tangent (coefficient A c p)

theorem closed (h : evolution p S (d i) t (M i)) :
    S.evaluate hs ((polys A κ).cochains.D (integrand P) (n+1) p) = 0 := by
  let R := restrictSample (absolute A) p S
  have hr := restrictAlong (absolute A) p S hs
  let w (j) := S.point (MvPolynomial.X j)
  let a (j b) := R.point (coefficient A (M i j b) p)
  let x (j) := R.evaluate hr (insertCell A t p n (P.y j n p))
  have he j : S.tangent (MvPolynomial.X j) = -(∑ b,w b * a b j) • S.tangent (MvPolynomial.C (coefficient A t p)) := h.2 j
  rw [weighted_read]
  refine Eq.trans ?_ (cancel_system w x a (twist ℂ p))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evaluate P i j t p R hr h.1,weight_exterior _ _ _ _ _ _ _ _ (he j)]
  rfl

end SharpPeriods.Variation
