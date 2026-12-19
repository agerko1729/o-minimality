module

public import PeriodCovariant.Module
public import PeriodCovariant.Relations
public import PeriodBetti.Comparison

@[expose] public section

/-! # Solutions of a single equation with an arbitrary value on a fiber -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant.Equation


open Matrix Horizontal Exponential
variable {n r : ℕ} {U : Set (SharpLN.LN.Space n)} {i : Fin n}
    {A : SharpLN.LN.Space n → Mat r} {F : SharpLN.LN.Space n → Mat r} (hF : Axis i A U F)
    (ho : IsOpen U) (hs : Stable i U) (hA : HolMat A U)
    {Y : SharpLN.LN.Space n → Horizontal.Vector r} {x : SharpLN.LN.Space n}

include hF in
theorem applied (v : Horizontal.Vector r) : HolVec (fun x => F x *ᵥ v) U ∧
    Horizontal.Equation U i A (fun x => F x *ᵥ v) := by
  have hv : HolVec (fun _ => v) U := fun _ _ _ => analyticAt_const
  refine ⟨hF.1.act hv,fun x hx => ?_⟩
  have dv_const : dv i (fun _ => v) x = 0 := by funext z; simp [dv,Horizontal.direction]
  rw [dv_act hF.1 hv hx,hF.2.1 x hx,dv_const,mulVec_zero,add_zero,mulVec_mulVec]

include hF ho hs hA in
theorem unit (hx : x ∈ U) : IsUnit (F x) := by
  have hd : HolMat (fun y => -(A y)ᵀ) U := fun a b x hx => (hA b a x hx).neg
  obtain ⟨G,hG⟩ := axis_exists ho hs hd
  exact isUnit_iff_exists_inv'.mpr ⟨(G x)ᵀ,axis_inverse hs hF hG hx⟩

include hF hs hA in
theorem represents (hY : HolVec Y U) (hy : Horizontal.Equation U i A Y) (hx : x ∈ U) :
    Y x = F x *ᵥ Y (ray i x 0) := by
  obtain ⟨hv,he⟩ := applied hF (Y (ray i x 0))
  exact hy.unique he hs hA hY hv hx (by rw [hF.2.2 x hx,one_mulVec])

include ho hs hA in
theorem zero_iff (hY : HolVec Y U) (hy : Horizontal.Equation U i A Y) (hx : x ∈ U) :
    Y x = 0 ↔ Y (ray i x 0) = 0 := by
  obtain ⟨F,hF⟩ := axis_exists ho hs hA
  have he := Matrix.mulVec_injective_iff_isUnit.mpr (unit hF ho hs hA hx)
  rw [represents hF hs hA hY hy hx]
  nth_rw 1 [← Matrix.mulVec_zero (F x)]
  exact he.eq_iff


end SharpPeriods.Variation.Covariant.Equation


end

/-! ## One-coordinate transport preserves the evaluated algebraic dual -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant.Generating

open Concrete Schemes
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  {s : Concrete.base K} {W : Set (Concrete.base K)} (N : Neighborhood s W)
variable {M : Type} [AddCommGroup M] [Module K M]
    (D : Derivation ℂ K K → M → M)

variable (T : Generating K M)

open Matrix Horizontal
variable (hd : Leibniz D) (i : Fin N.n) (x y : ↥N.region)
    (hr : (N.index x).val = ray i (N.index y).val 0)

include hd hr in
theorem preserve (Y : SharpLN.LN.Space N.n → Horizontal.Vector T.r)
    (hY : HolVec Y N.patch.domain) (h : Horizontal.Equation N.patch.domain i (matrix N D T i) Y) :
    T.Valid y.val (Y (N.index y).val) ↔ T.Valid x.val (Y (N.index x).val) := by
  obtain ⟨R⟩ := generating (K:=K) (M:=T.relations)
  rw [T.criterion_value N R Y x,T.criterion_value N R Y y,hr]
  have ha : HolVec (T.relationsValue N R Y) N.patch.domain :=
    fun j => T.analytic_response N hY (R.z j).val
  exact Equation.zero_iff N.patch.isOpen (N.patch.stable i) (holomorphic N (T.induced D hd) R i)
    ha (T.relation_equation N D hd R Y i hY h) (N.index y).property

/-- Invertible transition on generator coordinates, identifying
the actual dual spaces and all horizontal sections. -/
def Transition (x y : Concrete.base K) (H : Paths.Automorphism T.r) :=
  (∀ v, T.Valid y (H v) ↔ T.Valid x v) ∧
  ∀ G, Solves N D G → H (eval T x (G x)) = eval T y (G y)

include hd hr in
theorem transition_axis : ∃ H, T.Transition N D x.val y.val H := by
  obtain ⟨F,hF⟩ := axis_exists N.patch.isOpen (N.patch.stable i) (holomorphic N D T i)
  let H := Paths.asOperator (F (N.index y).val)
    (Equation.unit hF N.patch.isOpen (N.patch.stable i) (holomorphic N D T i) (N.index y).property)
  refine ⟨H,fun v => ?_,fun G hG => ?_⟩
  · obtain ⟨ha,he⟩ := Equation.applied hF v
    have hh := T.preserve N D hd i x y hr _ ha he
    change T.Valid y.val (H v) ↔ T.Valid x.val (F (N.index x).val *ᵥ v) at hh
    rwa [hr,hF.2.2 _ (N.index y).property,one_mulVec] at hh
  obtain ⟨V,hV,hv⟩ := representation N D T G hG
  rw [← hv x,← hv y,hr]
  exact (Equation.represents hF (N.patch.stable i) (holomorphic N D T i)
    hV.1 (hV.2 i) (N.index y).property).symm


end SharpPeriods.Variation.Covariant.Generating


end

/-! ## Transport on the actual duals of a finite module -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant.Generating

open Concrete Schemes
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  {s : Concrete.base K} {W : Set (Concrete.base K)} (N : Neighborhood s W)
variable {M : Type} [AddCommGroup M] [Module K M]
    (D : Derivation ℂ K K → M → M)

variable (T : Generating K M)

variable {x y z : Concrete.base K} {H J : Paths.Automorphism T.r}

omit [Algebra.FiniteType ℂ K] in
theorem transition_refl (x : Concrete.base K) : T.Transition N D x x (LinearEquiv.refl _ _) :=
  ⟨fun _ => Iff.rfl,fun _ _ => rfl⟩

omit [Algebra.FiniteType ℂ K] in
theorem transition_reverse (h : T.Transition N D x y H) : T.Transition N D y x H.symm :=
  ⟨fun v => by rw [← h.1,LinearEquiv.apply_symm_apply],
    fun G hG => by rw [← h.2 G hG,LinearEquiv.symm_apply_apply]⟩

omit [Algebra.FiniteType ℂ K] in
theorem transition_compose (h : T.Transition N D x y H) (h' : T.Transition N D y z J) :
    T.Transition N D x z (H.trans J) :=
  ⟨fun v => (h'.1 _).trans (h.1 v),fun G hG => (congrArg J (h.2 G hG)).trans (h'.2 G hG)⟩

theorem transition_center (hd : Leibniz D) (y : ↥N.region) : ∃ H, T.Transition N D s y.val H := by
  let P (x : SharpLN.LN.Space N.n) := ∀ y : N.region, (N.index y).val = x → ∃ H,T.Transition N D s y.val H
  have h₀ : P 0 := by
    intro y hy
    have he : y = ⟨s,N.mem⟩ := N.index.injective (Subtype.ext (hy.trans N.origin.symm))
    rw [he]
    exact ⟨_,T.transition_refl N D s⟩
  apply Horizontal.origin_induction (P:=P) N.patch.stable h₀ _ _ (N.index y).property y rfl
  intro v hv i ih y hy
  let z := N.index.symm ⟨Horizontal.ray i v 0,(N.patch.stable i).zero hv⟩
  have hz : (N.index z).val = Horizontal.ray i v 0 :=
    congrArg Subtype.val (N.index.apply_symm_apply _)
  obtain ⟨H,hH⟩ := ih z hz
  obtain ⟨J,hJ⟩ := T.transition_axis N D hd i z y (hy ▸ hz)
  exact ⟨H.trans J,T.transition_compose N D hH hJ⟩

theorem transition (hd : Leibniz D) (hx : x ∈ N.region) (hy : y ∈ N.region) :
    ∃ H, T.Transition N D x y H := by
  obtain ⟨H,hH⟩ := T.transition_center N D hd ⟨x,hx⟩
  obtain ⟨J,hJ⟩ := T.transition_center N D hd ⟨y,hy⟩
  exact ⟨H.symm.trans J,T.transition_compose N D (T.transition_reverse N D hH) hJ⟩


end SharpPeriods.Variation.Covariant.Generating


end

/-! ## Linear equivalence of the dual spaces without a basis -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant.Generating

open Concrete Schemes
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  {s : Concrete.base K} {W : Set (Concrete.base K)} (N : Neighborhood s W)
variable {M : Type} [AddCommGroup M] [Module K M]
    (D : Derivation ℂ K K → M → M)

variable (T : Generating K M)

variable {x y : Concrete.base K} {H : Paths.Automorphism T.r} (h : T.Transition N D x y H)

def forward (v : Dual K M x) :=
  T.interpret y (H (eval T x v)) ((h.1 _).mpr (T.valid _ v))

omit [Algebra.FiniteType ℂ K] in
theorem forward_eq (v : Dual K M x) :
    T.reading y (T.forward N D h v) = H (T.reading x v) := T.eval_interpret y _ ((h.1 _).mpr (T.valid _ v))

def equivalence : Dual K M x ≃ₗ[ℂ] Dual K M y where
  toFun := T.forward N D h
  invFun := T.forward N D (T.transition_reverse N D h)
  left_inv v := by
    apply (show Injective (T.reading x) from faithful T x)
    rw [forward_eq,forward_eq,LinearEquiv.symm_apply_apply]
  right_inv v := by
    apply (show Injective (T.reading y) from faithful T y)
    rw [forward_eq,forward_eq,LinearEquiv.apply_symm_apply]
  map_add' a b := by
    apply (show Injective (T.reading y) from faithful T y)
    simp only [forward_eq,map_add]
  map_smul' a b := by
    apply (show Injective (T.reading y) from faithful T y)
    simp only [forward_eq,map_smul,RingHom.id_apply]

omit [Algebra.FiniteType ℂ K] in
theorem equivalence_eq (F : Family K M) (hF : Solves N D F) :
    T.equivalence N D h (F x) = F y := by
  apply faithful T y
  exact (T.forward_eq N D h (F x)).trans (h.2 F hF)

end SharpPeriods.Variation.Covariant.Generating

namespace SharpPeriods.Variation.Covariant

open Concrete Schemes
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  {s : Concrete.base K} {W : Set (Concrete.base K)} (N : Neighborhood s W)
variable {M : Type} [AddCommGroup M] [Module K M]
    (D : Derivation ℂ K K → M → M)


/-- At any two points of a smooth coordinate neighborhood,
an invertible map on the actual dual fibers simultaneously
transports all existing flat dual sections. -/
theorem duality [Module.Finite K M] (hd : Leibniz D)
    {x y : Concrete.base K} (hx : x ∈ N.region) (hy : y ∈ N.region) :
    ∃ L : Dual K M x ≃ₗ[ℂ] Dual K M y, ∀ F, Solves N D F → L (F x) = F y := by
  obtain ⟨T⟩ := generating (K:=K) (M:=M)
  obtain ⟨H,hH⟩ := T.transition N D hd hx hy
  exact ⟨T.equivalence N D hH,T.equivalence_eq N D hH⟩


end SharpPeriods.Variation.Covariant
