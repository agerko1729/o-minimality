module

public import PeriodVariation.Axes

@[expose] public section

/-! # Uniqueness of any existing solutions without a curvature hypothesis -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant.Equation


open Horizontal Matrix Exponential

variable {n r : ℕ} {U : Set (Space n)} {A : Fin n → Space n → Mat r}
  {X Y : Space n → Vector r} (ho : IsOpen U) (hs : ∀ i, Stable i U)
  (hA : ∀ i, HolMat (A i) U)

include ho hs hA in
theorem single_axis (i : Fin n) (x : Space n) (hx : x ∈ U) :
    ∃ R : Mat r, IsUnit R ∧ ∀ Y, Horizontal.Section U A Y → Y x = R *ᵥ Y (ray i x 0) := by
  have hd : HolMat (dual A i) U := fun a b x hx => (hA i b a x hx).neg
  obtain ⟨F,hF⟩ := axis_exists ho (hs i) (hA i)
  obtain ⟨G,hG⟩ := axis_exists ho (hs i) hd
  refine ⟨F x,?_,fun Y hY => ?_⟩
  · exact isUnit_iff_exists_inv'.mpr ⟨(G x)ᵀ,axis_inverse (hs i) hF hG hx⟩
  let V := fun y => Y (ray i y 0)
  let Z := fun y => F y *ᵥ V y
  have hv : HolVec V U := hY.1.reset (hs i)
  have hz : HolVec Z U := hF.1.act hv
  have he : Horizontal.Equation U i (A i) Z := by
    intro y hy
    rw [show Z = _ from rfl,dv_act hF.1 hv hy,hF.2.1 y hy,dv_reset hY.1 (hs i) hy,
      mulVec_zero,add_zero,← mulVec_mulVec]
  apply (hY.2 i).unique he (hs i) (hA i) hY.1 hz hx
  simp only [Z,V,hF.2.2 x hx,ray_ray,zero_mul,one_mulVec]

include ho hs hA in
theorem transfer (x : Space n) (hx : x ∈ U) :
    ∃ R : Mat r, IsUnit R ∧ ∀ Y, Horizontal.Section U A Y → Y x = R *ᵥ Y 0 := by
  let P (x : Space n) := ∃ R : Mat r, IsUnit R ∧ ∀ Y, Horizontal.Section U A Y → Y x = R *ᵥ Y 0
  refine origin_induction (P:=P) hs ⟨1,isUnit_one,fun _ _ => (one_mulVec _).symm⟩ ?_ x hx
  intro y hy i ⟨T,hT,he⟩
  obtain ⟨R,hR,he'⟩ := single_axis ho hs hA i y hy
  exact ⟨R*T,hR.mul hT,fun Y hY => by rw [he' Y hY,he Y hY,mulVec_mulVec]⟩

include ho hs hA in
theorem unique (hX : Horizontal.Section U A X) (hY : Horizontal.Section U A Y) {x : Space n} (hx : x ∈ U)
    (he : X x = Y x) : EqOn X Y U := by
  obtain ⟨R,hR,hh⟩ := transfer ho hs hA x hx
  rw [hh _ hX,hh _ hY] at he
  have he' := Matrix.mulVec_injective_iff_isUnit.mpr hR he
  intro y hy
  obtain ⟨T,_,ht⟩ := transfer ho hs hA y hy
  rw [ht _ hX,ht _ hY,he']


end SharpPeriods.Variation.Covariant.Equation
