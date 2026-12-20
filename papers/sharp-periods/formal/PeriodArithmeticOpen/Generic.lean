module

public import Mathlib.AlgebraicGeometry.Noetherian
public import PeriodArithmeticOpen.Transfer

@[expose] public section

/-!
# Global nilpotence from charts around the generic points
-/

namespace SharpPeriods.ArithmeticOpen

open Set Function Filter Arithmetic

set_option autoImplicit false

noncomputable section

/-!
## Dense opens contain every generic center
-/

section oDense

open AlgebraicBundle AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
open TopologicalSpace

theorem dense_generic {A : Type} [TopologicalSpace A] [T0Space A] [QuasiSober A] [NoetherianSpace A]
    {x : A} (hx : ∀ {y}, y ⤳ x → y = x) {S : Set A} (ho : IsOpen S) (hd : Dense S) : x ∈ S := by
  let T := genericPoints A ∩ S
  have ht : T.Finite := (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).inter_of_left _
  have h : S ⊆ ⋃ y ∈ T, closure {y} := by
    intro z hz
    let Z := (⟨irreducibleComponent z,irreducibleComponent_mem_irreducibleComponents z⟩ : irreducibleComponents A)
    let y := genericPoints.ofComponent Z
    have he : closure {y.val} = Z.val := genericPoints.isGenericPoint_ofComponent Z
    have hh : z ∈ closure {y.val} := he.symm ▸ mem_irreducibleComponent
    exact mem_iUnion₂.mpr ⟨y.val,⟨y.prop,(specializes_iff_mem_closure.mpr hh).mem_open ho hz⟩,hh⟩
  obtain ⟨y,hy,hY⟩ := mem_iUnion₂.mp (closure_minimal h (ht.isClosed_biUnion (fun _ _ => isClosed_closure)) (hd x))
  exact (hx (specializes_iff_mem_closure.mpr hY)) ▸ hy.2

theorem dense_local {A : Type} [TopologicalSpace A] [T0Space A] [QuasiSober A]
    {x : A} (hx : ∀ {y}, y ⤳ x → y = x) {S : Set A} (ho : IsOpen S) (hd : Dense S)
    {V : Set A} (hv : IsOpen V) (hi : x ∈ V) [NoetherianSpace V] : x ∈ S := by
  have : QuasiSober V := hv.isOpenEmbedding_subtypeVal.quasiSober
  let u : V := ⟨x,hi⟩
  have hh {v : V} (h : v ⤳ u) : v = u := Subtype.ext (hx (h.map continuous_subtype_val))
  exact dense_generic (S := Subtype.val ⁻¹' S) (x := u) hh (ho.preimage continuous_subtype_val)
    (hd.preimage hv.isOpenMap_subtype_val)

variable [Smooth X.hom] {K : Type} [Field K] [Algebra ℂ K]
    (p : FieldPoint X K) (hp : p.Generic)

include hp in
theorem generic_mem (U : X.left.Opens) (hU : Dense (U : Set X.left)) : p.center ∈ U := by
  obtain ⟨V,hv,_⟩ := Op.neighborhood ⊤ p.center (by trivial)
  have : IsNoetherianRing (Op.ring V) := Algebra.FiniteType.isNoetherianRing ℂ (Op.ring V)
  have : NoetherianSpace (V.val : Set X.left) := noetherianSpace_of_isAffineOpen V.val V.prop
  exact dense_local hp.center U.isOpen hU V.val.isOpen hv

end oDense

/-!
## Global nilpotence from charts around the generic points
-/

section oGeneric

open AlgebraicBundle AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
variable [AlgebraicGeometry.Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
open Horizontal.Principal
variable (F : Connection M)

def Here (x : X.left) :=
  ∃ C : Chart M, x ∈ C.U.val ∧ Nonempty (IntegralModels.Model (IntegralModels.row C.d (C.matrix F)))

def Generically := ∀ (K : Type) [Field K] [Algebra ℂ K] (p : FieldPoint X K), p.Generic → Here F p.center

variable {K : Type} [Field K] [Algebra ℂ K] (p : FieldPoint X K) {n d : ℕ}
    [Algebra (FunctionField n) K] (E : Descent.Basis (FunctionField n) K d)
    (D : SharpPeriods.Lattice.Calculus K (Fin n)) (he : Descent.Extends D ordinary)
    (hs : FieldPoint.ComplexLinear D) (hc : Spread.Commuting D)

include E he in
theorem Here.field (h : Here F p.center) : Mixed.Global (p.partials F D hs hc) := by
  obtain ⟨C,hx,⟨Q⟩⟩ := h
  let B := p.partials F D hs hc
  let v := (p.basis C hx).equivFun
  let f := p.onRing C.U hx
  have hm := maps (C.matrix F) D (B.matrix v) f C.coordinates hs (p.partials_matrix F D hs hc C hx)
  exact ⟨_,v,arithmetic (IntegralModels.row C.d _) D _ _ E he B v Q hm⟩

theorem global (h : Generically F) : WeylKatz.Bundle.Global F := by
  intro C s
  let T := C.generic s
  have hh := h _ (C.origin s) (C.function_field s)
  exact Here.field F (C.origin s) T.frame T.D T.extension_rule _ _ hh

theorem everywhere (h : WeylKatz.Bundle.Global F) (x : X.left) : Here F x := by
  obtain ⟨C,hx,_⟩ := shrink M ⊤ x (by trivial)
  obtain ⟨Q,_⟩ := IntegralModels.chart C F h finite_empty
  exact ⟨C,hx,⟨Q⟩⟩

theorem dense (U : X.left.Opens) (hU : Dense (U : Set X.left)) (h : ∀ x ∈ U, Here F x) :
    WeylKatz.Bundle.Global F :=
  global F (fun _ _ _ p hp => h p.center (generic_mem p hp U hU))

theorem iff_generic : WeylKatz.Bundle.Global F ↔ Generically F :=
  ⟨fun h _ _ _ p _ => everywhere F h p.center,global F⟩

end oGeneric

end
end SharpPeriods.ArithmeticOpen
