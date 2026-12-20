module

public import PeriodAlgebraicBundleBase.Change

@[expose] public section

/-! # Cartesian base change in the ordinary topology -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleBase

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleSheet
open scoped AffineRings
namespace Morphism
variable {p : K →ₐ[ℂ] L} {S : Rings K G} {U : Rings L G}
    (v : Morphism p S U) {q : L →ₐ[ℂ] M} {W : Rings M G} (w : Morphism q U W)
abbrev point (i) := pre (v.map i)
theorem projection (i x) : S.projection i (v.point i x) = pre p (U.projection i x) := by
  ext b; exact congrArg x (v.base i b)
theorem arrow (i j e x) : S.pointMap i j e (v.point j x) = v.point i (U.pointMap i j e x) := by
  ext b; exact congrArg x (v.square i j e b)
def points : U.space.Morphism S.space where
  map := v.point
  comm i j e := ContinuousMap.ext (fun x => (v.arrow i j e x).symm)

structure Cartesian : Prop where
  unique : ∀ i x y,U.projection i x = U.projection i y → v.point i x = v.point i y → x=y
  joins : ∀ (i : G.Node) {P : Type} [TopologicalSpace P] (y : C(P,Pt L)) (z : C(P,Pt (S.R i))),
    (∀ t,S.projection i (z t) = pre p (y t)) →
    ∃ f : C(P,Pt (U.R i)),(∀ t,U.projection i (f t) = y t) ∧ ∀ t,v.point i (f t) = z t

variable {v w} (h : v.Cartesian) (b : w.Cartesian)
include h b in
theorem Cartesian.comp : (v.comp w).Cartesian where
  unique i x y g e := b.unique _ _ _ g (h.unique _ _ _ (by rw [w.projection,g,w.projection]) e)
  joins i _ _ y z e := by
    obtain ⟨f,hf,gf⟩ := h.joins i ((pre q).comp y) z e
    obtain ⟨t,ht,gt⟩ := b.joins i y f hf
    exact ⟨t,ht,fun a => (congrArg (v.point i) (gt a)).trans (gf a)⟩
end Morphism

open scoped TensorProduct
open Algebra.TensorProduct
section Tensor
variable (L) [Algebra K L] [IsScalarTower ℂ K L] (S : Rings K G)
    (i : G.Node) (x : Pt L) (y : Pt (S.R i)) (e : S.projection i y = pre (IsScalarTower.toAlgHom ℂ K L) x)

def join : Pt (entry L S i) := by
  let : Algebra K ℂ := (S.projection i y).toRingHom.toAlgebra
  have : IsScalarTower ℂ K ℂ := .of_algebraMap_eq fun a => ((S.projection i y).commutes a).symm
  let u : L →ₐ[K] ℂ := ⟨x.toRingHom,fun b => (DFunLike.congr_fun e b).symm⟩
  let w : S.R i →ₐ[K] ℂ := ⟨y.toRingHom,fun _ => rfl⟩
  exact (Algebra.TensorProduct.lift u w (fun _ _ => Commute.all _ _)).restrictScalars ℂ

theorem joined (a b) : join L S i x y e (a ⊗ₜ[K] b) = x a * y b := by
  let : Algebra K ℂ := (S.projection i y).toRingHom.toAlgebra
  let u : L →ₐ[K] ℂ := ⟨x.toRingHom,fun b => (DFunLike.congr_fun e b).symm⟩
  let w : S.R i →ₐ[K] ℂ := ⟨y.toRingHom,fun _ => rfl⟩
  exact Algebra.TensorProduct.lift_tmul u w (fun _ _ => Commute.all _ _) a b

theorem value (f : Pt (entry L S i)) (a b) :
    f (a ⊗ₜ[K] b) = (tensor L S).projection i f a * (incl L S).point i f b := by
  change f (a ⊗ₜ[K] b) = f (a ⊗ₜ[K] 1) * f (1 ⊗ₜ[K] b)
  rw [← map_mul,tmul_mul_tmul,mul_one,one_mul]

theorem cartesian : (incl L S).Cartesian where
  unique j a b ha hb := by
    apply AlgHom.ext;intro u
    induction u using TensorProduct.inductionOn with
    | tmul c t => rw [value,value,ha,hb]
    | add u w hu hw => rw [map_add,map_add,hu,hw]
  joins j _ _ a b g := by
    let f := fun t => join L S j (a t) (b t) (g t)
    have hf : Continuous f := by
      refine (AffineRings.continuous_iff f).mpr fun u => ?_
      induction u using TensorProduct.inductionOn with
      | tmul c t =>
        simp only [f,joined]
        exact ((AffineRings.continuous_eval c).comp a.continuous).mul ((AffineRings.continuous_eval t).comp b.continuous)
      | add u w hu hw => simp only [map_add];exact hu.add hw
    refine ⟨⟨f,hf⟩,fun t => ?_,fun t => ?_⟩
    · apply AlgHom.ext;intro c
      change join L S j (a t) (b t) (g t) (c ⊗ₜ[K] 1) = _
      rw [joined,map_one,mul_one]
    apply AlgHom.ext;intro c
    change join L S j (a t) (b t) (g t) (1 ⊗ₜ[K] c) = _
    rw [joined,map_one,one_mul]
end Tensor

end SharpPeriods.AlgebraicBundleBase


end

/-! ## Canonical identifications of fiber homology -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleBase

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleSheet
open scoped AffineRings
variable {A B : Diagram.System G} (p : A.Morphism B)
def Invertible := ∀ i,∃ g : C(B.X i,A.X i),LeftInverse g (p.map i) ∧ RightInverse g (p.map i)
variable {p}
theorem Invertible.betti (e : Invertible p) (k) : Bijective (p.betti k) := by
  choose q hq gq using e
  have hi : p.Injective := fun i => (hq i).injective
  have hs : Surjective p.lift := by
    intro v;refine ⟨fun n i => Cycles.Chains.mapping (q i) n (v n i),?_⟩
    funext n i
    change Cycles.Chains.mapping (p.map i) n (Cycles.Chains.mapping (q i) n (v n i)) = _
    rw [← Cycles.Chains.mapping_comp,show (p.map i).comp (q i) = ContinuousMap.id _ from ContinuousMap.ext (gq i),
      Cycles.Chains.mapping_id]
  constructor
  · apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun x hx => ?_
    obtain ⟨v,rfl⟩ := Evaluation.onto A k x
    obtain ⟨w,hw,he⟩ := (B.class_zero k).mp (show B.classOf k (p.cycles k v) = 0 from hx)
    obtain ⟨t,rfl⟩ := hs w
    exact (A.class_zero k).mpr ⟨t,p.grade_of hi hw,p.injective hi ((p.differential t).trans he)⟩
  intro x;obtain ⟨v,rfl⟩ := Evaluation.onto B k x
  obtain ⟨t,ht⟩ := hs v.val
  exact ⟨A.classOf k ⟨t,p.cycle_of hi (ht.symm ▸ v.prop)⟩,congrArg (B.classOf k) (Subtype.ext ht)⟩

namespace Morphism
variable {u : K →ₐ[ℂ] L} {S : Rings K G} {U : Rings L G} (v : Morphism u S U) (y : Pt L)
abbrev fiber : (U.bundle.fiber y).Morphism (S.bundle.fiber (pre u y)) where
  map i := ⟨fun x => ⟨v.point i x.val,(v.projection i _).trans (congrArg (pre u) x.prop)⟩,
    ((v.point i).continuous.comp continuous_subtype_val).subtype_mk _⟩
  comm i j e := ContinuousMap.ext fun _ => Subtype.ext (v.arrow i j e _).symm
variable {v}
theorem Cartesian.fiber (h : v.Cartesian) : Invertible (v.fiber y) := by
  intro i
  let Z := (S.bundle.fiber (pre u y)).X i
  let g : C(Z,Pt (S.R i)) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨f,hf,ef⟩ := h.joins i (ContinuousMap.const Z y) g fun a => a.prop
  let q : C(Z,(U.bundle.fiber y).X i) := ⟨fun t => ⟨f t,hf t⟩,f.continuous.subtype_mk _⟩
  refine ⟨q,fun x => Subtype.ext ?_,fun t => Subtype.ext (ef t)⟩
  exact h.unique _ _ _ ((hf _).trans x.prop.symm) (ef _)
end Morphism

end SharpPeriods.AlgebraicBundleBase


end

/-! ## Placement of all points in the specialized fiber -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleBase

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleSheet
open scoped AffineRings
namespace Morphism
variable {u : Pt K} {S : Rings K G} {U : Rings ℂ G} (v : Morphism u S U)
theorem scalar (i x) : U.projection i x = AlgHom.id ℂ ℂ := by ext
abbrev place : U.space.Morphism (S.bundle.fiber u) where
  map i := ⟨fun x => ⟨v.point i x,(v.projection i _).trans (congrArg (pre u) (scalar i x))⟩,
    (v.point i).continuous.subtype_mk _⟩
  comm i j e := ContinuousMap.ext fun _ => Subtype.ext (v.arrow i j e _).symm
variable {v}
theorem Cartesian.place (h : v.Cartesian) : Invertible v.place := by
  intro i
  let Z := (S.bundle.fiber u).X i
  let g : C(Z,Pt (S.R i)) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨f,hf,ef⟩ := h.joins i (ContinuousMap.const Z (AlgHom.id ℂ ℂ)) g fun a => a.prop
  refine ⟨f,fun x => ?_,fun t => Subtype.ext (ef t)⟩
  exact h.unique _ _ _ ((hf _).trans (scalar i x).symm) (ef _)
end Morphism

end SharpPeriods.AlgebraicBundleBase
