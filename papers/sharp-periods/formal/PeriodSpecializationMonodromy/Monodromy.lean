module

public import PeriodSpecializationMonodromy.Operators

@[expose] public section

/-!
# Compatibility of the induced Hodge, weight and monodromy steps
-/

namespace SharpPeriods.SpecializationMonodromy

open Set Function SpecializationRelative SpecializationPiece SpecializationFlags

set_option autoImplicit false

noncomputable section

/-!
## Relative monodromy of the algebraic nearby and vanishing grades
-/

section morel

open scoped AlgebraicGeometry
open CategoryTheory AlgebraicGeometry AlgebraicBundle HodgeBundles GeometricPeriods
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {E : Image P}
    {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered E.F depth) (t : Hodge.Decomposition.Graded E.identify B)
    {U : Op S} {g : Op.ring U} (A : KM (E.F.affine U) g) (a : ℚ)
variable (c : Fin l → ℤ)
include t

theorem relative (h : Monotone c) : RelativeMonodromy.Relative (N A a) (W B A a) c (M B A a c) :=
  RelativeMonodromy.exists_relative _ _ _ (nilpotent A a (SpecializationSheaf.uniform A))
    (residue_weight B t A a) (first B t A a) (last B t A a) (increasing B A a) h (splits B t A a)

theorem unique (h : Monotone c) (G) (hr : RelativeMonodromy.Relative (N A a) (W B A a) c G) : G=M B A a c :=
  RelativeMonodromy.unique hr (relative B t A a c h) (first B t A a) (last B t A a) h

theorem horizontal (k : ℤ) : invariant (connection A a) (M B A a c k) :=
  fun d => RelativeMonodromy.equivariant c _ (fun v => (N_horizontal A a d v).symm)
    (fun i => field_weight B t A a i d) k

theorem x (k : ℤ) : MapsTo (X A a) (M B A a c k) (M B A (a+1) c k) :=
  RelativeMonodromy.equivariant c (X A a).toAddMonoidHom (XN A a) (weight_X B t A a) k

theorem d (k : ℤ) : MapsTo (D A a) (M B A (a+1) c k) (M B A a c k) :=
  RelativeMonodromy.equivariant c (D A a).toAddMonoidHom (DN A a) (weight_D B t A a) k

end morel

/-!
## Compatibility of the induced Hodge, weight and monodromy steps
-/

section mopro

open scoped AlgebraicGeometry
open CategoryTheory AlgebraicGeometry AlgebraicBundle HodgeBundles GeometricPeriods
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {E : Image P}
    {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered E.F depth) (t : Hodge.Decomposition.Graded E.identify B)
    {U : Op S} {g : Op.ring U} (A : KM (E.F.affine U) g) (a : ℚ)
include t

theorem projects_weight (i : Fin (l+1)) : ∃ q : Module.End (Op.ring U) (Piece A a),
    SpecializationFlags.Projects q (W B A a i) ∧
    (∀ v,N A a (q v)=q (N A a v)) ∧
    (∀ j,MapsTo q (W B A a j) (W B A a j)) ∧
    (∀ p,MapsTo q (H B A a p) (H B A a p)) ∧
    (∀ c k,MapsTo q (M B A a c k) (M B A a c k)) := by
  have _ := SpecializationSheaf.finite E.M U
  obtain ⟨s,hs,hw,hp,_⟩ := split B t U i
  let h := SpecializationPiece.preserves A A a s
  let q := h.map
  have hi : ∀ v,N A a (q v)=q (N A a v) := fun v => LinearMap.congr_fun (n_natural A A a s) v
  have he : ∀ j,MapsTo q (W B A a j) (W B A a j) := fun j => h.into (hw j)
  exact ⟨q,projects A a h hs,hi,he,fun p => h.into (hp p),
    fun c k => RelativeMonodromy.equivariant c q.toAddMonoidHom hi he k⟩

theorem compatible (i : Fin (l+1)) (p : ℤ) (c : Fin l → ℤ) (k : ℤ) :
    SpecializationFlags.Compatible (W B A a i) (H B A a p) (M B A a c k) := by
  obtain ⟨q,h,_,_,hh,he⟩ := projects_weight B t A a i
  exact h.compatible (hh p) (he c k)

end mopro

end
end SharpPeriods.SpecializationMonodromy
