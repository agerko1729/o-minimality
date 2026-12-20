module

public import PeriodCompactHodge.Mixed

@[expose] public section

/-!
# Horizontal projection onto the absolute cohomology of the fixed space
-/

noncomputable section

namespace SharpPeriods.CompactHodge

open Set Function Filter CategoryTheory AlgebraicGeometry PureCup
open Schemes (Space Point along affine)
open DeligneTerms (Pure)
open DeligneCech (points)
open DeligneRational (dual)
open DeligneMarked (Mark mixed)
open DelignePureAbsolute (absolute)
open RelativePotential (Gives)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable (X : Space) [Pure X] {U : Mark X} (t : U.Finite)


open GeometricPeriods (Pair)
open CompactRows (first)
open CompactMotion (Marking)
open DeligneStrata (Structure)
attribute [local instance] hausdorff
variable {X} {S : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}
  (L : Marking P.space (points X) n)

variable (h : Isomorphism L) (x : Point S)
abbrev projection := (strip X (U:=L.marked x)).comp (fiber L h x).symm.toLinearMap

theorem maps : (family L h x).Maps (absolute X 1) (projection L h x) :=
  DeligneTransport.comp (original L x) (DeligneTransport.identifies _ _ _) (DeligneProfiles.maps X (L.finite x) 1)

theorem onto : Surjective (projection L h x) := (CompactMotion.onto (L.finite x)).comp (fiber L h x).symm.surjective

theorem kernel : (family L h x).W 0=(projection L h x).ker := by
  rw [←(steps L h x _ (intrinsic L h) 0).2,(weights X (L.finite x)).1,projection,
    LinearMap.ker_comp,Submodule.comap_equiv_eq_map_symm,LinearEquiv.symm_symm]

theorem kills (p : Fin n → ℂ) : projection L h x (L.shift x p)=0 :=
  (kernel L h x).le ((two L h x).1.ge ⟨p,rfl⟩)

theorem image_period {a : V (points X) 1} {f : Raw (points X) 1} (t : Reads f a) :
    projection L h x (L.period x f t.closed)=a := by
  let q := CompactMotion.points (L.finite x) t.closed
  change strip X ((fiber L h x).symm (fiber L h x (CompactMotion.cls q)))=a
  rw [LinearEquiv.symm_apply_apply]
  exact RelativePotential.RepresentsForm.unique (CompactMotion.reads q).absolute t

variable {x} {y : Point S} (γ : Path x y)

theorem travels (v : MixedComparison.V (first P) x) :
    projection L h y (CompactRows.Move (first P) γ v)=projection L h x v := by
  obtain ⟨f,t⟩ := PureCup.exists_rep (projection L h x v)
  let m := L.period x f t.closed
  have k : v-m∈(projection L h x).ker := by
    change projection L h x (v-m)=0
    rw [map_sub,show projection L h x m=_ from image_period L h x t,sub_self]
  obtain ⟨p,hp⟩ := ((two L h x).1.le ((kernel L h x).ge k))
  have a : v=m+L.shift x p := by rw [hp];abel
  change projection L h y (CompactMotion.Marking.move γ P.stable v)=_
  conv_lhs => rw [a,map_add,CompactMotion.Marking.flat]
  rw [show m=L.period x f t.closed from rfl,L.integrated,map_add,map_sub,kills,kills,sub_zero,add_zero]
  exact image_period L h y t

end SharpPeriods.CompactHodge
