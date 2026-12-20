module

public import PeriodMixedInverseImage.Local

@[expose] public section

/-!
# The inverse image of a flag in Betti coordinates
-/

namespace SharpPeriods.MixedInverseImage

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison

set_option autoImplicit false

noncomputable section

/-!
## The specified subspaces form an actual algebraic subbundle
-/

section i0part

open scoped AlgebraicGeometry Classical
variable {S : Schemes.Space} {M : S.left.Modules} {U V : S.left.Opens}

theorem split_at {N : S.left.Modules} (i : N ⟶ M) {x : S.left} (hx : x∈U)
    (A : Frame.Basis M U) (B : Frame.Basis N U) (s : Γ(M,U) →ₗ[Γ(S.left,U)] Γ(N,U))
    (hs : LeftInverse s (Map.app i U)) :
    ∃ z : Stalk.space M x →ₗ[Stalk.ring x] Stalk.space N x, LeftInverse z (Map.stalk i x) := by
  let z := (Stalk.basis A x hx).constr ℤ fun j => Stalk.germ N _ hx (s (A.frame le_rfl j))
  have he (v : Γ(M,U)) : z (Stalk.germ M x hx v) = Stalk.germ N x hx (s v) := by
    rw [← (A.frame le_rfl).sum_repr v]
    simp only [map_sum,Stalk.germ_smul,map_smul,← Stalk.basis_eq A x hx,z,Module.Basis.constr_basis]
  have hd : z.comp (Map.stalk i x) = LinearMap.id := (Stalk.basis B x hx).ext fun j => by
    rw [Stalk.basis_eq,LinearMap.comp_apply,LinearMap.id_apply]
    change z (Map.stalkMap i x _) = _
    rw [Map.germ,he,hs]
  exact ⟨z,fun v => LinearMap.congr_fun hd v⟩

namespace Fibers
variable (H : Fibers M)
def Covered := ∀x : S.left,∃a : Tile H,x∈a.open_

variable [Smooth S.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (a : H.Covered)
include a
theorem free : SheafOfModules.IsLocallyFree H.bundle ∧ SheafOfModules.IsFiniteType H.bundle :=
  Basis.free fun x => by obtain ⟨T,h⟩ := a x; exact ⟨_,h,⟨T.basis⟩⟩

theorem split : Map.Split H.inclusion := by
  intro x
  obtain ⟨T,h⟩ := a x
  refine split_at _ h T.ambient T.basis ((T.combine le_rfl).comp (T.back le_rfl)) fun w => Subtype.ext ?_
  exact T.project le_rfl _ (show H.sections T.open_ from w).prop

def part : Part M :=
  letI := (H.free a).1
  letI := (H.free a).2
  letI : Mono H.inclusion := ⟨fun p q e => Scheme.Modules.hom_ext _ _ fun U => by
    ext v
    exact Subtype.ext (congrArg (fun w => Map.app w U v) e)⟩
  ⟨H.bundle,H.inclusion,H.split a⟩

theorem sections_eq (U : Op S) : (H.part a).sections U = H.sections U.val := H.image U.val

end Fibers

end i0part

/-!
## The inverse image of a flag in Betti coordinates
-/

section i0betti

open scoped AlgebraicGeometry Schemes Classical
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom] {f : X ⟶ Y}
  {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f) (D : Image P) (E : Image Q)

def base (x : Schemes.Point X) : MixedComparison.V Q x ≃ₗ[ℂ] MixedComparison.V P (Schemes.along f x) :=
  (C.toCycle x).symm.dualMap

def dr (x : Schemes.Point X) := (E.identify.toDR x).symm.trans (base C x)

def fibers (A : Part D.M) : Fibers E.M :=
  fun x => (A.space D.identify (Schemes.along f x)).comap (dr C E x).toLinearMap

variable (A : Part D.M)
theorem criterion (U : Op X) (v : Op.sections U E.M) :
    v∈(fibers C D E A).sections U.val ↔ TransverseSpecialization.Tests f U C D E A v := Iff.rfl

theorem span (T : Tile (fibers C D E A)) (U : Op X) (h : U.val ≤ T.open_)
    (x : Schemes.Point X) (hx : x ∈ Op.locus U) :
    (A.space D.identify (Schemes.along f x)).comap (base C x).toLinearMap =
      Submodule.span ℂ (range fun i => E.identify.sectionClass (T.v h i) x) := by
  let p := (E.identify.toDR x).symm
  have he : (A.space D.identify (Schemes.along f x)).comap (base C x).toLinearMap =
      ((fibers C D E A) x).map p.toLinearMap := by
    ext v
    rw [Submodule.mem_map_equiv]
    change base C x v∈A.space D.identify (Schemes.along f x) ↔ base C x (p (p.symm v))∈A.space D.identify (Schemes.along f x)
    rw [LinearEquiv.apply_symm_apply]
  rw [he,T.span _ (h hx),Submodule.map_span,← Set.range_comp]
  apply congrArg
  apply congrArg
  funext i
  exact congrArg p (value_cut h _ _ hx).symm

variable (a : (fibers C D E A).Covered)
theorem space (x : Schemes.Point X) :
    ((fibers C D E A).part a).space E.identify x =
      (A.space D.identify (Schemes.along f x)).comap (base C x).toLinearMap := by
  obtain ⟨T,hT⟩ := a (Schemes.origin x)
  obtain ⟨U,hx,h⟩ := Op.neighborhood (X := X) _ _ hT
  change Map.space (fibers C D E A).inclusion x E.identify = _
  rw [Map.Frame.spans _ _ _ (T.basis.restrict h) hx,span C D E A T U h x hx]
  apply congrArg
  apply congrArg
  funext i
  change Fin T.n at i
  change E.identify.sectionClass (Map.app _ _ (T.frame h i)) x = _
  rw [T.frame_eq]
  rfl

end i0betti

end
end SharpPeriods.MixedInverseImage
