module

public import PeriodGeometricComparison.Unique

@[expose] public section

/-!
# Comparison of all cohomology classes and the integral lattice
-/

namespace SharpPeriods.MixedComparison

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods GeometricComparison HodgeBundles HodgeComparison

set_option autoImplicit false

noncomputable section

/-!
## Sections and stalks of an algebraic isomorphism
-/

section cSections

open scoped Classical Topology AlgebraicGeometry Schemes
variable {S : Schemes.Space} {M N L : S.left.Modules} {U : S.left.Opens}
variable (f : M ⟶ N) (g : N ⟶ L) (A : M ≅ N)

theorem app_comp (v : Γ(M,U)) : Map.app (f ≫ g) U v = Map.app g U (Map.app f U v) := rfl

theorem app_inv (v : Γ(M,U)) : Map.app A.inv U (Map.app A.hom U v) = v := by
  rw [← app_comp,A.hom_inv_id]; rfl

def sections (U : S.left.Opens) : Γ(M,U) ≃ₗ[Γ(S.left,U)] Γ(N,U) where
  __ := Map.app A.hom U
  invFun := Map.app A.inv U
  left_inv := app_inv A
  right_inv := app_inv A.symm

theorem stalk_comp (x : S.left) (a : Stalk.space M x) :
    Map.stalk (f ≫ g) x a = Map.stalk g x (Map.stalk f x a) := by
  obtain ⟨U,h,v,rfl⟩ := M.presheaf.exists_germ_eq a
  change Map.stalkMap (f ≫ g) x (Stalk.germ M x h v) = Map.stalkMap g x (Map.stalkMap f x (Stalk.germ M x h v))
  rw [Map.germ,Map.germ,Map.germ,app_comp]

theorem stalk_inv (x : S.left) (a : Stalk.space M x) : Map.stalk A.inv x (Map.stalk A.hom x a) = a := by
  rw [← stalk_comp,A.hom_inv_id]
  obtain ⟨U,h,v,rfl⟩ := M.presheaf.exists_germ_eq a
  exact Map.germ _ _ h v

theorem fiber_comp (x : Schemes.Point S) (a : Fibre M x) :
    Map.fiber (f ≫ g) x a = Map.fiber g x (Map.fiber f x a) := by
  apply LinearMap.ext
  intro b
  change a (Map.dual (f ≫ g) x b) = a (Map.dual f x (Map.dual g x b))
  apply congrArg a
  exact LinearMap.ext fun v => congrArg b (stalk_comp f g _ v)

end cSections

/-!
## Comparison of all cohomology classes and the integral lattice
-/

section cFiber

open scoped Classical Topology AlgebraicGeometry Schemes
variable {S : Schemes.Space} {M N L : S.left.Modules} {U : S.left.Opens}
variable [Smooth S.hom] {P : Pair S} {D E : Image P} {A : D.M ≅ E.M}
variable {f : D.M ⟶ E.M} (h : Matches E D f)

include h in
theorem agrees (a : Γ(D.M,U)) (x : Schemes.Point S) (hx : Schemes.origin x ∈ U) :
    E.identify.sectionClass (Map.app f U a) x = D.identify.sectionClass a x :=
  LinearMap.ext (h U a x hx)

include h in
theorem betti (x : Schemes.Point S) (v : Fibre D.M x) :
    (E.identify.toDR x).symm (Map.fiber f x v) = (D.identify.toDR x).symm v := by
  obtain ⟨C,hx⟩ := neighborhood D.M x
  have he : (E.identify.toDR x).symm.toLinearMap.comp (Map.fiber f x) = (D.identify.toDR x).symm.toLinearMap := by
    refine (Map.Frame.basis x C.basis hx).ext fun i => ?_
    rw [Map.Frame.basis_eq,LinearMap.comp_apply,Map.section_fiber]
    exact agrees h _ x hx
  exact LinearMap.congr_fun he v

include h in
theorem intertwines (x : Schemes.Point S) (v : P.space.V P.degree x) :
    Map.fiber f x (D.identify.toDR x v) = E.identify.toDR x v := by
  apply (E.identify.toDR x).symm.injective
  rw [betti h,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

def integral (D : Image P) (x : Schemes.Point S) : Set (Fibre D.M x) :=
  (D.identify.toDR x).symm ⁻¹' P.lattice.carrier x

def rational (D : Image P) (x : Schemes.Point S) : Set (Fibre D.M x) :=
  {v | ∃ n : ℕ, 0 < n ∧ n • v ∈ integral D x}

include h in
theorem lattice (x : Schemes.Point S) : (Map.fiber f x) ⁻¹' integral E x = integral D x := by
  ext v
  simp only [integral,mem_preimage,betti h]

include h in
theorem fraction (x : Schemes.Point S) : (Map.fiber f x) ⁻¹' rational E x = rational D x := by
  ext v
  change (∃ n : ℕ, 0 < n ∧ n • Map.fiber f x v ∈ integral E x) ↔ _
  simp only [← map_nsmul]
  rw [rational,← lattice h x]
  rfl

end cFiber

end
end SharpPeriods.MixedComparison
