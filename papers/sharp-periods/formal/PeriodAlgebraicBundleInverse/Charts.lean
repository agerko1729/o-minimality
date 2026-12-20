module

public import PeriodAlgebraicBundleInverse.Coordinates

@[expose] public section

/-! # A common flat change of basis for all transposed sections -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleInverse


open AlgebraicBundle CategoryTheory AlgebraicGeometry
open scoped Topology AlgebraicGeometry Schemes AffineArithmetic
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
    {M : X.left.Modules} {N : Y.left.Modules}
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
    {F : Connection M} {G : Connection N}

open AffineArithmetic ArithmeticPullback
variable (D : Chart M) (C : Chart N) (q : C.ring →ₐ[ℂ] D.ring)
    (e : Identifies F G (inclusion D) (base C q))

open AlgebraicBundleRestriction
abbrev Transform := FreeConnection.sheaf D.ring C.r ≅ FreeConnection.sheaf D.ring D.r
def intertwines (F : Connection M) (G : Connection N) (k : Transform D C) :=
  AlgebraicBundleAction.Isomorphism (AlgebraicBundleAction.lift (Local.V (F := F) D))
    (AlgebraicBundleAction.lift (Local.W (G := G) D C q)) k
def image (k : Transform D C) (v : C.sections) : D.sections :=
  ∑i,Parameter.equivalence k (q ∘ C.frame.repr v) i • D.frame i
variable (hF : Rational F) (hG : RegularSingular G)
include hF hG in
theorem realize :
    ∃ k : Transform D C,intertwines D C q F G k ∧
      ∀ (v : C.sections) x (b : Dual M (inclusion D x)),b.eval (image D C q k v) = (e.equiv x b).eval v := by
  obtain ⟨k,hk,_⟩ := comparison (Local.iso D C q e) (Local.left D hF) (Local.right D C q hG)
  refine ⟨k,hk.2,fun v x b => ?_⟩
  let a := (restricted D F).equiv x b
  let u := q ∘ C.frame.repr v
  let w := Parameter.equivalence k u
  have t := hk.1.1 ⊤ (FreeConnection.section_ u) x (by trivial) a
  rw [← Parameter.agrees] at t
  have hh := (FreeConnection.lift_eval a _ (FreeConnection.at_full x) w).symm.trans
    (t.trans (FreeConnection.lift_eval _ _ (FreeConnection.at_full x) u))
  change FreeConnection.value x (FreeConnection.row x _ ((restricted D F).equiv x b)) w =
    FreeConnection.value x (FreeConnection.row x _ ((Local.iso D C q e).equiv x ((restricted D F).equiv x b))) u at hh
  rw [Local.convert] at hh
  change FreeConnection.value x (FreeConnection.row x _ ((FreeConnection.row x _).symm _)) w =
    FreeConnection.value x (FreeConnection.row x _ ((FreeConnection.row x _).symm _)) u at hh
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at hh
  exact (Local.supplied D (AlgHom.id ℂ _) x b w).trans (hh.trans (Local.represented C q x (e.equiv x b) v).symm)

include hF hG in
theorem transport {u : Schemes.Point (FreeConnection.space D.ring) → Schemes.Point Y} (hu : u=base C q)
    (a : Identifies F G (inclusion D) u) :
    ∃ k : Transform D C,intertwines D C q F G k ∧
      ∀ (v : C.sections) x (b : Dual M (inclusion D x)),b.eval (image D C q k v) = (a.equiv x b).eval v := by
  subst u;exact realize D C q a hF hG

end SharpPeriods.AlgebraicBundleInverse


end

/-! ## Local algebraic identifications over every compatible pair of charts -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleInverse


open AlgebraicBundle CategoryTheory AlgebraicGeometry
open scoped Topology AlgebraicGeometry Schemes AffineArithmetic
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
    {M : X.left.Modules} {N : Y.left.Modules}
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
    {F : Connection M} {G : Connection N}

open ArithmeticPullback
variable (f : X ⟶ Y) (e : Identifies F G id (Schemes.along f))
    {U : X.left.Opens} {V : Y.left.Opens}

open AlgebraicBundleRestriction
variable {p : N ⟶ forward (M := M) f} (hp : Realizes f e p)
omit [Smooth X.hom] [Smooth Y.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N] in
include hp in
theorem realized (h : U≤f.left ⁻¹ᵁ V) (s : Γ(N,V)) : Represents f e s (at' p h s) := by
  intro x hx a
  exact (a.restrict h hx _).trans (hp V s x (h hx) a)

variable (hF : Rational F) (hG : RegularSingular G) (D : Chart M) (C : Chart N) (q : C.ring →ₐ[ℂ] D.ring)
include hp hF hG in
theorem formula (h : D.U.val ≤ f.left ⁻¹ᵁ C.U.val) (h' : Factors f D C q) :
    ∃ k : Transform D C,intertwines D C q F G k ∧ ∀ v,at' p h v = image D C q k v := by
  let b := e.comp (inclusion D) (ArithmeticPullback.continuous D _)
  obtain ⟨k,hk,hk'⟩ := transport D C q hF hG h' b
  refine ⟨k,hk,fun v => AlgebraicBundleRestriction.unique f e (realized f e hp h v) ?_⟩
  intro x hx a
  obtain ⟨y,rfl⟩ := cover D hx
  exact hk' v y a

omit [Smooth X.hom] [Smooth Y.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N] in
theorem specified (j : Fin C.r) : q ∘ C.frame.repr (C.frame j) = Pi.single j 1 := by
  funext i; by_cases h : i=j <;> simp [h]

include hp hF hG in
theorem charts : Covers p := by
  intro x
  obtain ⟨D,C,q,hx,_,_,h,h'⟩ := AlgebraicBundleRestriction.charts (M := M) (N := N) f
    (show ⊤≤f.left ⁻¹ᵁ ⊤ from le_rfl) x (by trivial)
  obtain ⟨k,_,hk⟩ := formula f e hp hF hG D C q h h'
  have hv (j) : at' p h (C.frame j) = ∑i,Parameter.equivalence k (Pi.single j 1) i • D.frame i := by
    rw [hk,image,specified]
  exact ⟨patch p D C (Parameter.equivalence k) h hv,hx⟩

end SharpPeriods.AlgebraicBundleInverse
