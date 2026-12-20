module

public import PeriodAlgebraicBundleInverse.Charts

@[expose] public section

/-! # Recovering the covariant derivative from the connections on free sheaves -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleInverse

open AlgebraicBundle AlgebraicBundleAction CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry Schemes
open FreeConnection
namespace Parameter
variable {A : Type} [CommRing A] [Algebra ℂ A] {d r n : ℕ}
    (D : Coframe.Coordinates ℂ A (Fin d))
    (F : FormalConnection.Flat A (Fin n → A)) (G : FormalConnection.Flat A (Fin r → A))
    (k : sheaf A r ≅ sheaf A n)

local instance : Algebra ℂ (Op.ring (full A)) := (Op.chart (full A)).algebra
theorem component (h : AlgebraicBundleAction.Flat (model D F) (model D G) k.hom) (j : Fin d) (v) :
    F.apply (D.component j) (equivalence k v) = equivalence k (G.apply (D.component j) v) := by
  let g := fromRing (full A)
  obtain ⟨δ,hδ⟩ := AlgebraicBundleAction.Restriction.prolong g (RingHom.Etale.of_bijective fromRing_bijective) (D.component j)
  have eval {l : ℕ} (P : FormalConnection.Flat A (Fin l → A)) (w : Fin l → A) :
      ((model D P).affine (full A)).apply δ (section_ w) = section_ (P.apply (D.component j) w) :=
    flat_component D P g (localFrame (full A) l) δ hδ w
  have hk (u : Fin r → A) : section_ (equivalence k u) = k.hom.app ⊤ (section_ u) := agrees _ _
  apply faithful
  rw [← eval, hk, hk, ← eval]
  exact h (full A) δ (section_ v)

theorem decompose (δ : Derivation ℂ A A) : δ = ∑ i,δ (D.x i) • D.component i := by
  apply Derivation.ext
  intro a
  let t : Derivation ℂ A A →+ A := {toFun := fun u => u a, map_zero' := rfl,map_add' := fun _ _ => rfl}
  change δ a = t _
  rw [map_sum]
  exact chain D (AlgHom.id ℂ A) δ a

theorem covariant (h : AlgebraicBundleAction.Flat (model D F) (model D G) k.hom) (δ : Derivation ℂ A A) (v) :
    F.apply δ (equivalence k v) = equivalence k (G.apply δ v) := by
  have hs {l : ℕ} (P : FormalConnection.Flat A (Fin l → A)) (w : Fin l → A) :
      P.apply δ w = ∑i,δ (D.x i) • P.apply (D.component i) w := by
    let t : Derivation ℂ A A →ₗ[A] (Fin l → A) :=
      { toFun := fun u => P.apply u w
        map_add' u v := by rw [map_add, AddMonoidHom.add_apply]
        map_smul' a u := by rw [map_smul,AddMonoidHom.smul_apply,RingHom.id_apply] }
    have e := congrArg t (decompose D δ)
    simp only [map_sum,map_smul] at e
    exact e
  rw [hs,hs,map_sum]
  simp only [map_smul,component D F G k h]
end Parameter

end SharpPeriods.AlgebraicBundleInverse


end

/-! ## Arbitrary directional derivatives under the pullback identification -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleInverse

open AlgebraicBundle AffineArithmetic
open scoped AlgebraicGeometry Schemes AffineArithmetic
open ArithmeticPullback
variable {X Y : Schemes.Space} {M : X.left.Modules} {N : Y.left.Modules}
    (D : Chart M) (C : Chart N) (q : C.ring →ₐ[ℂ] D.ring)
    (F : Connection M) (G : Connection N) (k : Transform D C)
    (δ : Derivation ℂ D.ring D.ring)

theorem pulled (v : C.sections) :
    (connection C q G).apply δ (q ∘ C.frame.repr v) =
    ∑j, δ (q (C.t j)) • (q ∘ C.frame.repr ((G.affine C.U).apply (C.d j) v)) := by
  let E := coframe C.coordinates
  let P := free (G.affine C.U) C.frame
  let R := FreeConnection.standard D.ring C.r
  have e (w) : FreeConnection.copy q R w = q ∘ w := funext (ArithmeticPullback.copy q w)
  have h := FreeConnection.flat_copy E P q R δ (C.frame.equivFun v)
  have g (i) : P.apply (E.component i) (C.frame.equivFun v) =
      C.frame.equivFun ((G.affine C.U).apply (C.d i) v) := by
    change change (G.affine C.U) C.frame ((coframe C.coordinates).component i) _ = _
    rw [change_apply,AffineArithmetic.component,LinearEquiv.symm_apply_apply]
  simp only [g] at h
  simp only [e,Module.Basis.equivFun_apply] at h
  exact h

theorem represented (v : C.sections) :
    D.frame.equivFun (image D C q k v) = Parameter.equivalence k (q ∘ C.frame.repr v) := by
  rw [image,← Module.Basis.equivFun_symm_apply,LinearEquiv.apply_symm_apply]

theorem chain [AlgebraicGeometry.Smooth X.hom] (hk : intertwines D C q F G k) (v : C.sections) :
    (F.affine D.U).apply δ (image D C q k v) =
      ∑j, δ (q (C.t j)) • image D C q k ((G.affine C.U).apply (C.d j) v) := by
  have h := (AlgebraicBundleAction.iso _ _ k).mp hk
  have e := Parameter.covariant (coframe D.coordinates) (free (F.affine D.U) D.frame)
    (connection C q G) k h.1 δ (q ∘ C.frame.repr v)
  change change (F.affine D.U) D.frame δ _ = _ at e
  rw [change_apply,← represented,LinearEquiv.symm_apply_apply,pulled,map_sum] at e
  apply D.frame.equivFun.injective
  simp only [map_sum,map_smul,represented] at e ⊢
  exact e

end SharpPeriods.AlgebraicBundleInverse


end

/-! ## The sheaf pullback is the unique matching algebraic bundle -/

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
abbrev Inverse (N : Y.left.Modules) := (Scheme.Modules.pullback f.left).obj N
abbrev sections (k : Inverse f N ≅ M) :=
  (Scheme.Modules.pullbackPushforwardAdjunction f.left).homEquiv _ _ k.hom
def Matches (k : Inverse f N ≅ M) := Realizes f e (sections f k)
theorem canonical (hF : Rational F) (hG : RegularSingular G) : ∃! k,Matches f e k := by
  obtain ⟨p,hp,hu⟩ := morphism f e hF hG
  have : IsIso (adjoint p) := iso (charts f e hp hF hG)
  let k := asIso (adjoint p)
  have he : sections f k = p := Equiv.apply_symm_apply _ p
  have H : Realizes f e (sections f k) := he.symm ▸ hp
  refine ⟨k,H,fun t ht => ?_⟩
  apply Iso.ext
  exact ((Scheme.Modules.pullbackPushforwardAdjunction f.left).homEquiv _ _).injective ((hu _ ht).trans he.symm)

end SharpPeriods.AlgebraicBundleInverse


end

/-! ## Uniqueness and covariant derivative of the inverse image comparison -/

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
def Parallel (F : Connection M) (G : Connection N) (k : Inverse f N ≅ M) :=
  ∀ (D : Chart M) (C : Chart N) (q : C.ring →ₐ[ℂ] D.ring) (h : D.U.val ≤ f.left ⁻¹ᵁ C.U.val),
    Factors f D C q → ∀ (δ : Derivation ℂ D.ring D.ring) (v : C.sections),
      (F.affine D.U).apply δ (at' (sections f k) h v) =
        ∑j,δ (q (C.t j)) • at' (sections f k) h ((G.affine C.U).apply (C.d j) v)
theorem parallel (hF : Rational F) (hG : RegularSingular G) {k : Inverse f N ≅ M}
    (hk : Matches f e k) : Parallel f F G k := by
  intro D C q h h' δ v
  obtain ⟨a,ha,t⟩ := formula f e hk hF hG D C q h h'
  simp only [t]
  exact chain D C q F G a δ ha v
theorem inverse (hF : Rational F) (hG : RegularSingular G) :
    ∃! k,Matches f e k ∧ Parallel f F G k := by
  obtain ⟨k,hk,hu⟩ := canonical f e hF hG
  exact ⟨k,⟨hk,parallel f e hF hG hk⟩,fun v hv => hu v hv.1⟩

open GeometricPeriods
def Agrees {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f)
    (D : Image P) (E : Image Q) (k : Inverse f D.M ≅ E.M) :=
  ∀ (U : X.left.Opens) (V : Y.left.Opens) (h : U ≤ f.left ⁻¹ᵁ V) (s : Γ(D.M,V)),
    PeriodsAgree C D E s (at' (sections f k) h s)
theorem geometric {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f)
    (D : Image P) (E : Image Q) (hE : Rational E.F) (hD : RegularSingular D.F) :
    ∃! k,Agrees f C D E k ∧ Parallel f E.F D.F k := by
  have hh (k) : Agrees f C D E k ↔ Matches f (C.identifies D E) k := by
    constructor
    · intro h V s
      have hs := (agrees_iff C D E _ _).mp (h _ _ le_rfl s)
      rwa [at_top] at hs
    exact fun h _ _ i s => (agrees_iff C D E _ _).mpr (realized f _ h i s)
  simp only [hh]
  exact inverse f (C.identifies D E) hE hD

structure Claims : Prop where
  bundles : ∀ (X Y : Schemes.Space) [Smooth X.hom] [Smooth Y.hom]
    (M : X.left.Modules) (N : Y.left.Modules)
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
    (F : Connection M) (G : Connection N) (f : X ⟶ Y)
    (e : Identifies F G id (Schemes.along f)),
    Rational F → RegularSingular G → ∃! k,Matches f e k ∧ Parallel f F G k
  periods : ∀ {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
    {P : Pair Y} {Q : Pair X} (f : X ⟶ Y) (C : GeometricComparison.Compatible P Q f)
    (D : Image P) (E : Image Q),Rational E.F → RegularSingular D.F →
    ∃! k,Agrees f C D E k ∧ Parallel f E.F D.F k

theorem verified : Claims where
  bundles _ _ _ _ _ _ _ _ _ _ _ _ f e := inverse f e
  periods f C D E := geometric f C D E

end SharpPeriods.AlgebraicBundleInverse
