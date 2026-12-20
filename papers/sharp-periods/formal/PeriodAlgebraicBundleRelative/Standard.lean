module

public import PeriodAlgebraicBundleRelative.Aligned
public import PeriodSmoothDescent.Sheets

@[expose] public section

/-! # Aligned charts from an actual submersive presentation -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRelative

open AlgebraicBundleLine AlgebraicBundleGM DeRham
variable (B R : Type) [CommRing B] [Algebra ℂ B] [CommRing R] [Algebra ℂ R]
    [Algebra B R] [IsScalarTower ℂ B R] {n : ℕ} (D : Coframe.Coordinates ℂ B (Fin n))
variable {B R}
open Algebra
omit [IsScalarTower ℂ B R] in
theorem presentation {m l} (Q : SubmersivePresentation ℂ R (Fin m) (Fin l)) (i : Fin n ↪ Fin m)
    (hx : ∀ j, i j ∉ range Q.map) (hv : ∀ j, Q.val (i j) = t R D j) : Framed (R := R) D := by
  let P := SmoothProj.presentation Q
  let Y := Sheet.ofSmooth P rfl
  let f : Fin n ↪ P.Index := ⟨fun j => ⟨i j,hx j⟩,fun _ _ e => i.injective (congrArg Subtype.val e)⟩
  refine ⟨P.Index,inferInstance,Y,f,fun j => ?_⟩
  change (MvPolynomial.aeval Q.val) (SmoothProj.equations _ (i j)) = _
  have he := SmoothProj.complementary Q.toPreSubmersivePresentation ⟨i j,hx j⟩
  rw [he]
  exact (MvPolynomial.aeval_X (R := ℂ) Q.val (i j)).trans (hv j)

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ

variable [Algebra (Poly n) R] [IsScalarTower ℂ (Poly n) R]
    (ht : ∀ i, algebraMap (Poly n) R (MvPolynomial.X i) = t R D i)
omit [IsScalarTower ℂ B R] in
include ht in
theorem standard [IsStandardSmooth (Poly n) R] : Framed (R := R) D := by
  obtain ⟨ι,σ,hσ,hι,⟨Q⟩⟩ := (inferInstance : IsStandardSmooth (Poly n) R).out
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite σ
  let U := Q.comp (SubmersivePresentation.mvPolynomial.{0} ℂ (Fin n))
  let f := Fintype.equivFin (ι ⊕ Fin n)
  let g := Fintype.equivFin (σ ⊕ PEmpty)
  let T := U.reindex f.symm g.symm
  let e : Fin n ↪ _ := Embedding.inr.trans f.toEmbedding
  refine presentation D T e ?_ ?_
  · rintro j ⟨k,hk⟩
    change f (U.map (g.symm k)) = f (Sum.inr j) at hk
    have e := f.injective hk
    cases h : g.symm k with
    | inl a => rw [h] at e; exact Sum.inl_ne_inr e
    | inr b => exact b.elim
  intro j
  change U.val (f.symm (f (Sum.inr j))) = _
  rw [Equiv.symm_apply_apply]
  exact ht j

end SharpPeriods.AlgebraicBundleRelative


end

/-! ## The split cotangent sequence of a submersion -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRelative

open AlgebraicBundleLine AlgebraicBundleGM DeRham
variable (B R : Type) [CommRing B] [Algebra ℂ B] [CommRing R] [Algebra ℂ R]
    [Algebra B R] [IsScalarTower ℂ B R] {n : ℕ} (D : Coframe.Coordinates ℂ B (Fin n))
open KaehlerDifferential
namespace Cotangent
variable {B}
def basis := (Pi.basisFun B (Fin n)).map D.basis.symm
theorem basis_eq (i) : basis D i = KaehlerDifferential.D ℂ B (D.x i) := by
  apply D.basis.injective
  rw [basis,Module.Basis.map_apply,LinearEquiv.apply_symm_apply,Pi.basisFun_apply]
  funext j
  change _ = D.repr (KaehlerDifferential.D ℂ B (D.x i)) j
  rw [D.repr_d]
  by_cases h : j=i <;> simp [Cartan.grad,D.dual,h]

abbrev map := mapBaseChange ℂ B R
abbrev localBasis := (basis D).baseChange R
theorem map_eq (i) : map (B := B) R (localBasis R D i) = KaehlerDifferential.D ℂ R (t R D i) :=
  SpecializationEtale.coordinate_map _ _ (basis_eq D) i

abbrev retract := ∃ g, g ∘ₗ map (B := B) R = LinearMap.id

theorem submersive (h : retract (B := B) R) : Submersive R D := by
  obtain ⟨g,hg⟩ := h
  let E := localBasis R D
  refine fun i => ⟨((E.coord i).comp g).compDer (KaehlerDifferential.D ℂ R),fun j => ?_⟩
  change E.coord i (g (KaehlerDifferential.D ℂ R (t R D j))) = _
  have he : g (map (B := B) R (E j)) = E j := DFunLike.congr_fun hg _
  rw [← map_eq R D,he,Module.Basis.coord_apply,Module.Basis.repr_self]
  by_cases eq : i=j <;> simp [eq]

theorem split (h : Submersive R D) : retract (B := B) R := by
  choose f hf using h
  let E := localBasis R D
  let g := E.equivFun.symm.toLinearMap.comp (LinearMap.pi fun i => (f i).liftKaehlerDifferential)
  refine ⟨g,E.ext fun i => ?_⟩
  apply E.equivFun.injective
  change E.equivFun (E.equivFun.symm _) = E.equivFun (E i)
  rw [LinearEquiv.apply_symm_apply]
  funext j
  change (f j).liftKaehlerDifferential (map (B := B) R (localBasis R D i)) = E.repr (E i) j
  rw [map_eq,Derivation.liftKaehlerDifferential_comp_D,hf,Module.Basis.repr_self]
  by_cases eq : j=i <;> simp [eq]

theorem injective [Algebra.FormallySmooth B R] : Injective (map (B := B) R) := by
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr fun v hv => ?_
  obtain ⟨y,rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange ℂ B R _).mp hv
  rw [Subsingleton.elim y 0,map_zero]

theorem smooth [Algebra.FormallySmooth B R] : retract (B := B) R := by
  let p := map (B := B) R
  let q := KaehlerDifferential.map ℂ B R R
  obtain ⟨g,hg⟩ := Module.projective_lifting_property q LinearMap.id (map_surjective ℂ B R)
  let u := LinearMap.id - g.comp q
  let v := u.codRestrict p.range fun x => (exact_mapBaseChange_map ℂ B R _).mp (by
    change q (x - g (q x)) = 0
    rw [map_sub,show q (g (q x)) = q x from DFunLike.congr_fun hg _,sub_self])
  let e := LinearEquiv.ofInjective p (injective R)
  refine ⟨e.symm.toLinearMap.comp v,LinearMap.ext fun x => ?_⟩
  change e.symm (v (p x)) = x
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  change p x - g (q (p x)) = p x
  rw [show q (p x) = 0 from (exact_mapBaseChange_map ℂ B R _).mpr ⟨x,rfl⟩,map_zero,sub_zero]
end Cotangent

theorem smooth_submersive [Algebra.FormallySmooth B R] : Submersive R D :=
  Cotangent.submersive R D (Cotangent.smooth R)

end SharpPeriods.AlgebraicBundleRelative


end

/-! ## Formal smoothness along every submersive open -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRelative

open AlgebraicBundleLine AlgebraicBundleGM DeRham
variable (B R : Type) [CommRing B] [Algebra ℂ B] [CommRing R] [Algebra ℂ R]
    [Algebra B R] [IsScalarTower ℂ B R] {n : ℕ} (D : Coframe.Coordinates ℂ B (Fin n))
variable {B}
theorem submersive_smooth [Algebra.FormallySmooth ℂ R] (h : Submersive R D) : Algebra.FormallySmooth B R := by
  let p := Cotangent.map (B := B) R
  let q := KaehlerDifferential.map ℂ B R R
  obtain ⟨g,hg⟩ := Cotangent.split R D h
  have hi : LeftInverse g p := DFunLike.congr_fun hg
  have hs : Surjective q := KaehlerDifferential.map_surjective ℂ B R
  have hx := KaehlerDifferential.exact_mapBaseChange_map ℂ B R
  constructor
  · let u := LinearMap.id - p.comp g
    have he : q.ker ≤ u.ker := by
      intro v hv
      obtain ⟨x,rfl⟩ := (hx v).mp hv
      change p x - p (g (p x)) = 0
      rw [hi,sub_self]
    let v := (q.ker.liftQ u he).comp (q.quotKerEquivOfSurjective hs).symm.toLinearMap
    refine Module.Projective.of_split v q (LinearMap.ext fun y => ?_)
    obtain ⟨x,rfl⟩ := hs y
    have hq : (q.quotKerEquivOfSurjective hs).symm (q x) = q.ker.mkQ x :=
      (q.quotKerEquivOfSurjective hs).symm_apply_eq.mpr rfl
    change q (q.ker.liftQ u he ((q.quotKerEquivOfSurjective hs).symm (q x))) = _
    rw [hq]
    change q (x-p (g x)) = q x
    rw [map_sub,show q (p (g x)) = 0 from (hx _).mpr ⟨_,rfl⟩,sub_zero]
  apply _root_.subsingleton_of_forall_eq 0
  intro x
  have he : Algebra.H1Cotangent.δ ℂ B R x = 0 := by
    apply hi.injective
    rw [map_zero]
    exact (Algebra.H1Cotangent.exact_δ_mapBaseChange ℂ B R _).mpr ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := (Algebra.H1Cotangent.exact_map_δ ℂ B R x).mp he
  rw [Subsingleton.elim y 0,map_zero]

end SharpPeriods.AlgebraicBundleRelative


end

/-! ## The principal-open test on a smooth relative algebra -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRelative

open AlgebraicBundleLine AlgebraicBundleGM DeRham
variable (B R : Type) [CommRing B] [Algebra ℂ B] [CommRing R] [Algebra ℂ R]
    [Algebra B R] [IsScalarTower ℂ B R] {n : ℕ} (D : Coframe.Coordinates ℂ B (Fin n))
open Algebra
variable {B R}
section Principal
variable (K : Type) {A : Type} [CommRing K] [CommRing A] [Algebra K A]
abbrev Good (x : A) := IsStandardSmooth K (_root_.Localization.Away x)
theorem Good.zero : Good K (0:A) := by
  let T := _root_.Localization.Away (0:A)
  have h : IsUnit (0:T) := by
    rw [← map_zero (algebraMap A T)]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp h
  have : Subsingleton T := subsingleton_of_zero_eq_one (by simpa only [zero_mul] using hv)
  exact (inferInstance : IsStandardSmooth K T)

theorem Good.product {a : A} (h : Good K a) (b : A) : Good K (a*b) := by
  let S := _root_.Localization.Away a
  let c := algebraMap A S b
  let T := _root_.Localization.Away c
  have : IsStandardSmooth K S := h
  have : IsStandardSmooth S T := IsStandardSmooth.localization_away c
  have : IsStandardSmooth K T := IsStandardSmooth.trans K S T
  have : IsLocalization.Away (a*b) T := IsLocalization.Away.mul' S T a b
  exact IsStandardSmooth.of_algEquiv ((IsLocalization.algEquiv (Submonoid.powers (a*b)) T
    (_root_.Localization.Away (a*b))).restrictScalars K)

end Principal
theorem principal [Smooth ℂ B] [Smooth B R] (G : R → Prop)
    (sheet : ∀ a, Framed (R := _root_.Localization.Away a) D → G a)
    (glue : ∀ x y a, x+y ∣ a → G (a*x) → G (a*y) → G (a*x*y) → G a) : ∀ a,G a := by
  let P := Poly n
  let f : P →ₐ[ℂ] B := MvPolynomial.aeval D.x
  let _ := f.toRingHom.toAlgebra
  let _ := ((algebraMap B R).comp f.toRingHom).toAlgebra
  have : IsScalarTower ℂ P B := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  have : IsScalarTower P B R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℂ P R := IsScalarTower.of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply ℂ B R c).trans (congrArg _ (f.commutes c).symm)
  have : Algebra.Etale P B := RingHom.etale_algebraMap.mp (SpecializationModules.etale (coordinates D))
  have : Smooth P R := Smooth.comp P B R
  have aligned (s : R) (hs : Good P s) : G s := by
    let L := _root_.Localization.Away s
    have : IsStandardSmooth P L := hs
    apply sheet
    apply standard
    intro i
    rw [IsScalarTower.algebraMap_apply P R L]
    unfold t embed
    rw [IsScalarTower.algebraMap_apply B R L,IsScalarTower.algebraMap_apply P B R]
    exact congrArg (algebraMap R L) (congrArg (algebraMap B R) (MvPolynomial.aeval_X D.x i))
  let I : Ideal R :=
    { carrier := {x | ∀ t, G (x*t)}
      zero_mem' := fun t => by rw [zero_mul];exact aligned _ (Good.zero P)
      smul_mem' c x h t := by simpa only [smul_eq_mul,mul_comm c x,mul_assoc] using h (c*t)
      add_mem' := by
        intro x y hx hy t
        let b := (x+y)*t
        exact glue x y b (dvd_mul_right _ _) (mul_comm x b ▸ hx b) (mul_comm y b ▸ hy b)
          (show G (b*x*y) by rw [mul_comm b x,mul_assoc]; exact hx _) }
  obtain ⟨s,hs,hg⟩ := Smooth.exists_span_eq_top_isStandardSmooth P R
  have hh : ⊤ ≤ I := by
    rw [← hs,Ideal.span_le]
    exact fun a ha t => aligned _ (Good.product P (hg a ha) t)
  exact fun a => one_mul a ▸ hh (show (1:R) ∈ (⊤ : Ideal R) from Submodule.mem_top) a

end SharpPeriods.AlgebraicBundleRelative
