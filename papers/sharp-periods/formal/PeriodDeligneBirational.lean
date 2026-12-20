module

public import PeriodDeligneNormalAlgebra
public import Mathlib.FieldTheory.PrimitiveElement

@[expose] public section

/-! # Single-valuedness passes from complex points to every field -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneBirational
open DeligneNormalization
variable {A B:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
   [Algebra.FiniteType ℂ B] (f:A→ₐ[ℂ]B) (a:A)

def Single := ∀x y:B→ₐ[ℂ]ℂ,x.comp f=y.comp f → x (f a)≠0 → x=y
variable (s:Single f a) {E:Type} [Field E] [Algebra ℂ E] (g h:B→ₐ[ℂ]E)
include s in
theorem separated (e:g.comp f=h.comp f) (u:g (f a)≠0) : g=h := by
  let C := g.range ⊔ h.range
  have fg (p:B→ₐ[ℂ]E) : p.range.FG := (Subalgebra.fg_iff_finiteType _).mpr
    (Algebra.FiniteType.of_surjective p.rangeRestrict p.rangeRestrict_surjective)
  have : Algebra.FiniteType ℂ C := (Subalgebra.fg_iff_finiteType _).mp ((fg g).sup (fg h))
  let G := g.codRestrict C (fun x => (show g.range≤C from le_sup_left) ⟨x,rfl⟩)
  let H := h.codRestrict C (fun x => (show h.range≤C from le_sup_right) ⟨x,rfl⟩)
  have eq : G.comp f=H.comp f := AlgHom.ext fun x => Subtype.ext (DFunLike.congr_fun e x)
  apply AlgHom.ext
  intro z
  by_contra hn
  have q : G (f a)*(G z-H z)≠0 := fun he => mul_ne_zero u (sub_ne_zero.mpr hn) (congrArg Subtype.val he)
  obtain ⟨x,hx⟩ := DeligneQuasiFinite.witness _ q
  rw [map_mul,map_sub] at hx
  have b := s (x.comp G) (x.comp H) (by rw [AlgHom.comp_assoc,eq,AlgHom.comp_assoc])
    (left_ne_zero_of_mul hx)
  exact (right_ne_zero_of_mul hx) (sub_eq_zero.mpr (DFunLike.congr_fun b z))

end SharpPeriods.DeligneBirational


end

/-! ## Characteristic zero forces a generically one-to-one map to be birational -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneBirational
open DeligneNormalization
variable {A B:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
   [Algebra.FiniteType ℂ B] (f:A→ₐ[ℂ]B) (a:A)

variable [IsDomain A] [IsDomain B] (hi:Injective f) (hf:f.toRingHom.Finite) (ha:a≠0) (hs:Single f a)
include hf ha hs
theorem fraction : Surjective (extend f hi) := by
  let _ := f.toRingHom.toAlgebra
  have : Module.Finite A B := hf
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  have : CharZero A := ⟨fun m n e => Nat.cast_injective ((algebraMap ℂ A).injective (by simpa only [map_natCast] using e) : (m:ℂ)=n)⟩
  let _ := (extend f hi).toAlgebra
  have : IsScalarTower A (K A) (K B) := IsScalarTower.of_algebraMap_eq fun x => (DeligneNormalization.ext f hi x).symm
  have : FiniteDimensional (K A) (K B) := Module.Finite.of_isLocalization A B (nonZeroDivisors A)
  let L := AlgebraicClosure (K A)
  let t := algebraMap (K A) L
  let _ : Algebra ℂ L := (t.comp (algebraMap ℂ (K A))).toAlgebra
  have link (q:K B→ₐ[K A]L) (x:A) : q (incl B (f x))=t (incl A x) := by
    rw [←DeligneNormalization.ext f hi]
    exact q.commutes _
  let map (q:K B→ₐ[K A]L) : B→ₐ[ℂ]L :=
    {toRingHom:=q.toRingHom.comp (incl B),commutes':=fun r => by
      change q (incl B (algebraMap ℂ B r))=t (algebraMap ℂ (K A) r)
      rw [←f.commutes,link,IsScalarTower.algebraMap_apply ℂ A (K A)]}
  have : Subsingleton (K B→ₐ[K A]L) := ⟨by
    intro g h
    have e : (map g).comp f=(map h).comp f := AlgHom.ext fun x => (link g x).trans (link h x).symm
    have u : map g (f a)≠0 := ((map_ne_zero_iff (map g) (g.injective.comp (faithful B))).mpr
      ((map_ne_zero_iff f hi).mpr ha))
    have a := separated f a hs _ _ e u
    have b : g.toRingHom=h.toRingHom := IsFractionRing.ringHom_ext (A:=B) fun x => DFunLike.congr_fun a x
    exact AlgHom.ext fun x => DFunLike.congr_fun b x⟩
  have h : Module.finrank (K A) (K B)≤1 := by
    rw [←AlgHom.card _ _ L]
    exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  have w := Module.finrank_pos (R:=K A) (M:=K B)
  exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (le_antisymm h w)).2

include hi
theorem birational : Normalizes f := by
  refine ⟨hi,hf,fun y => ?_⟩
  obtain ⟨w,hw⟩ := fraction f a hi hf ha hs (incl B y)
  obtain ⟨r,t,ht,h⟩ := IsFractionRing.div_surjective A w
  have e := (div_eq_iff ((map_ne_zero_iff _ (faithful A)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp ht))).mp h
  refine ⟨t,r,mem_nonZeroDivisors_iff_ne_zero.mp ht,faithful B ?_⟩
  rw [map_mul,←DeligneNormalization.ext f hi,←hw,←DeligneNormalization.ext f hi,←map_mul,mul_comm,←e]

end SharpPeriods.DeligneBirational


end

/-! ## Splitting the finite algebra over a normal target -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneBirational
open DeligneNormalization
variable {A B:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
   [Algebra.FiniteType ℂ B] (f:A→ₐ[ℂ]B) (a:A)

variable [IsDomain A] [IsIntegrallyClosed A] (hi:Injective f) (hf:f.toRingHom.Finite) (ha:a≠0) (hs:Single f a)
include hi hf ha hs in
theorem retraction : ∃s:B→ₐ[ℂ]A,s.comp f=AlgHom.id ℂ A := by
  let _ := f.toRingHom.toAlgebra
  have : Module.Finite A B := hf
  obtain ⟨Q,_,h,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (⊥:Ideal A) (⊥:Ideal B)
    (fun y hy => (map_eq_zero_iff f hi).mp hy)
  let t := Ideal.Quotient.mkₐ ℂ Q
  let g := t.comp f
  have i : Injective g := (injective_iff_map_eq_zero g).mpr fun z hz => by
    have : z∈Q.under A := show f z∈Q from Ideal.Quotient.eq_zero_iff_mem.mp hz
    rwa [e] at this
  have b : Single g a := by
    intro x y r v
    have q := hs (x.comp t) (y.comp t) r v
    apply AlgHom.ext
    rintro z
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact DFunLike.congr_fun q w
  have w : g.toRingHom.Finite := (RingHom.Finite.of_surjective t.toRingHom Ideal.Quotient.mk_surjective).comp hf
  let E := AlgEquiv.ofBijective g ⟨i,invertible g (birational g a i w ha b)⟩
  exact ⟨E.symm.toAlgHom.comp t,AlgHom.ext fun z => E.symm_apply_apply z⟩

structure Claims : Prop where
  birational : ∀{A B:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] (f:A→ₐ[ℂ]B) (a:A) [IsDomain A] [IsDomain B],
      Injective f → f.toRingHom.Finite → a≠0 → Single f a → Normalizes f
  section' : ∀{A B:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] (f:A→ₐ[ℂ]B) (a:A) [IsDomain A] [IsIntegrallyClosed A],
      Injective f → f.toRingHom.Finite → a≠0 → Single f a → ∃s:B→ₐ[ℂ]A,s.comp f=AlgHom.id ℂ A
theorem verified : Claims := ⟨@birational,@retraction⟩

end SharpPeriods.DeligneBirational
