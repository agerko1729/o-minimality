module

public import PeriodAlgebraicBundleInverse
public import PeriodTransverseSpecialization.Detection

@[expose] public section

/-!
# Generation and exact kernel for restriction to a smooth divisor
-/

namespace SharpPeriods.TransverseSpecialization

open Set Function SpecializationRelative SpecializationPiece

set_option autoImplicit false

noncomputable section

/-!
## Algebraic maps on sections over arbitrary affine windows
-/

section t9map

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
  (f : X ⟶ Y) (U : Op X) (V : Op Y) (h : U.val ≤ f.left ⁻¹ᵁ V.val)
omit [Smooth X.hom] [Smooth Y.hom] in
theorem scalar {x : Schemes.Point X} (hx : x∈Op.locus U) (a : Op.ring V) :
    Op.char U hx (f.left.appLE _ _ h a) = Op.char V (x := Schemes.along f x) (h hx) a := by
  have hy : Schemes.along f x∈Op.locus V := h hx
  rw [← Op.value_eq U _ hx,← Op.value_eq V a hy,← Stalk.char_germ x U hx,
    ← Stalk.char_germ (Schemes.along f x) V hy]
  change Stalk.char x (Stalk.scalar _ hx (Stalk.cutRing h (f.left.app _ a))) = _
  exact (congrArg (Stalk.char x) (Stalk.scalar_cut _ h hx _)).trans (AlgebraicBundleRestriction.scalar f x (h hx) a)

theorem character {a b : Op.ring U}
    (he : ∀x (hx : x∈Op.locus U),Op.char U hx a=Op.char U hx b) : a=b := by
  have _ := SpecializationAffine.reduced (R := Op.ring U)
  apply RationalSections.ext
  intro p
  simpa only [Op.char_point] using he _ (Op.mem U p)

def ring : Op.ring V →ₐ[ℂ] Op.ring U :=
  { (f.left.appLE V.val U.val h).hom with
    commutes' a := character U fun _ hx => by
      change Op.char U hx (f.left.appLE _ _ h _) = _
      rw [scalar,AlgHom.commutes,AlgHom.commutes] }

omit [Smooth Y.hom] in
theorem ring_character {x : Schemes.Point X} (hx : x∈Op.locus U) (a : Op.ring V) :
    Op.char U hx (ring f U V h a) = Op.char V (x := Schemes.along f x) (h hx) a :=
  scalar f U V h hx a

variable {M : X.left.Modules} {L : Y.left.Modules} (k : AlgebraicBundleInverse.Inverse f L ≅ M)

abbrev moduleAt := Module.compHom (Op.sections U M) (ring f U V h).toRingHom

def sections : letI := moduleAt (M := M) f U V h
    Op.sections V L →ₗ[Op.ring V] Op.sections U M :=
  letI := moduleAt (M := M) f U V h
  { AlgebraicBundleInverse.at' (AlgebraicBundleInverse.sections f k) h with
    map_smul' := AlgebraicBundleInverse.at_smul _ h }

omit [Smooth Y.hom] in
theorem sections_scalar (a : Op.ring V) (v : Op.sections V L) :
    sections f U V h k (a • v) = ring f U V h a • sections f U V h k v :=
  AlgebraicBundleInverse.at_smul _ h a v

end t9map

/-!
## Generation and exact kernel for restriction to a smooth divisor
-/

section t9base

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
  (f : X ⟶ Y) (U : Op X) (V : Op Y) (h : U.val ≤ f.left ⁻¹ᵁ V.val)
variable {M : X.left.Modules} {L : Y.left.Modules}
  [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree L] [SheafOfModules.IsFiniteType L]
  {F : Connection M} {G : Connection L} (e : ArithmeticPullback.Identifies F G id (Schemes.along f))
  {k : AlgebraicBundleInverse.Inverse f L ≅ M} (hk : AlgebraicBundleInverse.Matches f e k)
include hk
omit [Smooth Y.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree L] [SheafOfModules.IsFiniteType L] in
theorem evaluate {x : Schemes.Point X} (hx : x∈Op.locus U) (v : Op.sections V L) (t : Dual M x) :
    t.eval (sections f U V h k v) = (e.equiv x t).eval v :=
  AlgebraicBundleInverse.realized f e hk h v x hx t

theorem spans : Submodule.span (Op.ring U) (Set.range (sections f U V h k)) = ⊤ := by
  refine detect_top M U _ fun x hx t ht => ?_
  apply (e.equiv x).injective
  rw [map_zero]
  refine detect_zero L V (h hx) _ fun v => ?_
  rw [← evaluate f U V h e hk hx v t]
  exact ht _ (Submodule.subset_span (mem_range_self v))

theorem sections_onto (hp : Surjective (ring f U V h)) : Surjective (sections f U V h k) := by
  let _ := moduleAt (M := M) f U V h
  let q := sections f U V h k
  intro w
  have hw : w ∈ Submodule.span (Op.ring U) (Set.range q) := (spans f U V h e hk).ge Submodule.mem_top
  change w ∈ q.range
  induction hw using Submodule.span_induction with
  | mem _ he => exact he
  | zero => exact q.range.zero_mem
  | add _ _ _ _ hy hz => exact q.range.add_mem hy hz
  | smul a y _ hy =>
    obtain ⟨r,rfl⟩ := hp a
    exact q.range.smul_mem r hy

omit [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] in
theorem sections_zero {v : Op.sections V L} (hv : sections f U V h k v=0)
    (ℓ : Op.sections V L →ₗ[Op.ring V] Op.ring V) : ring f U V h (ℓ v) = 0 := by
  refine character U fun x hx => ?_
  have hy : Schemes.along f x∈Op.locus V := h hx
  obtain ⟨a,ha⟩ := dual_component L V hy ℓ
  obtain ⟨t,rfl⟩ := (e.equiv x).surjective a
  rw [ring_character,← ha,← evaluate f U V h e hk hx,hv,Dual.zero,map_zero]

variable {g : Op.ring V} (T : Divisor (ring f U V h) g)
include T in
theorem restricts : letI := moduleAt (M := M) f U V h
    Restricts (sections f U V h k) g := by
  let _ := moduleAt (M := M) f U V h
  refine ⟨sections_onto f U V h e hk T.onto,fun v => ⟨fun hv => ?_,?_⟩⟩
  · have _ := SpecializationSheaf.projective L V
    have _ := SpecializationSheaf.finite L V
    obtain ⟨n,t,ht⟩ := Module.Finite.exists_fin' (Op.ring V) (Op.sections V L)
    obtain ⟨a,ha⟩ := Module.projective_lifting_property t LinearMap.id ht
    have h' (i : Fin n) : g ∣ a v i :=
      (T.zero _).mp (sections_zero f U V h e hk hv ((LinearMap.proj i).comp a))
    choose u hu using h'
    refine ⟨t u,?_⟩
    rw [← map_smul,show g • u = a v from (funext hu).symm]
    exact LinearMap.congr_fun ha v
  rintro ⟨w,rfl⟩
  rw [sections_scalar,T.kills,zero_smul]

end t9base

end
end SharpPeriods.TransverseSpecialization
