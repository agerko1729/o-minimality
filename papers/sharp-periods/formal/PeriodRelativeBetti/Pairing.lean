module

public import PeriodRelativeBetti.Kronecker
public import PeriodRelativeBetti.Split

@[expose] public section

/-!
# Universal coefficients over a field and over a principal ideal domain
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open CategoryTheory Module

namespace Kronecker

variable {R : Type} [CommRing R] (S : Short R)

def Extends {M N : ModuleCat.{0} R} (g : M ⟶ N) (c : R) : Prop :=
  ∀ v : Dual R M, g.hom.ker ≤ v.ker → ∃ u : Dual R N, ∀ x, u (g x) = c * v x

theorem annihilates {c : R} (h : Extends S.g c) {z : (dual S).homology} (hz : pair S z = 0) :
    c • z = 0 := by
  obtain ⟨a,rfl⟩ := onto (dual S) z
  have he : S.g.hom.ker ≤ a.val.ker := by
    intro x hx
    have hv := eval S a ⟨x,hx⟩
    rw [hz] at hv
    exact hv.symm
  obtain ⟨b,hb⟩ := h a.val he
  rw [← map_smul,cls_zero]
  exact ⟨b,LinearMap.ext hb⟩

theorem extends_zero (U V : ModuleCat.{0} R) : Extends (0 : U ⟶ V) 1 := by
  intro v hv
  refine ⟨0,fun x => ?_⟩
  have he : v x = 0 := hv (show (0 : U ⟶ V) x = 0 from rfl)
  simp [he]

variable [IsDomain R] [IsPrincipalIdealRing R]

theorem surjective [Module.Free R S.X₃] : Function.Surjective (pair S) := by
  intro v
  obtain ⟨a,ha⟩ := Principal.extends_kernel S.g.hom (v.comp (cls S))
  have hz : a ∈ Cocycles S := by
    apply LinearMap.ext
    intro x
    have he : cls S (S.moduleCatToCycles x) = 0 := (cls_zero S _).mpr ⟨x,rfl⟩
    change a (S.f x) = 0
    exact (ha (S.moduleCatToCycles x)).trans (by rw [LinearMap.comp_apply,he,map_zero])
  refine ⟨cls (dual S) ⟨a,hz⟩,LinearMap.ext fun x => ?_⟩
  obtain ⟨z,rfl⟩ := onto S x
  exact (eval S _ z).trans (ha z)

theorem multiple [Module.Free R S.X₃] [Module.Finite R S.homology] :
    ∃ c : R, c ≠ 0 ∧ Extends S.f c := by
  let _ : Module.Finite R (Closed S ⧸ Exact S) :=
    Module.Finite.equiv S.moduleCatHomologyIso.toLinearEquiv
  obtain ⟨c,hc,p,hp⟩ := Principal.multiple (Exact S)
  refine ⟨c,hc,fun v hv => ?_⟩
  have he : S.moduleCatToCycles.ker ≤ v.ker := fun _ hx => hv (congrArg Subtype.val hx)
  obtain ⟨b,hb⟩ := Principal.through S.moduleCatToCycles v he
  obtain ⟨u,hu⟩ := Principal.extends_kernel S.g.hom (b.comp p)
  refine ⟨u,fun x => ?_⟩
  let y := S.moduleCatToCycles.rangeRestrict x
  have hy : b y = v x := LinearMap.congr_fun hb x
  calc u (S.f x) = b (p y.val) := hu (S.moduleCatToCycles x)
    _ = c * v x := by rw [hp,map_smul,hy,smul_eq_mul]

omit [IsPrincipalIdealRing R] in
theorem ker_eq_torsion {c : R} (hc : c ≠ 0) (h : Extends S.g c) :
    (pair S).ker = Submodule.torsion R (dual S).homology := by
  ext z
  constructor
  · intro hz
    exact ⟨⟨c,mem_nonZeroDivisors_of_ne_zero hc⟩,annihilates S h hz⟩
  · rintro ⟨a,ha⟩
    apply LinearMap.ext
    intro x
    have he := congrArg (fun y => pair S y x) (show a.val • z = 0 from ha)
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,map_zero,LinearMap.zero_apply] at he
    exact (mul_eq_zero.mp he).resolve_left (nonZeroDivisors.coe_ne_zero _)

variable {K : Type} [Field K]

theorem injective (T : Short K) : Function.Injective (pair T) := by
  have h : Extends T.g 1 := by
    intro v hv
    obtain ⟨a,ha⟩ := Principal.through T.g.hom v hv
    obtain ⟨u,hu⟩ := a.exists_extend
    refine ⟨u,fun x => ?_⟩
    rw [one_mul]
    exact (LinearMap.congr_fun hu (T.g.hom.rangeRestrict x)).trans (LinearMap.congr_fun ha x)
  exact LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun z hz => by
    simpa using annihilates T h hz)

def equivalence (T : Short K) : (dual T).homology ≃ₗ[K] Dual K T.homology :=
  LinearEquiv.ofBijective (pair T) ⟨injective T,surjective T⟩

end Kronecker

end SharpPeriods.RelativeBetti
