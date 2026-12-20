module

public import PeriodAlgebraicBundleCut.Forms

@[expose] public section

/-! # Successive smooth hypersurface cuts -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCut

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleBase
open scoped TensorProduct
section Tensor
variable (S : Rings K G) (g : K)
abbrev cut := SpecializationEtale.Cut g
abbrev proj := SpecializationEtale.project ℂ g
abbrev after := tensor (cut g) S
abbrev slice : Morphism (proj g) S (after S g) := incl (cut g) S

theorem principal (i) : Cut ((slice S g).lift i) g := by
  let A := S.R i
  let t := algebraMap K A g
  let f := (slice S g).lift i
  have hg : f.map t = 0 := by rw [f.base,show (proj g).toRingHom g = 0 from SpecializationEtale.project_self _,map_zero]
  refine ⟨?_,SpecializationEtale.project_surjective _,fun y => ⟨?_,?_⟩⟩
  · intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨x,rfl⟩ := SpecializationEtale.project_surjective (k := ℂ) g a
      refine ⟨algebraMap K A x*b,?_⟩
      change f.map (algebraMap K A x*b) = _
      rw [map_mul,f.base]
      change (_ ⊗ₜ[K] (1:A)) * (1 ⊗ₜ[K] b) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul];rfl
    | add u w hu hw =>
      obtain ⟨a,rfl⟩ := hu;obtain ⟨b,rfl⟩ := hw;exact ⟨a+b,map_add _ _ _⟩
  · intro he
    let q := SpecializationEtale.project K t
    let p := IsScalarTower.toAlgHom K K (cut t)
    have hp : p g=0 := by
      change algebraMap K (cut t) g=0
      rw [IsScalarTower.algebraMap_apply K A]
      exact SpecializationEtale.project_self (k := K) t
    let r := Algebra.TensorProduct.lift (SpecializationEtale.factor p hp) q (fun _ _ => Commute.all _ _)
    have hh : r (1 ⊗ₜ[K] y)=0 := (congrArg r he).trans (map_zero _)
    apply (SpecializationEtale.project_eq (k := K) t y).mp
    simpa only [r,Algebra.TensorProduct.lift_tmul,map_one,one_mul] using hh
  rintro ⟨a,rfl⟩
  change f.map (t*a) = 0
  rw [map_mul,hg,zero_mul]
end Tensor

end SharpPeriods.AlgebraicBundleCut


end

/-! ## Specializing a free family under a quotient -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCut

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleBase
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {r : ℕ}
abbrev Action (K V : Type) [CommRing K] [Algebra ℂ K] [AddCommGroup V] [Module ℂ V] :=
  K →ₐ[ℂ] Module.End ℂ V
variable (α : Action K V) (v : Fin r → V)

def combo : (Fin r → K) →ₗ[ℂ] V where
  toFun u := ∑ i,α (u i) (v i)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]
theorem combo_eq (u) : combo α v u = ∑ i,α (u i) (v i) := rfl
theorem combo_scale (a : K) (u) : combo α v (a • u) = α a (combo α v u) := by
  simp only [combo_eq,Pi.smul_apply,smul_eq_mul,map_mul,Module.End.mul_apply,map_sum]
theorem combo_single (i) : combo α v (Pi.single i 1) = v i := by
  rw [combo_eq,Finset.sum_eq_single i]
  · simp
  · intro j _ e;simp [e]
  simp
def Frame := Bijective (combo α v)
theorem Frame.inj (h : Frame α v) {a : K} (ha : a ∈ nonZeroDivisors K) : Injective (α a) := by
  intro x y e
  obtain ⟨u,rfl⟩ := h.2 x
  obtain ⟨w,rfl⟩ := h.2 y
  rw [← combo_scale,← combo_scale] at e
  have eq : u=w := funext fun i => (isRegular_iff_mem_nonZeroDivisors.mpr ha).left (congrFun (h.1 e) i)
  rw [eq]

variable {α v} {β : Action L W} {p : K →ₐ[ℂ] L} {f : V →ₗ[ℂ] W}
def Semi (α : Action K V) (β : Action L W) (p : K →ₐ[ℂ] L) (f : V →ₗ[ℂ] W) :=
  ∀ b x,f (α b x) = β (p b) (f x)
theorem Semi.sum (h : Semi α β p f) (u : Fin r → K) (v : Fin r → V) :
    f (combo α v u) = combo β (f ∘ v) (p ∘ u) := by
  simp only [combo_eq,map_sum];exact Finset.sum_congr rfl fun i _ => h _ _
theorem Frame.quot (b : Frame α v) (h : Semi α β p f) (hp : Surjective p) (hf : Surjective f)
    {a : K} (ha : p a = 0) (he : ∀ x,f x = 0 → ∃ y,α a y = x) : Frame β (f ∘ v) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun u hu => ?_
    choose t ht using fun i => hp (u i)
    have eq : p ∘ t = u := funext ht
    rw [← eq,← h.sum] at hu
    obtain ⟨x,hx⟩ := he _ hu
    obtain ⟨w,rfl⟩ := b.2 x
    rw [← combo_scale] at hx
    have hw := b.1 hx
    funext i
    rw [← ht,← hw,Pi.smul_apply,smul_eq_mul,map_mul,ha,zero_mul];rfl
  intro x;obtain ⟨y,rfl⟩ := hf x
  obtain ⟨u,rfl⟩ := b.2 y
  exact ⟨_,(h.sum u v).symm⟩

def Free (S : Rings K G) := ∃ (r : ℕ) (v : Fin r → S.rel.H),Frame (action S) v
abbrev Basis (S : Rings K G) (k) (v : Fin r → S.H k) := Frame (restricted S k) v

end SharpPeriods.AlgebraicBundleCut


end

/-! ## Specialization of cohomology along a smooth cut -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCut

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleBase
abbrev terms (S : Rings K G) : Module ℂ S.rel.E := S.rel.scalar
attribute [local instance] terms
namespace Slice
variable (S : Rings K G) (g : K)
abbrev left := times S g
abbrev right := (slice S g).rel
theorem onto : Surjective (right S g).f := by
  intro v
  choose u hu using fun i k => (principal S g i).surj k (v i k)
  exact ⟨u,funext fun i => funext fun k => hu i k⟩
variable [∀ i,Algebra.Smooth K (S.R i)]
theorem exact : (left S g).f.range = (right S g).f.ker := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    change (right S g).f ((left S g).f v) = 0
    funext i k;exact ((principal S g i).kernel _).mpr ⟨v i k,rfl⟩
  intro hx
  change (right S g).f x = 0 at hx
  choose v hv using fun i k => ((principal S g i).kernel (x i k)).mp (congrFun (congrFun hx i) k)
  exact ⟨v,funext fun i => funext fun k => hv i k⟩
variable {g} (hg : g ∈ nonZeroDivisors K)
include hg
theorem left_inj : Injective (left S g).f := by
  intro x y e;funext i k
  exact injective K (S.R i) k hg (congrFun (congrFun e i) k)
theorem middle : (action S g).range = (right S g).h.ker :=
  (left S g).middle (right S g) (left_inj S hg) (onto S _) (exact S _)
theorem last (h : Free S) : Surjective (right S g).h := by
  obtain ⟨r,v,hv⟩ := h
  exact (left S g).right (right S g) (left_inj S hg) (onto S _) (exact S _) (Frame.inj (action S) v hv hg)
theorem free (h : Free S) : Free (after S g) := by
  have he := last S hg h
  obtain ⟨r,v,hv⟩ := h
  exact ⟨r,_,hv.quot (slice S g).linear (SpecializationEtale.project_surjective g) he
    (SpecializationEtale.project_self _) (fun _ hx => (middle S hg).ge hx)⟩
theorem end' (h : Free S) (k) : Surjective ((slice S g).coho k) := by
  intro v;obtain ⟨w,hw⟩ := last S hg h v.val
  exact ⟨S.grade.at' k w,((slice S g).grade.comm k w).trans ((congrArg _ hw).trans (Grade.fixes _ k _))⟩
theorem kernel (k) (x : S.H k) (he : (slice S g).coho k x=0) : ∃ y,restricted S k g y = x := by
  obtain ⟨v,hv⟩ := (middle S hg).ge (congrArg Subtype.val he)
  exact ⟨S.grade.at' k v,Subtype.ext ((mark S _ _ _).symm.trans
    ((congrArg _ hv).trans ((Grade.mem _ _ _).mp x.prop)))⟩
theorem basis (h : Free S) {k r : ℕ} {v : Fin r → S.H k} (e : Basis S k v) :
    Basis (after S g) k ((slice S g).coho k ∘ v) :=
  e.quot ((slice S g).graded k) (SpecializationEtale.project_surjective g)
    (end' S hg h k) (SpecializationEtale.project_self _) (kernel S hg k)
end Slice

end SharpPeriods.AlgebraicBundleCut
