module

public import PeriodMixedStrictness.Range
public import PeriodSpecializationSheaf.Theorem

@[expose] public section

/-!
# Weight projectors preserving all the Hodge steps
-/

namespace SharpPeriods.SpecializationFlags

open Set Function SpecializationRelative

set_option autoImplicit false

noncomputable section

/-!
## Splitting a pair of coefficient flags
-/

section f4proj

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

structure Projects (P : Module.End R M) (U : Submodule R M) : Prop where
  into : ∀ v,P v ∈ U
  fixes : ∀ v ∈ U,P v = v

def Adapted (G : ℤ → Submodule R M) (U : Submodule R M) :=
  ∃ P : Module.End R M,Projects P U ∧ ∀ p,MapsTo P (G p) (G p)

theorem adapted_top (G : ℤ → Submodule R M) : Adapted G ⊤ :=
  ⟨1,⟨fun _ => Submodule.mem_top,fun _ _ => rfl⟩,fun _ _ h => h⟩

theorem choose_lift [Module.Projective R M] (A B : Submodule R M) (P : Module.End R M)
    (h : ∀ v,P v ∈ A ⊔ B) : ∃ C : Module.End R M, (∀ v,C v ∈ B) ∧ (∀ v,P v - C v ∈ A) := by
  let f : A × B →ₗ[R] (A ⊔ B : Submodule R M) :=
    (Submodule.inclusion le_sup_left).coprod (Submodule.inclusion le_sup_right)
  have hf : Surjective f := by
    rintro ⟨w,hw⟩
    obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp hw
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),Subtype.ext he⟩
  obtain ⟨k,hk⟩ := Module.projective_lifting_property f (P.codRestrict _ h) hf
  refine ⟨B.subtype.comp ((LinearMap.snd R A B).comp k),fun v => (k v).2.prop,fun v => ?_⟩
  have he : (k v).1.val + (k v).2.val = P v := congrArg Subtype.val (LinearMap.congr_fun hk v)
  change P v - (k v).2.val ∈ A
  rw [← he,add_sub_cancel_right]
  exact (k v).1.prop

/-- Split one induced Hodge step modulo the preceding weight. -/
theorem descend [Module.Projective R M] {G : ℤ → Submodule R M} (hG : Antitone G)
    {A B H K : Submodule R M} (hA : A ≤ B) (p : ℤ)
    (h : H = A ⊔ B ⊓ G p) (k : K = A ⊔ B ⊓ G (p+1))
    (e : Adapted G H) {Q : Module.End R M} (hq : Projects Q K) : Adapted G K := by
  have ha : A ≤ K := k.symm ▸ le_sup_left
  have hK : K ≤ H := by
    rw [k,h]
    exact sup_le_sup_left (inf_le_inf_left _ (hG (by omega))) _
  have hB : H ≤ B := h.symm ▸ sup_le hA inf_le_left
  obtain ⟨P,hp,hp'⟩ := e
  obtain ⟨C,hc,hc'⟩ := choose_lift A (B ⊓ G p) P (fun v => h ▸ hp.into v)
  let D := P - C.comp (P - Q.comp P)
  have hd (v : M) : D v = P v - C (P v - Q (P v)) := rfl
  have fixed (v : M) (hv : P v ∈ K) : D v = P v := by rw [hd,hq.fixes _ hv,sub_self,map_zero,sub_zero]
  refine ⟨D,⟨fun v => ?_,fun v hv => ?_⟩,fun t v hv => ?_⟩
  · have hr := hc' (P v - Q (P v))
    rw [hp.fixes _ (H.sub_mem (hp.into v) (hK (hq.into _)))] at hr
    rw [hd]
    convert K.add_mem (ha hr) (hq.into (P v)) using 1
    abel
  · have he := hp.fixes v (hK hv)
    exact (fixed v (he.symm ▸ hv)).trans he
  by_cases ht : t ≤ p
  · rw [hd]
    exact (G t).sub_mem (hp' t hv) (hG ht (hc _).2)
  have he : P v ∈ K := by
    rw [k]
    exact le_sup_right (a := A) ⟨hB (hp.into v),hG (show p+1 ≤ t by omega) (hp' t hv)⟩
  rw [fixed v he]
  exact hp' t hv

end f4proj

/-!
## Weight projectors preserving all the Hodge steps
-/

section f4adapt

open scoped AlgebraicGeometry Classical
open CategoryTheory AlgebraicGeometry AlgebraicBundle HodgeBundles GeometricPeriods
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {D : Image P}
    {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth) (t : Hodge.Decomposition.Graded D.identify B)
    (U : Op X)
abbrev weights := fun i => (B.W i).sections U
abbrev hodge := fun p => (B.G p).sections U

theorem projector (L : Part D.M) : ∃ T,Projects T (L.sections U) := by
  obtain ⟨s,hs⟩ := SpecializationSheaf.split L U
  refine ⟨(Map.app L.i U.val).comp s,fun v => ⟨s v,rfl⟩,?_⟩
  rintro _ ⟨v,rfl⟩
  exact congrArg (Map.app L.i U.val) (hs v)

include t

theorem last : weights B U (Fin.last l) = ⊤ := by
  refine top_unique (fun v _ => (MixedComparison.flag_iff D _ _).mpr (fun x _ => ?_))
  change _ ∈ Hodge.Decomposition.weight D.identify B x (Fin.last l)
  rw [t.last x]
  exact Submodule.mem_top

theorem first : weights B U 0 = ⊥ := by
  refine bot_unique (fun v hv => RationalMorphism.separates _ _ (fun x hx w => ?_))
  have h := (MixedComparison.flag_iff D _ _).mp hv x hx
  change _ ∈ Hodge.Decomposition.weight D.identify B x 0 at h
  rw [t.first x,Submodule.mem_bot] at h
  have hr := congrArg (D.identify.toDR x) h
  simp only [HodgeComparison.Comparison.sectionClass,LinearEquiv.apply_symm_apply,map_zero] at hr
  rw [Dual.eq_germ w 0 hx,map_zero,map_zero]
  exact LinearMap.congr_fun hr w

theorem lower (i : Fin l) (hi : Adapted (hodge B U) (weights B U i.succ)) :
    Adapted (hodge B U) (weights B U i.castSucc) := by
  have _ := SpecializationSheaf.projective D.M U
  have hh (j : ℕ) (hj : j ≤ depth i+1) : Adapted (hodge B U) ((B.H i j).sections U) := by
    induction j with
    | zero =>
      rw [MixedStrictness.equal_sections D _ _ (fun x => MixedStrictness.initial D B t x i) U]
      exact hi
    | succ j ih =>
      obtain ⟨T,hT⟩ := projector U (B.H i (j+1))
      refine descend (MixedStrictness.down D B U) (B.increases i U)
        (B.shift i + j) (B.induced i j (by omega) U) ?_ (ih (by omega)) hT
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using B.induced i (j+1) hj U
  have he := hh (depth i+1) le_rfl
  rw [MixedStrictness.equal_sections D _ _ (fun x => MixedStrictness.final_step D B t x i) U] at he
  exact he

theorem adapted (i : Fin (l+1)) : Adapted (hodge B U) (weights B U i) := by
  induction i using Fin.reverseInduction with
  | last => rw [last B t];exact adapted_top _
  | cast i ih => exact lower B t U i ih

end f4adapt

end
end SharpPeriods.SpecializationFlags
