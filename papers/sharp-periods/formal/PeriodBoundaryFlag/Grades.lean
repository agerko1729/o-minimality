module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

@[expose] public section

/-!
# Compatibility on the special fiber of a discrete valuation ring
-/

namespace SharpPeriods.BoundaryFlag

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## Saturated submodules of a finite free module on a curve
-/

section d1sat

variable {R M : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
def Saturated (P : Submodule R M) := ∀ (a : R), a ≠ 0 → ∀x : M, a • x ∈ P → x∈P

namespace Saturated
variable {P Q : Submodule R M}
omit [IsDomain R] in
theorem top : Saturated (⊤ : Submodule R M) := fun _ _ _ _ => Submodule.mem_top

omit [IsDomain R] in
theorem inf (p : Saturated P) (q : Saturated Q) : Saturated (P ⊓ Q) :=
  fun a ha x hx => ⟨p a ha x hx.1, q a ha x hx.2⟩

omit [IsDomain R] in
theorem comap {N : Type} [AddCommGroup N] [Module R N] (p : Saturated P) (g : N →ₗ[R] M) :
    Saturated (P.comap g) :=
  fun a ha x hx => p a ha (g x) ((g.map_smul a x) ▸ hx)

omit [IsDomain R] in
theorem below (q : Saturated Q) (p : Saturated (P.comap Q.subtype)) (h : P≤Q) : Saturated P := by
  intro a ha x hx
  exact p a ha ⟨x,q a ha x (h hx)⟩ hx

end Saturated

end d1sat

/-!
## Flatness and freeness of quotients
-/

section d1quot

variable {R M : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
variable (P : Submodule R M)
theorem torsion : Module.IsTorsionFree R (M ⧸ P) ↔ Saturated P := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  constructor
  · intro h a ha x hx
    have hz : a • P.mkQ x = 0 := by
      rw [←map_smul]
      exact (Submodule.Quotient.mk_eq_zero P).mpr hx
    exact (Submodule.Quotient.mk_eq_zero P).mp ((h _ _ hz).resolve_left ha)
  intro h a y hy
  by_cases ha : a = 0
  · exact Or.inl ha
  obtain ⟨x,rfl⟩ := P.mkQ_surjective y
  rw [←map_smul] at hy
  exact Or.inr ((Submodule.Quotient.mk_eq_zero P).mpr
    (h a ha _ ((Submodule.Quotient.mk_eq_zero P).mp hy)))

variable [IsPrincipalIdealRing R] [Module.Finite R M]

theorem free : Module.Free R (M ⧸ P) ↔ Saturated P :=
  Module.free_iff_isTorsionFree.trans (torsion P)

theorem retraction (h : Saturated P) : ∃ b : M →ₗ[R] P,∀x : P,b x.val = x := by
  have _ := (free P).mpr h
  obtain ⟨q,hq⟩ := Module.projective_lifting_property P.mkQ LinearMap.id P.mkQ_surjective
  let Q : Module.End R M := LinearMap.id - q.comp P.mkQ
  have hr (v : M) : Q v∈P := by
    apply (Submodule.Quotient.mk_eq_zero P).mp
    change P.mkQ (v-q (P.mkQ v))=0
    rw [map_sub,show P.mkQ (q (P.mkQ v)) = P.mkQ v from LinearMap.congr_fun hq _,sub_self]
  refine ⟨Q.codRestrict P hr, fun x => Subtype.ext ?_⟩
  change x.val - q (P.mkQ x.val) = x.val
  rw [show P.mkQ x.val = 0 from (Submodule.Quotient.mk_eq_zero P).mpr x.prop,map_zero,sub_zero]

end d1quot

/-!
## Filtration induced on a weight quotient
-/

section d1grade

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
abbrev Below (P Q : Submodule R M) := Q.comap P.subtype
abbrev Grade (P Q : Submodule R M) := P ⧸ Below P Q
def image (P Q L : Submodule R M) : Submodule R (Grade P Q) := (Below P L).map (Below P Q).mkQ

variable {P Q L : Submodule R M}
theorem image_mono (P Q : Submodule R M) : Monotone (image P Q) :=
  fun _ _ e => Submodule.map_mono (Submodule.comap_mono e)

theorem mem (h : Q≤P) (x : P) :
    (Below P Q).mkQ x∈image P Q L ↔ x.val∈L⊔Q := by
  constructor
  · rintro ⟨y,hy,he⟩
    have ht : x-y∈Below P Q := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (Below P Q).mkQ (x-y)=0
      rw [map_sub,he,sub_self]
    exact Submodule.mem_sup.mpr ⟨_,hy,_,ht,add_sub_cancel _ _⟩
  intro hx
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp hx
  have hy' : y∈P := by rw [←add_sub_cancel_right y z,he];exact P.sub_mem x.prop (h hz)
  let b : P := ⟨y,hy'⟩
  have hv : x.val-y=z := by rw [←he,add_sub_cancel_left]
  have hh : x-b∈Below P Q := by change x.val-y∈Q;rwa [hv]
  refine ⟨b,hy,?_⟩
  have hc : (Below P Q).mkQ (x-b)=0 := (Submodule.Quotient.mk_eq_zero _).mpr hh
  rw [map_sub,sub_eq_zero] at hc
  exact hc.symm

theorem image_top (h : Q≤P) : image P Q (⊤ : Submodule R M)=⊤ := by
  refine top_unique fun y _ => ?_
  obtain ⟨x,rfl⟩ := (Below P Q).mkQ_surjective y
  rw [mem h,top_sup_eq]
  exact Submodule.mem_top

theorem image_sat (h : Q≤P) (w : Saturated (L⊔Q)) : Saturated (image P Q L) := by
  intro a ha y hy
  obtain ⟨x,rfl⟩ := (Below P Q).mkQ_surjective y
  rw [←map_smul,mem h] at hy
  exact (mem h x).mpr (w a ha x.val hy)

theorem sum_sat (h : Q≤P) (q : Saturated (image P Q L)) (p : Saturated (L⊔P)) : Saturated (L⊔Q) := by
  intro a ha x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (p a ha x ((sup_le_sup_left h _) hx))
  let b : P := ⟨z,hz⟩
  have hp : y∈L⊔Q := (le_sup_left : L≤L⊔Q) hy
  have hr : a • z∈L⊔Q := by
    rw [smul_add] at hx
    exact ((L⊔Q).add_mem_iff_right ((L⊔Q).smul_mem a hp)).mp hx
  have ht : a • (Below P Q).mkQ b∈image P Q L := by
    rw [←map_smul,mem h]
    exact hr
  exact (L⊔Q).add_mem hp ((mem h b).mp (q a ha _ ht))

end d1grade

/-!
## Freeness of double grades and saturation of all sums
-/

section d1double

variable {R M : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
variable {l : ℕ} (F : ℤ → Submodule R M) (W : Fin (l+1) → Submodule R M)
abbrev step (i : Fin l) (p : ℤ) := image (W i.succ) (W i.castSucc) (F p)
abbrev double (i : Fin l) (p : ℤ) := Grade (step F W i p) (step F W i (p+1))
def FreeGrades := ∀ (i : Fin l) (p : ℤ), Module.Free R (double F W i p)
def Compatible := ∀ (i : Fin (l+1)) (p : ℤ), Saturated (F p ⊔ W i)
variable [IsPrincipalIdealRing R] [Module.Finite R M] (hW : Monotone W)

include hW in
theorem sufficient (h : Compatible F W) : FreeGrades F W := by
  intro i p
  exact (free (Below _ _)).mpr ((image_sat (hW (Fin.castSucc_le_succ i)) (h i.castSucc (p+1))).comap _)

theorem decreasing (g : Antitone F) (h : ∃p,F p=⊤) (ht : ∀p,Module.Free R (Grade (F p) (F (p+1)))) :
    ∀p,Saturated (F p) := by
  obtain ⟨q,hq⟩ := h
  intro p
  by_cases hp : p ≤ q
  · rw [top_unique (hq.ge.trans (g hp))]
    exact Saturated.top
  have hp' := le_of_not_ge hp
  clear hp
  induction p,hp' using Int.leInduction with
  | base => rw [hq];exact Saturated.top
  | succ p _ ih => exact ih.below ((free _).mp (ht p)) (g (by omega))

include hW in
theorem necessary (g : Antitone F) (hf : ∃p,F p = ⊤) (hw : W (Fin.last l) = ⊤) (h : FreeGrades F W) :
    Compatible F W := by
  have hu (i : Fin l) : ∀p,Saturated (step F W i p) := by
    apply decreasing (step F W i) (fun _ _ he => image_mono _ _ (g he)) _ (h i)
    obtain ⟨p,hp⟩ := hf
    exact ⟨p, by rw [step,hp,image_top (hW (Fin.castSucc_le_succ i))]⟩
  intro i p
  induction i using Fin.reverseInduction with
  | last => rw [hw,sup_top_eq];exact Saturated.top
  | cast i ih => exact sum_sat (hW (Fin.castSucc_le_succ i)) (hu i p) ih

include hW in
theorem criterion (g : Antitone F) (hf : ∃p,F p = ⊤) (hw : W (Fin.last l) = ⊤) :
    FreeGrades F W ↔ Compatible F W :=
  ⟨necessary F W hW g hf hw, sufficient F W hW⟩

include hW in
theorem single (h : ∀p,Saturated (F p)) (hw : ∀i,W i = ⊥ ∨ W i = ⊤) : FreeGrades F W := by
  refine sufficient F W hW fun i p => ?_
  rcases hw i with hi | hi
  · rw [hi,sup_bot_eq];exact h p
  rw [hi,sup_top_eq];exact Saturated.top

end d1double

/-!
## Compatibility on the special fiber of a discrete valuation ring
-/

section d1red

variable {R M k N : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] [Field k] [AddCommGroup N] [Module k N]
  {φ : R →+* k} [RingHomSurjective φ] (s : M →ₛₗ[φ] N) {t : R}
structure Reduction (t : R) : Prop where
  prime : Irreducible t
  zero : φ t = 0
  kernel : ∀x,s x = 0 → ∃y,t • y = x

theorem saturated (P : Submodule R M) (h : Irreducible t) (p : ∀x,t • x∈P → x∈P) : Saturated P := by
  intro a ha x hx
  obtain ⟨n,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha h
  have hz := P.smul_mem (↑u⁻¹ : R) hx
  rw [←mul_smul,←mul_assoc,Units.inv_mul,one_mul] at hz
  clear hx ha
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [pow_succ',mul_smul] at hz
    exact ih (p _ hz)

variable {s} (h : Reduction s t) {P Q : Submodule R M}
include h
omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem intersections (hpq : Saturated (P⊔Q)) : (P⊓Q).map s = P.map s ⊓ Q.map s := by
  refine le_antisymm (le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right)) ?_
  rintro x ⟨⟨v,hv,rfl⟩,w,hw,he⟩
  obtain ⟨y,hy⟩ := h.kernel (v-w) (by rw [map_sub,he,sub_self])
  have hz : t • y∈P⊔Q := hy.symm ▸ (P⊔Q).sub_mem ((le_sup_left : P≤P⊔Q) hv) ((le_sup_right : Q≤P⊔Q) hw)
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (hpq t h.prime.ne_zero _ hz)
  have hu : v-t • a=w+t • b := by
    rw [smul_add] at hy
    rw [←sub_eq_zero]
    rw [show v-t • a-(w+t • b) = v-w-(t • a + t • b) by abel,hy,sub_self]
  refine ⟨v-t • a,⟨P.sub_mem hv (P.smul_mem _ ha),hu.symm ▸ Q.add_mem hw (Q.smul_mem _ hb)⟩,?_⟩
  rw [map_sub,s.map_smulₛₗ,h.zero,zero_smul,sub_zero]

theorem reflects [Module.IsTorsionFree R M] (hp : Saturated P) (hq : Saturated Q)
    (he : (P⊓Q).map s = P.map s ⊓ Q.map s) : Saturated (P⊔Q) := by
  refine saturated _ h.prime fun x hx => ?_
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hx
  have hz : s a + s b = 0 := by rw [←map_add,hab,s.map_smulₛₗ,h.zero,zero_smul]
  have hm : s a∈(P⊓Q).map s := he.ge ⟨⟨a,ha,rfl⟩,-b,Q.neg_mem hb,by rw [map_neg,eq_neg_of_add_eq_zero_left hz]⟩
  obtain ⟨c,hc,hs⟩ := hm
  obtain ⟨u,hu⟩ := h.kernel (a-c) (by rw [map_sub,hs,sub_self])
  obtain ⟨v,hv⟩ := h.kernel (c+b) (by rw [map_add,hs,hz])
  refine Submodule.mem_sup.mpr ⟨u,hp t h.prime.ne_zero u (hu.symm ▸ P.sub_mem ha hc.1),
    v,hq t h.prime.ne_zero v (hv.symm ▸ Q.add_mem hc.2 hb),?_⟩
  apply smul_right_injective M h.prime.ne_zero
  change t • (u+v) = t • x
  rw [smul_add,hu,hv,←add_assoc,sub_add_cancel,hab]

end d1red

end
end SharpPeriods.BoundaryFlag
