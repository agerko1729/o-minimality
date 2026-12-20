module

public import PeriodDeligneComplex.Levels

@[expose] public section

/-! # Identification of the last term with cohomology of the original complex -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComplex
open Deligne AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P : Grade C} {Q : Grade D}

namespace Face

variable (H : Face P) (k : ℕ)

def z : H.base.cycles k →ₗ[ℂ] C.Z := (H.base.cycles k).subtype.codRestrict _ (H.closed k)

def a : H.base.cycles k →ₗ[ℂ] P.H k := (P.at' k).comp (C.cls.comp (H.z k))
theorem a_val (v : H.base.cycles k) : (H.a k v).val = C.cls (H.z k v) :=
  congrArg C.cls (Subtype.ext (H.base.degree k v))

def arrow : H.base.coh k →ₗ[ℂ] P.H k :=
  (H.base.boundaries k).liftQ (H.a k) (by
    intro v hv
    obtain ⟨y,_,he⟩ := (H.base.null k v).mp ((Submodule.Quotient.mk_eq_zero _).mpr hv)
    apply Subtype.ext
    rw [H.a_val]; exact (C.exact _).mpr ⟨y,(sub_eq_zero.mp he).symm⟩)
theorem eqn (v : H.base.cycles k) : H.arrow k (H.base.cls k v) = H.a k v := rfl

variable {H}
theorem bijective (e : H.v=⊤) : Bijective (H.arrow k) := by
  constructor
  · refine LinearMap.ker_eq_bot.mp (bot_unique ?_)
    intro v hv
    obtain ⟨x,rfl⟩ := H.base.onto k v
    change H.a k x=0 at hv
    have hx := congrArg Subtype.val hv
    rw [H.a_val] at hx
    obtain ⟨y,hy⟩ := (C.exact (H.z k x)).mp hx
    exact (H.base.null k x).mpr ⟨y,by rw [e];exact Submodule.mem_top,sub_eq_zero.mpr hy.symm⟩
  intro v
  obtain ⟨x,hx⟩ := C.onto v.val
  let t := H.base.lift k (P.part k x.val) (by rw [e];exact Submodule.mem_top)
    (P.cycle k _ x.prop) (P.idem k _)
  refine ⟨H.base.cls k t,Subtype.ext ?_⟩
  rw [H.eqn,H.a_val]
  change C.cls (P.z k x)=v.val
  rw [← P.cls,hx,(P.mem _ _).mp v.prop]

abbrev iso (e : H.v=⊤) := LinearEquiv.ofBijective (H.arrow k) (bijective k e)

def «on» (H : Face P) (k : ℕ) : Submodule ℂ (P.H k) := (H.arrow k).range

theorem member (v : P.H k) : v∈H.on k ↔
    ∃z:C.Z,P.part k z.val=z.val ∧ z.val∈H.v ∧ C.cls z=v.val := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨u,rfl⟩ := H.base.onto k x
    exact ⟨H.z k u,H.base.degree k u,H.base.high k u,(H.a_val k u).symm⟩
  rintro ⟨x,hg,hv,he⟩
  let u := H.base.lift k x.val hv x.prop hg
  exact ⟨H.base.cls k u,Subtype.ext ((H.a_val _ _).trans he)⟩

theorem hodge (F : Filtration P) (j : ℤ) : (step F j).on k = F.on k j := by
  ext v;rw [member,F.mem];rfl

theorem image (e : H.v=⊤) (L : Face P) :
    (H.base.image k L.v).map (H.arrow k) = L.on k := by
  ext v
  rw [member]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨H.z k x,H.base.degree k x,hx,(H.a_val k x).symm⟩
  rintro ⟨x,hg,hx,he⟩
  let u := H.base.lift k x.val (by rw [e];exact Submodule.mem_top) x.prop hg
  exact ⟨_,⟨u,hx,rfl⟩,Subtype.ext ((H.a_val _ _).trans he)⟩

end Face

end SharpPeriods.DeligneComplex


end

/-! ## Comparison by a real isomorphism -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComplex
open Deligne AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P : Grade C} {Q : Grade D}

variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {J : Conjugation V} {K : Conjugation U}
  {F : ℤ → Submodule ℂ V} {G : ℤ → Submodule ℂ U}
  {hf : Antitone F} {hg : Antitone G} {e : V ≃ₗ[ℂ] U}

theorem identifies (h : J.Real K e.toLinearMap) (m : ∀ p,(F p).map e.toLinearMap = G p) :
    (J.flags F hf).Identifies (K.flags G hg) e := by
  have mem (p : ℤ) (x : V) : e x ∈ G p ↔ x ∈ F p := by
    rw [← m]
    exact ⟨by rintro ⟨y,hy,he⟩; exact e.injective he ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩
  rintro (_|_) p x
  · exact mem p x
  change K.bar (e.toLinearMap x) ∈ G p ↔ J.bar x ∈ F p
  rw [← h x]
  exact mem p _

namespace Levels
variable {T : Levels P} {R : T.Reality} {F : Filtration P} {b : ℤ} {l : ℕ}

def conjugation (R : T.Reality) (h : (T.W l).v=⊤) (k : ℕ) :=
  (R.stage l k).transfer (Face.iso k h)

abbrev flags (R : T.Reality) (F : Filtration P) (h : (T.W l).v=⊤) (k : ℕ) :=
  (conjugation R h k).flags (F.on k) (F.mono k)

abbrev onWeight (T : Levels P) (k : ℕ) (i : ℕ) := (T.W i).on k

theorem Hypotheses.strict_total (hyp : Hypotheses R F b l) (e : (T.W l).v=⊤) : F.Strict := by
  apply (strict_iff F).mp
  have h := (hyp.result l le_rfl).strict
  unfold stage Band.Strict at h
  change ∀ k p x, x∈(T.W l).v → proj P k x=x → C.d x∈F.sub p ⊔ ⊥ →
    ∃ y∈(T.W l).v,y∈F.sub p ∧ proj P k y=y ∧ C.d x-C.d y∈(⊥ : Submodule ℂ C.E) at h
  rw [e] at h
  exact h

theorem Hypotheses.mixed (hyp : Hypotheses R F b l) (h : (T.W l).v=⊤) (k : ℕ) :
    (flags R F h k).Mixed (T.onWeight k) (k+b) l := by
  have hd : (stageFlags R F l k).Identifies (flags R F h k) (Face.iso k h) :=
    identifies ((R.stage l k).real_transfer (Face.iso k h)) (fun p =>
      (Face.image k h (Face.step F p)).trans (Face.hodge k F p))
  exact ((hyp.result l le_rfl).mixed k).move hd (fun i _ => Face.image k h (T.W i))

end Levels

end SharpPeriods.DeligneComplex


end

/-! ## Degeneration of the weight filtration after the first differential -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComplex
open Deligne AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P : Grade C} {Q : Grade D}

namespace Levels
variable {T : Levels P} {R : T.Reality} {F : Filtration P} {b : ℤ} {l : ℕ}
  (h : Hypotheses R F b l)
include h

theorem Hypotheses.lower {i j : ℕ} (hj : j < i) (hi : i<l) (k : ℤ)
    {x : C.E} (hx : x∈(T.W (i+1)).v) (hg : proj P k x=x) (hd : C.d x∈(T.W j).v) :
    ∃ y∈(T.W i).v,proj P k y=y ∧ C.d y=C.d x := by
  let c := connecting (T.W i) (T.W (i+1)) k (k+1) rfl
  let z := (T.layer i).lift k x hx (T.mono hj.le hd) hg
  have he := ((h.result i hi.le).connect (h.pure i hi) k (k+1) rfl).2 j hj
  have ht : (T.stage i).cls (k+1) (c.z z)=0 :=
    Submodule.disjoint_def.mp he _ ⟨c.z z,hd,rfl⟩ ⟨(T.layer i).cls k z,rfl⟩
  exact (T.W i).primitive (k+1) (c.z z) rfl ht

/-- A boundary in W j has its primitive in W (j+1). This is the
boundary criterion for degeneration of the weight spectral sequence at E₂. -/
theorem Hypotheses.weight_boundary {i j : ℕ} (hi : i ≤ l) (k : ℤ)
    {x : C.E} (hx : x∈(T.W i).v) (hg : proj P k x=x) (hd : C.d x∈(T.W j).v) :
    ∃ y∈(T.W (j+1)).v,proj P k y=y ∧ C.d y=C.d x := by
  induction i generalizing x with
  | zero => exact ⟨x,T.mono (by omega) hx,hg,rfl⟩
  | succ i ih =>
    by_cases hj : j < i
    · obtain ⟨v,hv,gv,dv⟩ := h.lower hj hi k hx hg hd
      obtain ⟨w,hw,gw,dw⟩ := ih (by omega) hv gv (dv.symm ▸ hd)
      exact ⟨w,hw,gw,dw.trans dv⟩
    exact ⟨x,T.mono (by omega) hx,hg,rfl⟩

theorem Hypotheses.both {j : ℕ} (hj : j<l) (k p : ℤ) {x : C.E}
    (hx : x∈(T.W l).v) (hg : proj P k x=x) (hd : C.d x∈(T.W j).v) (hf : C.d x∈F.sub p) :
    ∃ y∈(T.W (j+1)).v,y∈F.sub p ∧ proj P k y=y ∧ C.d y=C.d x := by
  obtain ⟨v,hv,gv,dv⟩ := h.weight_boundary le_rfl k hx hg hd
  obtain ⟨w,hw,fw,gw,dw⟩ := (Face.strict_iff F _).mp (h.result (j+1) hj).strict k p v hv gv (dv.symm ▸ hf)
  exact ⟨w,hw,fw,gw,dw.trans dv⟩

end Levels

end SharpPeriods.DeligneComplex
