module

public import PeriodRationalMorphism.Sections

@[expose] public section

/-!
# Every isomorphism of the solution sheaves is algebraic
-/

namespace SharpPeriods.RationalMorphism

open Set Function Filter AlgebraicBundle RationalEtale RationalTransport

set_option autoImplicit false

noncomputable section

/-!
## The action of a bundle morphism on the complex duals
-/

section mDual

open CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
variable {U : X.left.Opens}
variable (f : N ⟶ M)

def sections (U : X.left.Opens) : Γ(N,U) →ₗ[Γ(X.left,U)] Γ(M,U) := (f.val.app (.op U)).hom

theorem restrict {V : X.left.Opens} (i : V ≤ U) (a : Γ(N,U)) :
    sections f V (Stalk.cut N i a) = Stalk.cut M i (sections f U a) :=
  ConcreteCategory.congr_hom (f.val.naturality (homOfLE i).op) a

def Applies {x : Schemes.Point X} (a : Dual M x) (b : Dual N x) :=
  ∀ U : X.left.Opens, Schemes.origin x ∈ U → ∀ v : Γ(N,U), a.eval (sections f U v) = b.eval v

variable {x : Schemes.Point X}

theorem dual_chart (a : Dual M x) (C : Chart N) (hx : x ∈ Op.locus C.U) :
    ∃ b, Applies f a b := by
  let g := fun i => a.eval (sections f C.U.val (C.frame i))
  let b := Dual.extend C.U hx C.basis g
  have hb (i) : b.eval (C.frame i) = g i := congrFun (Dual.vec_extend C.U hx C.basis g) i
  refine ⟨b,fun V hv v => ?_⟩
  obtain ⟨W,hw,hi⟩ := Op.neighborhood (V ⊓ C.U.val) (Schemes.origin x) ⟨hv,hx⟩
  let j := hi.trans inf_le_left
  let k := hi.trans inf_le_right
  let E := C.basis.frame k
  have he (i) : a.eval (sections f W.val (E i)) = b.eval (E i) := by
    have he' : Stalk.cut N k (C.frame i) = E i := C.basis.res le_rfl k i
    rw [← he',restrict,a.restrict _ hw,b.restrict _ hw,hb]
  rw [← a.restrict j hw,← b.restrict j hw,← restrict,← E.sum_repr (Stalk.cut N j v)]
  simp only [map_sum,map_smul]
  rw [a.linear W hw,b.linear W hw]
  exact Finset.sum_congr rfl (fun i _ => congrArg (_ * ·) (he i))

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]

theorem dual_exists (a : Dual M x) : ∃ b, Applies f a b := by
  obtain ⟨C,hc⟩ := neighborhood N x
  exact dual_chart f a C hc

theorem dual_unique {a : Dual M x} {b c : Dual N x} (hb : Applies f a b) (hc : Applies f a c) : b = c := by
  obtain ⟨C,hx⟩ := neighborhood N x
  apply (C.linear x hx).injective
  exact funext fun i => (hb _ hx (C.frame i)).symm.trans (hc _ hx (C.frame i))

end mDual

/-!
## Full faithfulness of passage to local solutions
-/

section mFaith

open CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
variable {U : X.left.Opens}
variable {e : Family M N} {f : N ⟶ M} {F : Connection M} {G : Connection N}

theorem Realizes.preserves (hr : Realizes e f) (h : Flat F G f) : Preserves F G e := by
  intro O _ w hw
  have ev {n} (p : SharpLN.LN.Space n → Schemes.Point X) (x) (hp : Probe p x)
      (U : Op X) (hu : p x ∈ Op.locus U) (a : Op.sections U N) :
      (fun z => (e (p z) (w (p z))).eval a) =ᶠ[𝓝 x] fun z => (w (p z)).eval (f.app U.val a) :=
    (hp.continuous.eventually ((Op.open_locus U).eventually_mem hu)).mono (fun y hy => (hr _ _ _ hy _).symm)
  constructor
  · intro _ p x hp hx U hu a
    exact (hw.analytic p x hp hx U hu _).congr (ev p x hp U hu a).symm
  intro _ p x hp hx U hu v d hd a
  rw [(ev p x hp U hu a).fderiv_eq,hw.rule p x hp hx U hu v d hd,h U d a,hr U.val _ _ hu]

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]

def dual (f : N ⟶ M) : Family M N := fun x =>
  { toFun := fun a => (dual_exists f a).choose
    map_add' a b := by
      refine dual_unique _ (dual_exists f _).choose_spec (fun U hx v => ?_)
      have h := congrArg₂ (· + ·) ((dual_exists f a).choose_spec U hx v) ((dual_exists f b).choose_spec U hx v)
      simp only [Dual.eq_germ _ _ hx,LinearMap.add_apply] at h ⊢
      exact h
    map_smul' c a := by
      refine dual_unique _ (dual_exists f _).choose_spec (fun U hx v => ?_)
      have h := congrArg (c • ·) ((dual_exists f a).choose_spec U hx v)
      simp only [Dual.eq_germ _ _ hx,LinearMap.smul_apply] at h ⊢
      exact h }

theorem dual_realizes (f : N ⟶ M) : Realizes (dual f) f :=
  fun U v _ hx a => (dual_exists f a).choose_spec U hx v

theorem Realizes.dual (h : Realizes e f) : dual f = e := by
  funext x
  apply LinearMap.ext
  intro v
  exact dual_unique f (dual_exists f v).choose_spec (fun U hx a => h U a x hx v)

variable [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem flat_iff : Flat F G f ↔ Preserves F G (dual f) :=
  ⟨(dual_realizes f).preserves,(dual_realizes f).flat⟩

theorem fully_faithful (hf : DefinableFrames F) (hg : DefinableFrames G) :
    Bijective (fun f : {f : N ⟶ M // Flat F G f} =>
      (⟨dual f.val,flat_iff.mp f.prop⟩ : {e : Family M N // Preserves F G e})) := by
  constructor
  · intro a b h
    have he : dual a.val = dual b.val := congrArg Subtype.val h
    exact Subtype.ext ((he ▸ dual_realizes a.val).unique (dual_realizes b.val))
  rintro ⟨e,h⟩
  obtain ⟨f,hr,_⟩ := realize (on_scheme e h hf hg)
  exact ⟨⟨f,hr.flat h⟩,Subtype.ext hr.dual⟩

end mFaith

/-!
## Every isomorphism of the solution sheaves is algebraic
-/

section mIso

open CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
variable {U : X.left.Opens}
variable {J : X.left.Modules} {f : N ⟶ M} {g : J ⟶ N} {e : Family M N} {a : Family N J}

theorem Realizes.comp (he : Realizes e f) (ha : Realizes a g) :
    Realizes (fun x => (a x).comp (e x)) (g ≫ f) :=
  fun V v x hx w => (he V _ x hx w).trans (ha V v x hx (e x w))

variable [AlgebraicGeometry.Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
variable [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
variable {F : Connection M} {G : Connection N} (b : RationalTransport.Iso F G)

def Identifies (A : N ≅ M) :=
  Realizes (fun x => (b.equiv x).toLinearMap) A.hom ∧
  Realizes (fun x => (b.equiv x).symm.toLinearMap) A.inv

omit [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N] in
theorem inverse_comp (f : N ⟶ M) (g : M ⟶ N)
    (hf : Realizes (fun x => (b.equiv x).toLinearMap) f)
    (hg : Realizes (fun x => (b.equiv x).symm.toLinearMap) g) :
    g ≫ f = 𝟙 M := by
  apply (hf.comp hg).unique
  intro V v x hx w
  change w.eval v = ((b.equiv x).symm (b.equiv x w)).eval v
  rw [LinearEquiv.symm_apply_apply]

theorem iso (hf : DefinableFrames F) (hg : DefinableFrames G) :
    ∃! A : N ≅ M, Identifies b A ∧ Flat F G A.hom ∧ Flat G F A.inv := by
  obtain ⟨f,ha,_⟩ := realize (on_scheme _ b.flat hf hg)
  obtain ⟨g,hc,_⟩ := realize (on_scheme _ b.symm.flat hg hf)
  let A : N ≅ M := ⟨f,g,inverse_comp b.symm g f hc ha,inverse_comp b f g ha hc⟩
  refine ⟨A,⟨⟨ha,hc⟩,ha.flat b.flat,hc.flat b.symm.flat⟩,fun B hB => ?_⟩
  exact CategoryTheory.Iso.ext (hB.1.1.unique ha)

theorem regular_iso (hf : Rational F) (hg : RegularSingular G) :
    ∃! A : N ≅ M, Identifies b A ∧ Flat F G A.hom ∧ Flat G F A.inv :=
  iso b (hf.frames F) (b.frames hf hg)

end mIso

end
end SharpPeriods.RationalMorphism
