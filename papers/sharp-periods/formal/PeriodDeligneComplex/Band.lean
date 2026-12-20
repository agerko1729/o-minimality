module

public import PeriodDeligne

@[expose] public section

/-! # Cohomology between two weight steps -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComplex
open Deligne AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P : Grade C} {Q : Grade D}

/-- Negative degrees are zero. This makes the two ends of the long exact sequence uniform. -/
def proj (P : Grade C) : ℤ → Module.End ℂ C.E
  | .ofNat k => P.part k
  | .negSucc _ => 0

theorem idem (P : Grade C) (k : ℤ) (v) : proj P k (proj P k v) = proj P k v := by
  cases k
  · exact P.idem _ _
  rfl

theorem up (P : Grade C) (k : ℤ) (v) : C.d (proj P k v) = proj P (k+1) (C.d v) := by
  rcases k with k | (_|k)
  · exact P.succ _ _
  · change C.d 0 = P.part 0 _
    rw [map_zero,P.zero]
  rw [show Int.negSucc (k+1)+1=Int.negSucc k by omega]
  exact map_zero _

structure Face (P : Grade C) where
  v : Submodule ℂ C.E
  proj : ∀ k, v ≤ v.comap (proj P k)
  diff : v ≤ v.comap C.d

namespace Face

def bot (P : Grade C) : Face P := ⟨⊥,fun _ => bot_le,bot_le⟩
def top (P : Grade C) : Face P := ⟨⊤,fun _ _ _ => Submodule.mem_top,fun _ _ => Submodule.mem_top⟩
def step (F : Filtration P) (p : ℤ) : Face P :=
  ⟨F.sub p, by rintro (k|k); exact F.part k p; exact fun _ _ => (F.sub p).zero_mem, F.diff p⟩
end Face

/-- A subquotient. With nested endpoints this is the complex hi / lo. -/
structure Band (P : Grade C) where
  lo : Face P
  hi : Face P

abbrev Face.base (H : Face P) : Band P := ⟨.bot P,H⟩
abbrev Face.grade (H L : Face P) : Band P := ⟨L,H⟩

namespace Band
variable (B : Band P) (k : ℤ)

def cycles : Submodule ℂ C.E := B.hi.v ⊓ B.lo.v.comap C.d ⊓ (proj P k).range
def boundaries : Submodule ℂ (B.cycles k) :=
  (B.lo.v ⊔ B.hi.v.map C.d).comap (B.cycles k).subtype
abbrev coh := ↥(B.cycles k) ⧸ B.boundaries k
abbrev cls := (B.boundaries k).mkQ
theorem onto : Surjective (B.cls k) := (B.boundaries k).mkQ_surjective

theorem high (x : B.cycles k) : x.val ∈ B.hi.v := x.prop.1.1
theorem low (x : B.cycles k) : C.d x.val ∈ B.lo.v := x.prop.1.2
theorem degree (x : B.cycles k) : proj P k x.val = x.val := by
  obtain ⟨v,hv⟩ := x.prop.2
  rw [← hv,idem]

def lift (x : C.E) (hx : x ∈ B.hi.v) (hl : C.d x ∈ B.lo.v)
    (hk : proj P k x = x) : B.cycles k := ⟨x,⟨hx,hl⟩,x,hk⟩

theorem equal (x y : B.cycles k) : B.cls k x = B.cls k y ↔
    ∃ z ∈ B.hi.v,x.val-y.val-C.d z ∈ B.lo.v := by
  rw [show B.cls k x = B.cls k y ↔ x-y ∈ B.boundaries k from Submodule.Quotient.eq _]
  change x.val-y.val ∈ B.lo.v ⊔ B.hi.v.map C.d ↔ _
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨v,hv,_,⟨z,hz,rfl⟩,e⟩
    exact ⟨z,hz,by rw [← e,add_sub_cancel_right]; exact hv⟩
  rintro ⟨z,hz,h⟩
  exact ⟨_,h,_,⟨z,hz,rfl⟩,sub_add_cancel ..⟩

theorem null (x : B.cycles k) : B.cls k x = 0 ↔ ∃ z ∈ B.hi.v,x.val-C.d z ∈ B.lo.v := by
  simpa only [map_zero,Submodule.coe_zero,sub_zero] using B.equal k x 0

def image (M : Submodule ℂ C.E) : Submodule ℂ (B.coh k) :=
  (M.comap (B.cycles k).subtype).map (B.cls k)

theorem mem (M : Submodule ℂ C.E) (v : B.coh k) :
    v ∈ B.image k M ↔ ∃ x : B.cycles k, x.val ∈ M ∧ B.cls k x = v := Iff.rfl

theorem mono : Monotone (B.image k) := fun _ _ h => Submodule.map_mono (Submodule.comap_mono h)
theorem first : B.image k ⊥ = ⊥ := by
  apply bot_unique
  rintro _ ⟨x,hx,rfl⟩
  rw [show x=0 from Subtype.ext hx,map_zero]
  exact Submodule.zero_mem _
theorem last : B.image k B.hi.v = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨v,rfl⟩ := B.onto k x
  exact ⟨v,B.high k v,rfl⟩

abbrev Hodge (F : Filtration P) (p : ℤ) := B.image k (F.sub p)
theorem down (F : Filtration P) : Antitone (B.Hodge k F) := fun _ _ h => B.mono k (F.down h)
abbrev flags (F : Filtration P) (J : Conjugation (B.coh k)) := J.flags (B.Hodge k F) (B.down k F)

end Band

end SharpPeriods.DeligneComplex


end

/-! ## Maps on cohomology and connecting homomorphisms -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComplex
open Deligne AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P : Grade C} {Q : Grade D}

namespace Band
variable (B : Band P) (T : Band Q) (k m : ℤ)
  {σ : ℂ →+* ℂ} (f : C.E →ₛₗ[σ] D.E)

/-- A semilinear map on representatives inducing a map of subquotient cohomology. -/
structure Action : Prop where
  cycle : B.cycles k ≤ (T.cycles m).comap f
  exact : B.lo.v ⊔ B.hi.v.map C.d ≤ (T.lo.v ⊔ T.hi.v.map D.d).comap f

namespace Action
variable {B T k m f} (h : Action B T k m f)
def z : B.cycles k →ₛₗ[σ] T.cycles m := f.restrict (fun _ hv => h.cycle hv)
def map : B.coh k →ₛₗ[σ] T.coh m :=
  (B.boundaries k).mapQ (T.boundaries m) h.z (fun _ he => h.exact he)
theorem cls (x : B.cycles k) : h.map (B.cls k x) = T.cls m (h.z x) := rfl
theorem image {M : Submodule ℂ C.E} {N : Submodule ℂ D.E} (e : M ≤ N.comap f) :
    B.image k M ≤ (T.image m N).comap h.map := by
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨h.z v,e hv,rfl⟩
end Action

theorem action (hi : B.hi.v ≤ T.hi.v.comap f) (lo : B.lo.v ≤ T.lo.v.comap f)
    (hg : ∀ x,proj Q m (f x) = f (proj P k x)) (hd : ∀ x,D.d (f x) = f (C.d x)) :
    B.Action T k m f where
  cycle x hx := by
    obtain ⟨u,hu⟩ := hx.2
    exact ⟨⟨hi hx.1.1, by change D.d (f x) ∈ T.lo.v; rw [hd]; exact lo hx.1.2⟩,
      f u,by rw [hg,hu]⟩
  exact := by
    refine sup_le (fun _ h => Submodule.mem_sup_left (lo h)) ?_
    rintro _ ⟨v,hv,rfl⟩
    exact Submodule.mem_sup_right ⟨_,hi hv,hd v⟩
end Band

variable {L H : Face P} (e : L.v ≤ H.v) (j k : ℤ)

include e in
theorem inclusion : L.base.Action H.base k k LinearMap.id :=
  Band.action _ _ _ _ _ e bot_le (fun _ => rfl) (fun _ => rfl)
theorem restriction (L H : Face P) (k : ℤ) : H.base.Action (H.grade L) k k LinearMap.id :=
  Band.action _ _ _ _ _ le_rfl bot_le (fun _ => rfl) (fun _ => rfl)
theorem connecting (L H : Face P) (j k : ℤ) (eq : j+1=k) :
    (H.grade L).Action L.base j k C.d where
  cycle x hx := by
    obtain ⟨u,hu⟩ := hx.2
    exact ⟨⟨hx.1.2,C.square _⟩,C.d u,by rw [← eq,← up,hu]⟩
  exact := by
    refine sup_le (fun _ h => Submodule.mem_sup_right ⟨_,h,rfl⟩) ?_
    rintro _ ⟨u,_,rfl⟩
    change C.d (C.d u) ∈ L.base.lo.v ⊔ L.v.map C.d
    rw [C.square]; exact Submodule.zero_mem _

abbrev inc := (inclusion e k).map
abbrev res (L H : Face P) (k : ℤ) := (restriction L H k).map
abbrev conn (L H : Face P) (j k : ℤ) (eq : j+1=k) := (connecting L H j k eq).map

theorem inc_image (M : Submodule ℂ C.E) (hm : M ≤ L.v) :
    H.base.image k M = (L.base.image k M).map (inc e k) := by
  apply le_antisymm _ (Submodule.map_le_iff_le_comap.mpr ((inclusion e k).image le_rfl))
  rintro _ ⟨v,hv,rfl⟩
  let u := L.base.lift k v.val (hm hv) (H.base.low k v) (H.base.degree k v)
  exact ⟨_,⟨u,hv,rfl⟩,rfl⟩

end SharpPeriods.DeligneComplex


end

/-! ## Homogeneous boundaries -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComplex
open Deligne AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P : Grade C} {Q : Grade D}

namespace Band
variable (B : Band P) (j k : ℤ) (e : j+1=k)
include e

theorem exact_hom (x : B.cycles k) (h : B.cls k x=0) :
    ∃ z ∈ B.hi.v,proj P j z=z ∧ x.val-C.d z ∈ B.lo.v := by
  obtain ⟨v,hv,h'⟩ := (B.null k x).mp h
  refine ⟨proj P j v,B.hi.proj j hv,idem ..,?_⟩
  have hh : proj P k (x.val-C.d v) ∈ B.lo.v := B.lo.proj k h'
  rw [map_sub,B.degree k x] at hh
  rw [up,e]
  exact hh

theorem same (x y : B.cycles k) (h : B.cls k x=B.cls k y) :
    ∃ z ∈ B.hi.v,proj P j z=z ∧ (x.val-y.val)-C.d z ∈ B.lo.v :=
  B.exact_hom j k e (x-y) (by rw [map_sub,h,sub_self])

end Band

namespace Face
variable (H : Face P) (k : ℤ)

theorem closed (x : H.base.cycles k) : C.d x.val = 0 := H.base.low k x
theorem primitive (x : H.base.cycles k) {j : ℤ} (e : j+1=k) (h : H.base.cls k x=0) :
    ∃ z ∈ H.v,DeligneComplex.proj P j z=z ∧ C.d z = x.val := by
  obtain ⟨v,hv,hd,h'⟩ := H.base.exact_hom j k e x h
  exact ⟨v,hv,hd,(sub_eq_zero.mp h').symm⟩

theorem equal (x y : H.base.cycles k) :
    H.base.cls k x = H.base.cls k y ↔ ∃ z∈H.v,x.val-y.val=C.d z := by
  rw [H.base.equal]
  exact ⟨by rintro ⟨z,hz,h⟩;exact ⟨z,hz,sub_eq_zero.mp h⟩,
    by rintro ⟨z,hz,h⟩;exact ⟨z,hz,sub_eq_zero.mpr h⟩⟩
end Face

end SharpPeriods.DeligneComplex


end

/-! ## The long exact sequence of cohomology for a weight step -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComplex
open Deligne AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P : Grade C} {Q : Grade D}

variable {L H : Face P} (e : L.v ≤ H.v) (j k : ℤ) (hp : j+1=k)
theorem left_exact : (inc e k).ker = (conn L H j k hp).range := by
  apply le_antisymm
  · intro v hv
    obtain ⟨x,rfl⟩ := L.base.onto k v
    obtain ⟨y,hy,hg,hd⟩ := H.primitive k ((inclusion e k).z x) hp hv
    change C.d y = x.val at hd
    let z := (H.grade L).lift j y hy (hd.symm ▸ L.base.high k x) hg
    exact ⟨(H.grade L).cls j z,congrArg (L.base.cls k) (Subtype.ext hd)⟩
  rintro v ⟨t,rfl⟩
  obtain ⟨z,rfl⟩ := (H.grade L).onto j t
  exact (H.base.null k _).mpr ⟨z.val,(H.grade L).high j z,sub_self _⟩

theorem center_exact : (res L H k).ker = (inc e k).range := by
  apply le_antisymm
  · intro v hv
    obtain ⟨x,rfl⟩ := H.base.onto k v
    obtain ⟨y,hy,hg,hd⟩ := (H.grade L).exact_hom (k-1) k (by omega) ((restriction L H k).z x) hv
    change x.val - C.d y ∈ L.v at hd
    have hd' : C.d (x.val-C.d y)=0 := by rw [map_sub,H.closed,C.square,sub_self]
    have hdeg : proj P k (x.val-C.d y)=x.val-C.d y := by
      have ec := up P (k-1) y
      rw [hg,sub_add_cancel] at ec
      rw [map_sub,H.base.degree,← ec]
    let z := L.base.lift k (x.val-C.d y) hd hd' hdeg
    refine ⟨L.base.cls k z,((H.equal k _ _).mpr ⟨y,hy,?_⟩).symm⟩
    change x.val - (x.val-C.d y) = C.d y
    abel
  rintro v ⟨t,rfl⟩
  obtain ⟨x,rfl⟩ := L.base.onto k t
  apply ((H.grade L).null k _).mpr
  exact ⟨0,H.v.zero_mem,by rw [map_zero,sub_zero];exact L.base.high k x⟩

include e in
theorem right_exact : (conn L H j k hp).ker = (res L H j).range := by
  apply le_antisymm
  · intro v hv
    obtain ⟨x,rfl⟩ := (H.grade L).onto j v
    obtain ⟨y,hy,hg,hd⟩ := L.primitive k ((connecting L H j k hp).z x) hp hv
    change C.d y = C.d x.val at hd
    let z := H.base.lift j (x.val-y) (H.v.sub_mem ((H.grade L).high j x) (e hy))
      (by rw [map_sub,hd,sub_self];exact Submodule.zero_mem _) (by rw [map_sub,(H.grade L).degree,hg])
    refine ⟨H.base.cls j z,(((H.grade L).equal j _ _).mpr ⟨0,H.v.zero_mem,?_⟩).symm⟩
    change x.val-(x.val-y)-C.d 0 ∈ L.v
    rw [map_zero,sub_zero,sub_sub_cancel];exact hy
  rintro v ⟨t,rfl⟩
  obtain ⟨x,rfl⟩ := H.base.onto j t
  exact (congrArg (L.base.cls k) (show (connecting L H j k hp).z ((restriction L H j).z x)=0
    from Subtype.ext (H.closed j x))).trans (map_zero _)

end SharpPeriods.DeligneComplex
