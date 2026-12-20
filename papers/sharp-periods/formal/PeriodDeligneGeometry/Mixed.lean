module

public import PeriodDeligneRational

@[expose] public section

/-! # Mixed Hodge structures with integer-indexed filtrations on a full lattice -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGeometry
open Deligne DeligneComplex DeligneDiagram AlgebraicBundleDiagram
open Hodge RationalHodge
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {L : Set V} {K : Set U}

structure Opposed (X : Deligne.Flags V) (W : ℤ → Submodule ℂ V) (n : ℤ) : Prop where
  spans : ∀ s p,W n ≤ (X.flag s p ⊓ W n) ⊔ (X.flag (!s) (n+1-p) ⊓ W n) ⊔ W (n-1)
  disjoint : ∀ s p,∀ x ∈ X.flag s p ⊓ W n,∀ y ∈ X.flag (!s) (n+1-p) ⊓ W n,
    x+y ∈ W (n-1) → x ∈ W (n-1)

theorem empty {X : Deligne.Flags V} {W : ℤ → Submodule ℂ V} {n : ℤ} (e : W n=W (n-1)) :
    Opposed X W n := ⟨fun _ _ => e.le.trans le_sup_right,fun _ _ _ hx _ _ _ => e ▸ hx.2⟩

/-- A mixed Hodge structure on the rational span of an integral lattice. -/
structure Mixed (L : Set V) where
  full : Full L
  W : ℤ → Submodule ℂ V
  F : ℤ → Submodule ℂ V
  up : Monotone W
  down : Antitone F
  bounds : (∃ i,W i=⊥) ∧ (∃ i,W i=⊤)
  ends : (∃ i,F i=⊤) ∧ (∃ i,F i=⊥)
  rational : ∀i,Rational L (W i)
  opposed : ∀i,Opposed ((Conjugation.lattice full).flags F down) W i

abbrev Mixed.flags (M : Mixed L) := (Conjugation.lattice M.full).flags M.F M.down

def cut (b : ℤ) (l : ℕ) (n : ℤ) := min (n+1-b).toNat l
theorem small (b : ℤ) (l : ℕ) (n : ℤ) : cut b l n ≤ l := min_le_right ..
theorem monotone (b : ℤ) (l : ℕ) : Monotone (cut b l) := fun _ _ h =>
  min_le_min_right l (Int.toNat_le_toNat (by omega))
theorem position (b : ℤ) (l i : ℕ) (hi : i ≤ l) : cut b l (b+i-1)=i := by
  unfold cut
  omega

def fromSteps (h : Full L) {F : ℤ → Submodule ℂ V} {d : Antitone F} {W : ℕ → Submodule ℂ V}
    {b : ℤ} {l : ℕ} (m : ((Conjugation.lattice h).flags F d).Mixed W b l)
    (r : ∀i≤l,Rational L (W i)) : Mixed L where
  full := h
  W n := W (cut b l n)
  F := F
  up _ _ e := m.mono (monotone b l e) (small ..)
  down := d
  bounds := ⟨⟨b+(0:ℕ)-1,by rw [position b l 0 (by omega),m.first]⟩,
    ⟨b+(l:ℤ)-1,by rw [position b l l le_rfl,m.last]⟩⟩
  ends := m.finite false
  rational _ := r _ (small ..)
  opposed n := by
    let i := cut b l (n-1)
    by_cases e : cut b l n=i
    · exact empty (congrArg W e)
    have hn : n=b+i := by dsimp [i,cut] at *; omega
    have he : cut b l n=i+1 := by dsimp [i,cut] at *;omega
    have hi : i < l := by have := small b l n;omega
    constructor
    · intro s p
      rw [he,show n+1-p=b+(i:ℤ)+1-p by omega]
      exact m.spans i hi s p
    intro s p
    rw [he,show n+1-p=b+(i:ℤ)+1-p by omega]
    exact m.disjoint i hi s p

namespace Mixed
variable (M : Mixed L)

abbrev step (b : ℤ) (i : ℕ) := M.W (b+i-1)
theorem steps (b : ℤ) (l : ℕ) (hb : M.W (b-1)=⊥) (hl : M.W (b+l-1)=⊤) :
    M.flags.Mixed (M.step b) b l := by
  refine ⟨Conjugation.finite M.ends,by simpa [step] using hb,hl,fun i _ => M.up (by omega),?_,?_⟩
  · intro i _ s p
    unfold step
    rw [show b+((i+1:ℕ):ℤ)-1=b+i by omega]
    exact (M.opposed _).spans s p
  intro i _ s p
  unfold step
  rw [show b+((i+1:ℕ):ℤ)-1=b+i by omega]
  exact (M.opposed _).disjoint s p

end Mixed

end SharpPeriods.DeligneGeometry


end

/-! ## Functoriality and independence under refinements -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGeometry
open Deligne DeligneComplex DeligneDiagram AlgebraicBundleDiagram
open Hodge RationalHodge
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {L : Set V} {K : Set U}

namespace Mixed
variable (M : Mixed L) (N : Mixed K) (f : V →ₗ[ℂ] U)

structure Maps : Prop where
  rational : MapsTo f L (fractions K)
  weight : ∀i,M.W i ≤ (N.W i).comap f
  hodge : ∀p,M.F p ≤ (N.F p).comap f

theorem window (n : ℤ) : ∃ (b : ℤ) (l i : ℕ), i ≤ l ∧ n=b+i-1 ∧
    M.flags.Mixed (M.step b) b l ∧ N.flags.Mixed (N.step b) b l := by
  obtain ⟨⟨a,ha⟩,⟨u,hu⟩⟩ := M.bounds
  obtain ⟨⟨c,hc⟩,⟨v,hv⟩⟩ := N.bounds
  let x := min n (min a c)
  let y := max n (max u v)
  have e : x≤n ∧ x≤a ∧ x≤c ∧ n≤y ∧ u≤y ∧ v≤y := by dsimp [x,y];omega
  let t := (y-x).toNat
  have he : x+1+t-1=y := by dsimp [t];omega
  refine ⟨x+1,t,(n-x).toNat,by dsimp [t];omega,by omega,M.steps _ _ ?_ ?_,N.steps _ _ ?_ ?_⟩
  · exact bot_unique ((M.up (by omega)).trans_eq ha)
  · exact top_unique (hu.ge.trans (M.up (by omega)))
  · exact bot_unique ((N.up (by omega)).trans_eq hc)
  exact top_unique (hv.ge.trans (N.up (by omega)))

variable {M N f} (h : M.Maps N f)
include h

theorem Maps.flags : M.flags.Maps N.flags f :=
  (show (Conjugation.lattice M.full).Real (Conjugation.lattice N.full) f from
    fun x => (RationalHodge.natural M.full N.full f h.rational x).symm).maps h.hodge

theorem Maps.joint (n p : ℤ) :
    (M.F p ⊓ M.W n).map f = (N.F p ⊓ N.W n) ⊓ f.range := by
  obtain ⟨b,l,i,hi,rfl,m,t⟩ := M.window N n
  have a : MixedStrictness.Preserves (m.opposed false) (t.opposed false) f :=
    ⟨fun _ _ => h.weight _,h.flags false,h.flags true⟩
  exact MixedStrictness.joint a i hi p

theorem Maps.strict (p : ℤ) : (M.F p).map f = N.F p ⊓ f.range ∧ (M.W p).map f = N.W p ⊓ f.range := by
  obtain ⟨b,l,i,hi,hp,m,t⟩ := M.window N p
  have a : MixedStrictness.Preserves (m.opposed false) (t.opposed false) f :=
    ⟨fun _ _ => h.weight _,h.flags false,h.flags true⟩
  exact ⟨MixedStrictness.hodge a p,hp.symm ▸ MixedStrictness.weight a i hi⟩

theorem Maps.identifies (e : Surjective f) (p : ℤ) :
    (M.F p).map f=N.F p ∧ (M.W p).map f=N.W p := by
  have ht := h.strict p
  rwa [LinearMap.range_eq_top.mpr e,inf_top_eq,inf_top_eq] at ht

omit h
theorem independent {M N : Mixed L} (w : ∀p,M.W p ≤ N.W p) (d : ∀p,M.F p ≤ N.F p) : M=N := by
  have a : M.Maps N LinearMap.id := ⟨fun _ hx => integral _ hx,w,d⟩
  have eq (p) : M.F p=N.F p ∧ M.W p=N.W p := by
    simpa only [Submodule.map_id] using a.identifies surjective_id p
  have ef := funext fun p => (eq p).1
  have ew := funext fun p => (eq p).2
  cases M;cases N;cases ef;cases ew;rfl

end Mixed

end SharpPeriods.DeligneGeometry


end

/-! ## Pure Hodge structures on the actual quotients of the weight filtration -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGeometry
open Deligne DeligneComplex DeligneDiagram AlgebraicBundleDiagram
open Hodge RationalHodge
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {L : Set V} {K : Set U}

namespace Mixed
variable (M : Mixed L) (n : ℤ)
abbrev prev := M.W (n-1)
abbrev gr := grade (M.prev n) (M.W n)
abbrev grL := graded (M.prev n) (M.W n) L
abbrev pr := (low (M.prev n) (M.W n)).mkQ
theorem gr_full : Full (M.grL n) := full_grade _ _ (M.up (by omega)) M.full (M.rational _) (M.rational _)
abbrev starGrade := Conjugation.lattice (M.gr_full n)
abbrev starHigh := Conjugation.lattice (quotient M.full _ (M.rational n)).1
theorem high (v : M.W n) : ((M.starHigh n).bar v).val=(Conjugation.lattice M.full).bar v.val :=
  (restricts M.full _ (M.rational n) v).symm
theorem equivariant (v : M.W n) : (M.starGrade n).bar (M.pr n v)=M.pr n ((M.starHigh n).bar v) :=
  induces M.full _ _ (M.up (by omega)) (M.rational (n-1)) (M.rational n) v

def grF (p : ℤ) : Submodule ℂ (M.gr n) := ((M.F p).comap (M.W n).subtype).map (M.pr n)
theorem decreasing : Antitone (M.grF n) := fun _ _ hp => Submodule.map_mono (Submodule.comap_mono (M.down hp))
abbrev induced := (M.starGrade n).flags (M.grF n) (M.decreasing n)
theorem criterion (s : Bool) (p : ℤ) (x : M.gr n) :
    x∈(M.induced n).flag s p ↔ ∃v:M.W n,v.val∈M.flags.flag s p ∧ M.pr n v=x := by
  cases s
  · rfl
  constructor
  · rintro ⟨v,hv,he⟩
    change M.pr n v=(M.starGrade n).bar x at he
    refine ⟨(M.starHigh n).bar v,?_,?_⟩
    · change (Conjugation.lattice M.full).bar ((M.starHigh n).bar v).val ∈ M.F p
      rw [M.high,Conjugation.invol]; exact hv
    rw [← M.equivariant,he,Conjugation.invol]
  rintro ⟨v,hv,rfl⟩
  change (M.starGrade n).bar (M.pr n v) ∈ M.grF n p
  rw [M.equivariant]
  refine ⟨(M.starHigh n).bar v,?_,rfl⟩
  change ((M.starHigh n).bar v).val∈ M.F p
  rw [M.high]; exact hv

theorem pure : (M.induced n).Pure n where
  finite := by
    apply Conjugation.finite
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := M.ends
    refine ⟨⟨a,?_⟩,⟨b,?_⟩⟩
    · rw [grF,ha,Submodule.comap_top,Submodule.map_top]
      exact LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)
    rw [grF,hb,Submodule.comap_bot,Submodule.ker_subtype,Submodule.map_bot]
  opposed s p := by
    constructor
    · apply Submodule.disjoint_def.mpr
      intro x hx hy
      obtain ⟨v,hv,rfl⟩ := (M.criterion n s p x).mp hx
      obtain ⟨u,hu,he⟩ := (M.criterion n _ _ _).mp hy
      have ht : v.val-u.val ∈ M.W (n-1) := (Submodule.Quotient.eq (low _ _)).mp he.symm
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact (M.opposed n).disjoint s p _ ⟨hv,v.prop⟩ (-u.val)
        (Submodule.neg_mem _ ⟨hu,u.prop⟩) (by rwa [← sub_eq_add_neg])
    apply codisjoint_iff_le_sup.mpr
    intro x _
    obtain ⟨v,rfl⟩ := (low (M.prev n) (M.W n)).mkQ_surjective x
    obtain ⟨w,hw,z,hz,e⟩ := Submodule.mem_sup.mp ((M.opposed n).spans s p v.prop)
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hw
    let a' : M.W n := ⟨a,ha.2⟩
    let b' : M.W n := ⟨b,hb.2⟩
    refine Submodule.mem_sup.mpr ⟨_,(M.criterion ..).mpr ⟨a',ha.1,rfl⟩,
      _,(M.criterion ..).mpr ⟨b',hb.1,rfl⟩,?_⟩
    rw [← map_add,eq_comm]
    apply (Submodule.Quotient.eq _).mpr
    change v.val-(a+b)∈M.W (n-1)
    rw [← e,add_sub_cancel_left]
    exact hz

end Mixed

end SharpPeriods.DeligneGeometry
