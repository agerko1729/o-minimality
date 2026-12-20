module

public import PeriodDeligneGeometry

@[expose] public section

/-! # Rational weights and conjugate complements -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneTate
open Deligne DeligneGeometry Hodge RationalHodge
variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V}

theorem generated {S : Set V} (e : S⊆L) : Rational L (Submodule.span ℂ S) := by
  let U := Submodule.span ℂ S
  let T := Submodule.span ℂ (within L U)
  have h : U≤T.map U.subtype := by
    apply Submodule.span_le.mpr
    intro v hv
    exact ⟨⟨v,Submodule.subset_span hv⟩,Submodule.subset_span (e hv),rfl⟩
  apply top_unique
  intro x _
  obtain ⟨v,hv,he⟩ := h x.prop
  exact (show v=x from Subtype.ext he) ▸ hv

theorem rational_bot : Rational L (⊥ : Submodule ℂ V) := by
  simpa only [Submodule.span_empty] using generated (empty_subset L)

theorem rational_top (h : Full L) : Rational L (⊤ : Submodule ℂ V) := by
  obtain ⟨m,B,rfl⟩ := h
  let A := (Pi.basisFun ℂ (Fin m)).map B
  rw [← A.span_eq]
  apply generated
  rintro _ ⟨i,rfl⟩
  exact ⟨Pi.basisFun ℤ (Fin m) i,congrArg B (integers_unit i)⟩

theorem stable (h : Full L) {W : Submodule ℂ V} (e : Rational L W) {x : V} (hx : x∈W) :
    conjugate h x∈W := by
  exact (restricts h W e ⟨x,hx⟩).symm ▸ Subtype.prop _

theorem barCompl (h : Full L) {W F : Submodule ℂ V} (e : Rational L W)
    (c : IsCompl W F) : IsCompl W (F.comap (conjugate h)) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hx hy
    apply (involution h).injective
    rw [map_zero]
    exact Submodule.disjoint_def.mp c.disjoint _ (stable h e hx) hy
  apply codisjoint_iff.mpr
  apply top_unique
  intro x _
  obtain ⟨u,hu,v,hv,hx⟩ := Submodule.mem_sup.mp (show conjugate h x∈W ⊔ F by rw [c.sup_eq_top];exact Submodule.mem_top)
  refine Submodule.mem_sup.mpr ⟨conjugate h u,stable h e hu,conjugate h v,?_,?_⟩
  · change conjugate h (conjugate h v)∈F
    rw [involution h]; exact hv
  rw [← map_add,hx,involution h]

end SharpPeriods.DeligneTate


end

/-! ## The mixed Hodge structure of complementary Tate flags -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneTate
open Deligne DeligneGeometry Hodge RationalHodge
variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V}

variable (W F : ℤ → Submodule ℂ V)

/-- The weight and Hodge filtrations on a mixed Tate object pair off
at opposite cuts. No complex conjugation enters this criterion. -/
structure Tate (L : Set V) : Prop where
  full : Full L
  rational : ∀n,Rational L (W n)
  up : Monotone W
  down : Antitone F
  bounds : (∃n,W n=⊥) ∧ (∃n,W n=⊤)
  even : ∀q,W (2*q+1)=W (2*q)
  compl : ∀p,IsCompl (W (2*p-1)) (F p)

variable {W F}
namespace Tate
variable (t : Tate W F L)
abbrev X := (Conjugation.lattice t.full).flags F t.down

theorem both (s p) : IsCompl (W (2*p-1)) (t.X.flag s p) := by
  cases s
  · exact t.compl p
  exact barCompl t.full (t.rational _) (t.compl p)

theorem upper (s : Bool) {q p : ℤ} (hp : p≤q) :
    W (2*q) ≤ (t.X.flag s p ⊓ W (2*q)) ⊔ W (2*q-1) := by
  intro x hx
  let c := t.both s p
  have e : x∈t.X.flag s p ⊔ W (2*p-1) := by rw [c.symm.sup_eq_top];exact Submodule.mem_top
  obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp e
  have g := t.up (show 2*p-1≤2*q-1 by omega) hv
  refine Submodule.mem_sup.mpr ⟨u,⟨hu,?_⟩,v,g,e⟩
  rw [eq_sub_of_add_eq e]
  exact (W _).sub_mem hx (t.up (by omega) g)

theorem lower (s : Bool) {q p : ℤ} (hp : q<p) {x : V} (hx : x∈t.X.flag s p ⊓ W (2*q)) : x=0 :=
  Submodule.disjoint_def.mp (t.both s p).disjoint x (t.up (by omega) hx.2) hx.1

theorem opposed (n : ℤ) : Opposed t.X W n := by
  obtain ⟨q,rfl|rfl⟩ : ∃q:ℤ,n=2*q+1 ∨ n=2*q := ⟨n/2,by omega⟩
  · exact empty (by rw [t.even,add_sub_cancel_right])
  constructor
  · intro s p
    by_cases hp : p≤q
    · exact (t.upper s hp).trans (sup_le_sup_right le_sup_left _)
    exact (t.upper (!s) (by omega)).trans (sup_le_sup_right le_sup_right _)
  intro s p x hx y hy h
  by_cases hp : p≤q
  · rwa [t.lower (!s) (by omega) hy,add_zero] at h
  rw [t.lower s (by omega) hx]
  exact Submodule.zero_mem _

include t in
theorem ends : (∃i,F i=⊤) ∧ (∃i,F i=⊥) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := t.bounds
  have e : W (2*(a/2)-1) = ⊥ := le_bot_iff.mp ((t.up (by omega)).trans ha.le)
  have f : W (2*(b/2+1)-1) = ⊤ := top_unique (hb.ge.trans (t.up (by omega)))
  have u := (t.compl (a/2)).sup_eq_top
  have v := (t.compl (b/2+1)).inf_eq_bot
  rw [e,bot_sup_eq] at u
  rw [f,top_inf_eq] at v
  exact ⟨⟨_,u⟩,⟨_,v⟩⟩

def mixed : Mixed L where
  full := t.full
  W := W
  F := F
  up := t.up
  down := t.down
  bounds := t.bounds
  ends := t.ends
  rational := t.rational
  opposed := t.opposed

theorem grade (q p : ℤ) :
    t.mixed.grF (2*q) p=if p≤q then ⊤ else ⊥ := by
  let M := t.mixed
  split_ifs with e
  · apply top_unique
    intro x _
    obtain ⟨y,rfl⟩ := (low (M.prev (2*q)) (M.W (2*q))).mkQ_surjective x
    obtain ⟨u,hu,v,hv,g⟩ := Submodule.mem_sup.mp (t.upper false e y.prop)
    let z : M.W (2*q) := ⟨u,hu.2⟩
    refine ⟨z,hu.1,?_⟩
    change M.pr (2*q) z = M.pr (2*q) y
    rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]
    change u-y.val ∈ W (2*q-1)
    rw [← g,show u-(u+v)= -v by abel];exact (W _).neg_mem hv
  apply le_bot_iff.mp
  rintro _ ⟨x,hx,rfl⟩
  have hx' : x=0 := Subtype.ext (t.lower false (q:=q) (p:=p) (by omega) ⟨hx,x.prop⟩)
  rw [hx',map_zero];exact Submodule.zero_mem _
end Tate

end SharpPeriods.DeligneTate


end

/-! ## Two-step Tate extensions -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneTate
open Deligne DeligneGeometry Hodge RationalHodge
variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V}

variable (U T : Submodule ℂ V)

def weight (n : ℤ) := if n<0 then ⊥ else if n≤1 then U else ⊤
def flag (p : ℤ) := if p≤0 then ⊤ else if p=1 then T else ⊥

theorem extension (h : Full L) (e : Rational L U) (g : IsCompl U T) :
    Tate (weight U) (flag T) L where
  full := h
  rational n := by
    unfold weight
    split_ifs
    · exact rational_bot
    · exact e
    exact rational_top h
  up a b c := by unfold weight;split_ifs <;> first | rfl | exact bot_le | exact le_top | omega
  down a b c := by unfold flag;split_ifs <;> first | rfl | exact bot_le | exact le_top | omega
  bounds := ⟨⟨-1,rfl⟩,⟨2,rfl⟩⟩
  even q := by unfold weight;split_ifs <;> first | rfl | omega
  compl p := by
    unfold weight flag
    split_ifs <;> first | exact g | exact isCompl_bot_top | exact isCompl_top_bot | omega

def mixed (h : Full L) (e : Rational L U) (g : IsCompl U T) : Mixed L :=
  (extension U T h e g).mixed

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] {K : Set Y}
  {U T} {U' T' : Submodule ℂ Y}
  (h : Full L) (e : Rational L U) (g : IsCompl U T)
  (h' : Full K) (e' : Rational K U') (g' : IsCompl U' T') (f : V →ₗ[ℂ] Y)

theorem maps (r : ∀v∈L,f v∈fractions K) (w : U≤U'.comap f) (d : T≤T'.comap f) :
    (mixed U T h e g).Maps (mixed U' T' h' e' g') f where
  rational := r
  weight n := by
    change weight U n≤(weight U' n).comap f
    unfold weight
    split_ifs
    · exact bot_le
    · exact w
    rw [Submodule.comap_top]
  hodge p := by
    change flag T p≤(flag T' p).comap f
    unfold flag
    split_ifs
    · rw [Submodule.comap_top]
    · exact d
    exact bot_le

end SharpPeriods.DeligneTate


end

/-! ## Characterization by the pure graded pieces -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneTate
open Deligne DeligneGeometry Hodge RationalHodge
variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V}

variable (M : Mixed L)
def graded := (∀q,M.W (2*q+1)=M.W (2*q)) ∧
  ∀q p,M.grF (2*q) p = if p≤q then ⊤ else ⊥

theorem pr_zero (n : ℤ) (x : M.W n) : M.pr n x=0 ↔ x.val∈M.W (n-1) := by
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  rfl

theorem take (g : graded M) (p n : ℤ) (h : n<2*p) : M.F p ⊓ M.W n≤M.W (n-1) := by
  obtain ⟨q,rfl|rfl⟩ : ∃q:ℤ,n=2*q+1 ∨ n=2*q := ⟨n/2,by omega⟩
  · rw [g.1,add_sub_cancel_right];exact inf_le_right
  intro x hx
  let z : M.W (2*q) := ⟨x,hx.2⟩
  apply (pr_zero M _ z).mp
  have e : M.pr (2*q) z∈M.grF (2*q) p := ⟨z,hx.1,rfl⟩
  rw [g.2,ite_eq_right (by omega)] at e
  exact e

theorem lift (g : graded M) (p n : ℤ) (h : 2*p≤n) : M.W n≤M.F p ⊔ M.W (n-1) := by
  obtain ⟨q,rfl|rfl⟩ : ∃q:ℤ,n=2*q+1 ∨ n=2*q := ⟨n/2,by omega⟩
  · rw [g.1,add_sub_cancel_right];exact le_sup_right
  intro x hx
  let z : M.W (2*q) := ⟨x,hx⟩
  have e : M.pr (2*q) z∈M.grF (2*q) p := by
    rw [g.2,ite_eq_left (by omega)];exact Submodule.mem_top
  obtain ⟨y,hy,he⟩ := e
  have t := (pr_zero M _ (z-y)).mp (by rw [map_sub,he,sub_self])
  exact Submodule.mem_sup.mpr ⟨y.val,hy,x-y.val,t,by abel⟩

theorem compl (g : graded M) (p : ℤ) : IsCompl (M.W (2*p-1)) (M.F p) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := M.bounds
  have he (n : ℤ) : n<2*p → M.F p ⊓ M.W n≤⊥ := by
    refine Int.inductionOn' n a ?_ ?_ ?_
    · intro _;rw [ha];exact inf_le_right
    · intro k _ ih hk
      have q := take M g p (k+1) hk
      rw [add_sub_cancel_right] at q
      exact (le_inf inf_le_left q).trans (ih (by omega))
    exact fun k hk _ _ => inf_le_right.trans ((M.up (by omega)).trans ha.le)
  have ht (n : ℤ) : M.W n≤ M.F p ⊔ M.W (2*p-1) := by
    refine Int.inductionOn' n (2*p-1) le_sup_right ?_ ?_
    · intro k h ih
      have q := lift M g p (k+1) (by omega)
      rw [add_sub_cancel_right] at q
      exact q.trans (sup_le le_sup_left ih)
    exact fun _ _ ih => (M.up (by omega)).trans ih
  exact (IsCompl.mk (disjoint_iff_inf_le.mpr (he _ (by omega)))
    (codisjoint_iff_le_sup.mpr (hb.ge.trans (ht b)))).symm

theorem iff_tate : graded M ↔ Tate M.W M.F L := by
  refine ⟨fun h => ⟨M.full,M.rational,M.up,M.down,M.bounds,h.1,compl M h⟩,fun t => ?_⟩
  exact ⟨t.even,t.grade⟩

end SharpPeriods.DeligneTate


end

/-! ## The canonical complex splitting and its graded projection -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneTate
open Deligne DeligneGeometry Hodge RationalHodge
variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V}

variable {W F : ℤ → Submodule ℂ V} (t : Tate W F L) (p : ℤ)

abbrev diagonal : Submodule ℂ V := t.mixed.F p ⊓ t.mixed.W (2*p)

def project : diagonal t p →ₗ[ℂ] t.mixed.gr (2*p) :=
  (t.mixed.pr (2*p)).comp (Submodule.inclusion inf_le_right)

theorem split : Bijective (project t p) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x h
    have e : x.val ∈ W (2*p-1) := (pr_zero t.mixed (2*p) ⟨_,x.prop.2⟩).mp h
    exact Subtype.ext (Submodule.disjoint_def.mp (t.compl p).disjoint _ e x.prop.1)
  intro y
  have e : y∈t.mixed.grF (2*p) p := by rw [t.grade,ite_eq_left le_rfl];exact Submodule.mem_top
  obtain ⟨x,hx,he⟩ := e
  exact ⟨⟨x,⟨hx,x.prop⟩⟩,he⟩

structure Claims : Prop where
  characterization : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (M : Mixed L),
    graded M ↔ Tate M.W M.F L
  construction : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V}
    {W F : ℤ → Submodule ℂ V} (t : Tate W F L), graded t.mixed ∧ ∀p,Bijective (project t p)
  extension : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V}
    (U T : Submodule ℂ V),Full L → Rational L U → IsCompl U T → Tate (weight U) (flag T) L

theorem verified : Claims := ⟨iff_tate,fun t => ⟨⟨t.even,t.grade⟩,split t⟩,extension⟩

end SharpPeriods.DeligneTate
