module

public import PeriodDeligneDiagram

@[expose] public section

/-! # A complex concentrated in one weight -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneColumns
open Deligne DeligneComplex DeligneDiagram AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P : Grade C} {Q : Grade D}

theorem no_degree (B : Band P) (k : ℕ) : Subsingleton (B.coh (.negSucc k)) := by
  have e (x : B.coh (.negSucc k)) : x=0 := by
    obtain ⟨v,rfl⟩ := B.onto _ x
    rw [show v=0 from Subtype.ext (B.degree _ v).symm,map_zero]
  exact ⟨fun x y => (e x).trans (e y).symm⟩

theorem no_step (B : Band P) (h : B.hi.v ≤ B.lo.v) (k : ℤ) : Subsingleton (B.coh k) := by
  have e (x : B.coh k) : x=0 := by
    obtain ⟨v,rfl⟩ := B.onto _ x
    exact (B.null _ _).mpr ⟨0,B.hi.v.zero_mem,by rw [map_zero,sub_zero]; exact h (B.high _ _)⟩
  exact ⟨fun x y => (e x).trans (e y).symm⟩

theorem no_pure {V : Type} [AddCommGroup V] [Module ℂ V] [Subsingleton V] (X : Flags V) (b : ℤ) : X.Pure b :=
  ⟨fun _ => ⟨⟨0,Subsingleton.elim ..⟩,⟨0,Subsingleton.elim ..⟩⟩,
    fun _ _ => ⟨by rw [disjoint_iff_inf_le];exact le_of_eq (Subsingleton.elim ..),
      by rw [codisjoint_iff_le_sup];exact le_of_eq (Subsingleton.elim ..)⟩⟩

def alone (P : Grade C) (u : ℕ) : Levels P where
  W i := if u < i then Face.top P else Face.bot P
  first := ite_eq_right (by omega)
  mono i j h := by
    by_cases hi : u < i
    · change (ite _ _ _ : Face P).v ≤ (ite _ _ _ : Face P).v
      rw [ite_eq_left hi,ite_eq_left (hi.trans_le h)]
    change (ite _ _ _ : Face P).v ≤ _
    rw [ite_eq_right hi]
    exact bot_le

variable (P) (u : ℕ) {i : ℕ}

theorem full (hi : u < i) : (alone P u).W i = Face.top P := ite_eq_left hi
theorem none (hi : i ≤ u) : (alone P u).W i = Face.bot P := ite_eq_right (by omega)
theorem above : ((alone P u).W (u+1)).v=⊤ := by rw [full P u (by omega)]; rfl
theorem below : ((alone P u).W u).v=⊥ := by rw [none P u le_rfl];rfl
theorem same (hi : i ≠ u) : ((alone P u).W (i+1)).v ≤ ((alone P u).W i).v := by
  rcases lt_or_gt_of_ne hi with h | h
  · rw [none P u h]; exact bot_le
  rw [full P u (i := i) h]; exact le_top

theorem vanish (hi : i ≠ u) (k : ℤ) : Subsingleton (((alone P u).layer i).coh k) :=
  no_step _ (same P u hi) k

theorem strict (F : Filtration P) (hf : F.Strict) (i : ℕ) : ((alone P u).layer i).Strict F := by
  by_cases h : i=u
  · subst i
    unfold Levels.layer
    rw [full P u (i := u+1) (by omega),none P u le_rfl]
    exact (strict_iff F).mpr hf
  intro k p x hx _ _
  refine ⟨0,Submodule.zero_mem _,Submodule.zero_mem _,map_zero _,?_⟩
  rw [map_zero,sub_zero]
  exact same P u h (((alone P u).W _).diff hx)

abbrev inclusion (k : ℤ) := res ((alone P u).W u) ((alone P u).W (u+1)) k

theorem bijective (k : ℤ) : Bijective (inclusion P u k) := by
  have e (n : ℤ) : Subsingleton (((alone P u).stage u).coh n) :=
    no_step _ (le_of_eq (below P u)) n
  constructor
  · refine LinearMap.ker_eq_bot.mp (bot_unique ?_)
    intro x hx
    rw [inclusion,center_exact ((alone P u).step u)] at hx
    obtain ⟨v,rfl⟩ := hx
    rw [@Subsingleton.elim _ (e k) v 0,map_zero];exact Submodule.zero_mem _
  intro x
  change x ∈ (inclusion P u k).range
  rw [inclusion,← right_exact ((alone P u).step u) k (k+1) rfl]
  exact @Subsingleton.elim _ (e (k+1)) _ 0

abbrev iso (k : ℤ) := LinearEquiv.ofBijective (inclusion P u k) (bijective P u k)

theorem image (k : ℤ) (M : Submodule ℂ C.E) :
    (((alone P u).stage (u+1)).image k M).map (inclusion P u k) = ((alone P u).layer u).image k M := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr ((restriction _ _ k).image le_rfl)) ?_
  rintro _ ⟨x,hx,rfl⟩
  let B := (alone P u).layer u
  have he := B.low k x
  change C.d x.val ∈ ((alone P u).W u).v at he
  rw [below] at he
  let y := ((alone P u).stage (u+1)).lift k x.val (B.high k x) he (B.degree k x)
  exact ⟨_,⟨y,hx,rfl⟩,rfl⟩

end SharpPeriods.DeligneColumns


end

/-! ## Purity and comparison for a single weight -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneColumns
open Deligne DeligneComplex DeligneDiagram AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P : Grade C} {Q : Grade D}

variable {σ : ℂ →+* ℂ} (u : ℕ)

theorem filtered (f : C.E →ₛₗ[σ] D.E) (hd : ∀x,D.d (f x)=f (C.d x))
    (hg : ∀k x,Q.part k (f x)=f (P.part k x)) :
    Levels.Filtered (alone P u) (alone Q u) f where
  degree := hg
  diff := hd
  weight i := by
    by_cases h : u < i
    · rw [full Q u h]; exact fun _ _ => Submodule.mem_top
    rw [none P u (by omega)]; exact bot_le

variable (p : Map C D) (v : P.Preserves Q p)
include v in
theorem filt : Levels.Filtered (alone P u) (alone Q u) p.f := filtered u p.f p.chain v

theorem commute (k : ℕ) (x) :
    Face.iso k (above Q u) ((filt u p v).step (u+1) k x) =
      v.map k (Face.iso k (above P u) x) := by
  obtain ⟨t,rfl⟩ := ((alone P u).stage (u+1)).onto k x
  exact (v.comm k (C.cls (((alone P u).W (u+1)).z k t))).symm

theorem square {A B E F : Type} {e : A → B} {f : E → F} {a : A → E} {b : B → F}
    (ha : Bijective a) (hb : Bijective b) (hf : Bijective f) (h : ∀x,b (e x)=f (a x)) :
    Bijective e := by
  constructor
  · exact fun x y ee => ha.1 (hf.1 (by rw [← h,← h,ee]))
  intro y
  obtain ⟨z,hz⟩ := hf.2 (b y)
  obtain ⟨w,rfl⟩ := ha.2 z
  exact ⟨w,hb.1 ((h _).trans hz)⟩

theorem quasi (h : ∀k,Bijective (v.map k)) : (filt u p v).Quasi := by
  intro i k
  by_cases hi : i=u
  · subst i
    cases k with
    | negSucc n =>
      have := no_degree ((alone P u).layer u) n
      have := no_degree ((alone Q u).layer u) n
      exact ⟨fun _ _ _ => Subsingleton.elim ..,fun x => ⟨0,Subsingleton.elim _ x⟩⟩
    | ofNat k =>
      have hs : Bijective ((filt u p v).step (u+1) k) :=
        square (Face.iso k (above P u)).bijective (Face.iso k (above Q u)).bijective (h k) (commute u p v k)
      apply square (iso P u k).symm.bijective (iso Q u k).symm.bijective hs
      intro x
      apply (iso Q u k).injective
      rw [LinearEquiv.apply_symm_apply]
      have he := (filt u p v).projection u k ((iso P u k).symm x)
      change (filt u p v).grade u k ((iso P u k) ((iso P u k).symm x)) = _ at he
      rw [LinearEquiv.apply_symm_apply] at he
      exact he
  have := vanish P u hi k
  have := vanish Q u hi k
  exact ⟨fun _ _ _ => Subsingleton.elim ..,fun x => ⟨0,Subsingleton.elim _ x⟩⟩

variable (F : Filtration P) (R : (alone P u).Reality)

theorem deligne (b : ℤ) (l : ℕ) (hs : F.Strict)
    (h : ∀k,(Levels.flags R F (above P u) k).Pure (k+b+u)) :
    Levels.Hypotheses R F b l := by
  refine ⟨fun i _ => strict P u F hs i,?_⟩
  intro i _ k
  by_cases hi : i=u
  · subst i
    cases k with
    | negSucc n =>
      have := no_degree ((alone P u).layer u) n
      exact no_pure ..
    | ofNat k =>
      have hp : (Levels.stageFlags R F (u+1) k).Identifies (Levels.flags R F (above P u) k)
          (Face.iso k (above P u)) :=
        identifies ((R.stage _ k).real_transfer _) (fun j =>
          (Face.image k (above P u) (Face.step F j)).trans (Face.hodge k F j))
      have ht : (Levels.stageFlags R F (u+1) k).Identifies (Levels.layerFlags R F u k) (iso P u k) :=
        identifies (R.res u k) (fun j => image P u k (F.sub j))
      exact ((h k).move hp.symm).move ht
  have := vanish P u hi k
  exact no_pure ..

end SharpPeriods.DeligneColumns
