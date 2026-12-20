module

public import PeriodDeligneExcision.Chains

@[expose] public section

/-! # Integral endpoint invariance and deformations of pairs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExcision
open RelativeBetti IntegralChains Descent CategoryTheory Cycles
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {U V A W : Set X} {B : Set Y} {n : ℕ}

open unitInterval

theorem forget (T : TopCat.{0}) : Descent.Preserves (Transport.forgetTime T).hom :=
  Descent.homotopy ⟨(Transport.forgetTime T).hom,(Transport.firstEnd T 0).hom,
    ⟨Transport.contractTime T⟩,⟨.refl _⟩⟩

theorem ends (P : TopPair.{0}) (k : ℕ) (i j : I) :
    (integral k).map (Transport.endpoint P i)=(integral k).map (Transport.endpoint P j) := by
  have _ := Descent.pair (Transport.proj P) (forget _) (forget _) k
  apply (cancel_mono ((integral k).map (Transport.proj P))).mp
  simp only [← Functor.map_comp,Transport.endpoint_proj]

open Hyperdescent
variable (H : Deformation A U W)

def ambient : C(I × U,W) := ⟨fun t => ⟨H.H t,H.within t.1 t.2⟩,H.H.continuous.subtype_mk _⟩

def scene : Transport.cylinder (pair (inside U A)) ⟶ pair (inside W A) :=
  TopPair.ofHom (TopCat.ofHom (ambient H))
    (TopCat.ofHom ⟨fun t : I × inside U A => ⟨ambient H (t.1,t.2.val),
      H.relative t.1 t.2.val t.2.prop⟩,
      ((ambient H).continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩)
    (by ext;rfl)

abbrev step (i : I) := Transport.endpoint _ i ≫ scene H

def stage (i : I) : C(U,W) := (step H i).hom.right.hom
theorem initial : stage H 0 = includeMap H.subset := by
  apply ContinuousMap.ext;intro x
  exact Subtype.ext (H.start x)

theorem final_step (k : ℕ) (x : cycle (pair (inside U A)) k) :
    cl _ _ (moved k (step H 0) x)=0 := by
  have e : (integral k).map (step H 0)=(integral k).map (step H 1) := by
    unfold step;rw [Functor.map_comp,Functor.map_comp,ends _ k 0 1]
  rw [natural,e,← natural]
  apply (zero_iff _).mpr
  let v : Chain U k := x.val
  change Reduces univ (inside W A) (mapping (stage H 1) k v) 0
  refine (null_iff _).mpr ⟨0,?_⟩
  rw [map_zero,sub_zero]
  exact supported_map (f:=stage H 1) (fun x _ => H.finish x) (in_all v)

include H in
theorem reduce {c : Chain X n} (hc : c∈L U n) (hd : down X n c∈L A n.pred) :
    Reduces W A c 0 := by
  obtain ⟨v,rfl⟩ := hc
  rw [mapping_down] at hd
  let w : cycle (pair (inside U A)) n := ⟨v,(on_iff _).mpr hd⟩
  have d : Reduces univ (inside W A) (mapping (stage H 0) n v) 0 :=
    (zero_iff _).mp (final_step H n w)
  obtain ⟨a,ha⟩ := (null_iff _).mp d
  rw [initial] at ha
  refine ⟨enter W (n+1) a,⟨a,rfl⟩,?_⟩
  rw [sub_zero,bdry_map,← nest U W n H.subset v,← map_sub]
  exact (on_iff _).mp ha

end SharpPeriods.DeligneExcision


end

/-! ## Correction and contraction of almost relative cycles -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExcision
open RelativeBetti IntegralChains Descent CategoryTheory Cycles
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {U V A W : Set X} {B : Set Y} {n : ℕ}

open Hyperdescent
theorem enlarge {x y : Chain X n} (e : Reduces univ A x y) (h : A⊆W) :
    Reduces univ W x y := let ⟨z,hz,g⟩ := e;⟨z,hz,mono h g⟩

theorem mirror {x y : Chain X n} (e : Reduces univ A x y) : Reduces univ A y x := by
  obtain ⟨z,_,g⟩ := e
  refine ⟨-z,in_all _,?_⟩
  rw [map_neg,show y-x- -boundary X n z= -(x-y-boundary X n z) by abel]
  exact (L A _).neg_mem g

theorem transport {f : C(X,Y)} (h : MapsTo f A B) {x y : Chain X n}
    (e : Reduces univ A x y) : Reduces univ B (mapping f n x) (mapping f n y) := by
  obtain ⟨z,_,g⟩ := e
  refine ⟨mapping f _ z,in_all _,?_⟩
  rw [bdry_map,← map_sub,← map_sub]
  exact supported_map h g

theorem contract (H : Deformation A U univ) {x y : Chain X n}
    (p : down X n x∈L A _) (q : down X n y∈L A _) (e : Reduces univ U x y) :
    Reduces univ A x y := by
  obtain ⟨z,_,g⟩ := e
  have t : down X n (x-y-boundary X n z)∈L A _ := by
    rw [map_sub,map_sub,show down X n (boundary X n z)=0 from boundary_closed z,sub_zero]
    exact (L A _).sub_mem p q
  obtain ⟨w,hw⟩ := (null_iff _).mp (reduce H g t)
  refine ⟨z+w,in_all _,?_⟩
  rwa [map_add,sub_add_eq_sub_sub]

theorem adjust (H : Deformation A U W) {x : Chain X n} (p : down X n x∈L U _) :
    ∃y,down X n y∈L A _ ∧ Reduces univ W x y := by
  cases n with
  | zero => exact ⟨x,(L A _).zero_mem,0,in_all _,by simp⟩
  | succ n =>
    have t : down X n (boundary X n x)∈L A _ := by
      rw [show down X n (boundary X n x)=0 from boundary_closed x];exact (L A _).zero_mem
    obtain ⟨z,hz,g⟩ := reduce H (show boundary X n x∈L U n from p) t
    refine ⟨x-z,?_,0,in_all _,?_⟩
    · change boundary X n (x-z)∈L A n
      rw [map_sub];rwa [sub_zero] at g
    rwa [map_zero,sub_zero,sub_sub_cancel]

end SharpPeriods.DeligneExcision


end

/-! ## Comparison over an open neighborhood of the exceptional locus -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExcision
open RelativeBetti IntegralChains Descent CategoryTheory Cycles
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {U V A W : Set X} {B : Set Y} {n : ℕ}

def iso (u : X ≃ₜ Y) (e : ∀x,x∈A ↔ u x∈B) : pair A ≅ pair B where
  hom := move ⟨u,u.continuous⟩ (fun x h => (e x).mp h)
  inv := move ⟨u.symm,u.symm.continuous⟩
    (fun y h => (e (u.symm y)).mpr (by rwa [u.apply_symm_apply]))
  hom_inv_id := by apply Transport.pair_ext;ext x;exact u.symm_apply_apply x
  inv_hom_id := by apply Transport.pair_ext;ext x;exact u.apply_symm_apply x

def intoPair (U V : Set X) : pair (inside U V) ⟶ pair V :=
  move (Chains.incl U) (fun _ h => h)
def toPair (f : C(X,Y)) (B : Set Y) : pair (f ⁻¹' B) ⟶ pair B := move f (fun _ h => h)
variable (f : C(X,Y))

def Outside (B : Set Y) : Prop :=
  ∃ e : ↥(f ⁻¹' Bᶜ) ≃ₜ ↥Bᶜ,∀x,(e x).val=f x.val

theorem over_open (ae : Outside f B) (hb : IsClosed B) {W : Set Y}
    (ho : IsOpen W) (bw : B⊆W) : Compares f (f ⁻¹' W) W := by
  let V := f ⁻¹' W
  let U := f ⁻¹' Bᶜ
  obtain ⟨u,hu⟩ := ae
  let p : pair (inside U V) ≅ pair (inside Bᶜ W) := iso u (by
    intro x;change f x.val∈W ↔ (u x).val∈W
    rw [hu])
  have h : Bᶜ ∪ W=univ := eq_univ_of_forall fun y =>
    (em (y∈B)).elim (fun hy => Or.inr (bw hy)) Or.inl
  have e : intoPair U V ≫ toPair f W = p.hom ≫ intoPair Bᶜ W := by
    apply Transport.pair_ext;ext x
    exact (hu x).symm
  apply compares (fun _ h => h)
  intro k
  change IsIso ((integral k).map (toPair f W))
  have : IsIso ((integral k).map (intoPair U V)) :=
    (excision (hb.isOpen_compl.preimage f.continuous) (ho.preimage f.continuous)
      (show U∪V=univ by change f ⁻¹' (Bᶜ ∪ W)=_;rw [h,preimage_univ])).iso _ k
  have : IsIso ((integral k).map (intoPair Bᶜ W)) := (excision hb.isOpen_compl ho h).iso _ k
  have : IsIso ((integral k).map (intoPair U V) ≫ (integral k).map (toPair f W)) := by
    rw [← Functor.map_comp,e,Functor.map_comp]; infer_instance
  exact IsIso.of_isIso_comp_left ((integral k).map (intoPair U V)) _

end SharpPeriods.DeligneExcision


end

/-! ## Squeezing neighborhoods around the exceptional locus -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExcision
open RelativeBetti IntegralChains Descent CategoryTheory Cycles
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {U V A W : Set X} {B : Set Y} {n : ℕ}

open Hyperdescent
variable (f : C(X,Y))

theorem smaller (hc : IsClosedMap f) {V : Set Y} (hv : IsOpen V) (hV : B⊆V)
    (hu : IsOpen U) (hU : f ⁻¹' B⊆U) :
    ∃ W, IsOpen W ∧ B⊆W ∧ W⊆V ∧ f ⁻¹' W⊆U := by
  refine ⟨V∩(f '' Uᶜ)ᶜ,hv.inter (hc _ hu.isClosed_compl).isOpen_compl,
    fun _ e => ⟨hV e,?_⟩,inter_subset_left,?_⟩
  · rintro ⟨x,hx,rfl⟩;exact hx (hU e)
  intro x hx
  by_contra a
  exact hx.2 ⟨x,a,rfl⟩

theorem modification (hc : IsClosedMap f) (ae : Outside f B) (hb : IsClosed B)
    (hd : Deforms B) (ha : Deforms (f ⁻¹' B)) : Compares f (f ⁻¹' B) B := by
  obtain ⟨V,hv,hV,⟨H⟩⟩ := hd
  obtain ⟨U,hu,hU,⟨G⟩⟩ := ha.shrink (hv.preimage f.continuous) (preimage_mono hV)
  obtain ⟨W,hw,hW,hWV,he⟩ := smaller f hc hv hV hu hU
  have e := over_open f ae hb hw hW
  constructor
  · intro k x hx p
    let Q : Deformation (f ⁻¹' B) U univ := {G with within := fun _ _ => mem_univ _}
    have g := e.1 k x (mono (preimage_mono hW) hx) (enlarge p hW)
    exact contract Q hx (by simp) (enlarge g he)
  intro k y hy
  obtain ⟨z,hz,ez⟩ := e.2 k y (mono hW hy)
  obtain ⟨x,hx,ex⟩ := adjust G (mono he hz)
  refine ⟨x,hx,contract H hy ?_ ((enlarge ez hWV).trans (transport (f:=f) (fun _ h => h) ex))⟩
  rw [mapping_down]
  exact supported_map (f:=f) (fun _ h => h) hx

end SharpPeriods.DeligneExcision


end

/-! ## Integral descent for modifications -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExcision
open RelativeBetti IntegralChains Descent CategoryTheory Cycles
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {U V A W : Set X} {B : Set Y} {n : ℕ}

open Hyperdescent
variable (f : C(X,Y))

def UniqueAway (B : Set Y) : Prop := ∀y∉B,∃!x,f x=y

theorem outside (hc : IsClosedMap f) (he : UniqueAway f B) : Outside f B := by
  let p := Bᶜ.restrictPreimage f
  have hp : Bijective p := by
    constructor
    · intro x y h
      exact Subtype.ext ((he (f y.val) y.prop).unique (congrArg Subtype.val h) rfl)
    intro y
    obtain ⟨x,hx,_⟩ := he y.val y.prop
    exact ⟨⟨x,by change f x∉B;rw [hx];exact y.prop⟩,Subtype.ext hx⟩
  exact ⟨(Equiv.ofBijective p hp).toHomeomorphOfContinuousClosed
    ((f.continuous.comp continuous_subtype_val).subtype_mk _) (hc.restrictPreimage _),fun _ => rfl⟩

theorem closed (hc : IsClosedMap f) (he : UniqueAway f B) (hb : IsClosed B)
    (hd : Deforms B) (ha : Deforms A) (eq : A=f ⁻¹' B)
    (m : MapsTo f A B) (k : ℕ) : IsIso ((integral k).map (move f m)) := by
  subst A
  exact (modification f hc (outside f hc he) hb hd ha).iso m k

def Claims : Prop :=
  (∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X,Y)), IsClosedMap f → UniqueAway f B → IsClosed B →
    Deforms B → Deforms A → A=f ⁻¹' B → ∀ (m : MapsTo f A B) (k : ℕ),
      IsIso ((integral k).map (move f m))) ∧
  (∀ {P Q : TopPair.{0}} (f : P ⟶ Q) (k : ℕ) (h : IsIso ((integral k).map f)),
    ∀x,dual f k h x = RelativeBetti.pull k f x ∧ (dual f k h x∈lattice P k ↔ x∈lattice Q k))
theorem verified : Claims := ⟨@closed,fun f k h x => ⟨dual_apply f k h x,exact_lattice f k h x⟩⟩

end SharpPeriods.DeligneExcision
