module

public import PeriodRelativeBettiDescent.Pair
public import PeriodRelativeBettiDescent.Small
public import PeriodRelativeBettiDescent.Relative
public import PeriodRelativeBettiNerve.Deform
public import PeriodRelativeBetti.Dual
public import PeriodCycles.Cylinder

@[expose] public section

/-! # Integral relative chains and their representatives -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExcision
open RelativeBetti IntegralChains CategoryTheory Cycles.Transport
variable (P : TopPair.{0}) (n : ℕ)

abbrev rchain := (singularPair P).chainComplex Z
abbrev proj := (singularPair P).chainComplexπ Z

def send : Chain P.right n →ₗ[ℤ] (rchain P).X n :=
  ((proj P).f n).hom.comp (encode P.right n)

theorem sends : Surjective (send P n) :=
  ((ModuleCat.epi_iff_surjective ((proj P).f n)).mp inferInstance).comp (encode_bijective _ _).2

abbrev sub := (mapping P.hom.hom n).range

theorem killed (c : Chain P.right n) : send P n c=0 ↔ c∈sub P n := by
  constructor
  · intro h
    have t := ((singularPair P).shortExact_chainComplexShortComplex Z).map_of_exact
      (HomologicalComplex.eval _ (ComplexShape.down ℕ) n)
    obtain ⟨a,ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp t.exact (encode P.right n c) h
    obtain ⟨v,rfl⟩ := (encode_bijective P.left n).2 a
    exact ⟨v,(encode_bijective _ _).1 ((encode_map P.hom.hom v).trans ha)⟩
  rintro ⟨a,rfl⟩
  change (proj P).f n (encode P.right n _)=0
  rw [encode_map]
  exact ConcreteCategory.congr_hom ((singularPair P).chainComplex_condition_f Z n) (encode P.left n a)

theorem comm (c : Chain P.right n) :
    (rchain P).d n n.pred (send P n c)=send P n.pred (down P.right n c) := by
  change (rchain P).d n n.pred ((proj P).f n _)= (proj P).f n.pred (encode _ _ _)
  rw [← encode_down]
  exact ConcreteCategory.congr_hom ((proj P).comm n n.pred) _

abbrev cycle := (sub P n.pred).comap (down P.right n)
abbrev short := (rchain P).sc n
theorem cycle_eq (c : Chain P.right n) :
    send P n c∈Kronecker.Closed (short P n) ↔ c∈cycle P n := by
  change (rchain P).d n ((ComplexShape.down ℕ).next n) (send P n c) = 0 ↔ _
  rw [next,comm,killed];rfl

local instance : Module ℤ (Kronecker.Closed (short P n)) := Submodule.module _

def closedMap : cycle P n →ₗ[ℤ] Kronecker.Closed (short P n) :=
  (send P n).restrict (fun c hc => (cycle_eq P n c).mpr hc)

def cl : cycle P n →ₗ[ℤ] HZ P n := (Kronecker.cls (short P n)).comp (closedMap P n)

theorem onto : Surjective (cl P n) := by
  intro z
  obtain ⟨⟨a,ha⟩,rfl⟩ := Kronecker.onto (short P n) z
  obtain ⟨v,rfl⟩ := sends P n a
  exact ⟨⟨v,(cycle_eq P n v).mp ha⟩,rfl⟩

theorem zero (v : cycle P n) : cl P n v=0 ↔
    ∃z:Chain P.right (n+1),v.val-boundary P.right n z∈sub P n := by
  refine (Kronecker.cls_zero _ (closedMap P n v)).trans ?_
  change send P n v.val∈((rchain P).d ((ComplexShape.down ℕ).prev n) n).hom.range ↔ _
  rw [prev]
  have e (z : Chain P.right (n+1)) : v.val-boundary P.right n z∈sub P n ↔
      (rchain P).d (n+1) n (send P (n+1) z)=send P n v.val := by
    rw [← killed,map_sub,sub_eq_zero]
    exact eq_comm.trans (by rw [show (rchain P).d (n+1) n _ = send P n (boundary P.right n z) from comm P (n+1) z])
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨z,rfl⟩ := sends P (n+1) v
    exact ⟨z,(e z).mpr hv⟩
  rintro ⟨z,hz⟩
  exact ⟨_,(e z).mp hz⟩

end SharpPeriods.DeligneExcision


end

/-! ## Natural maps on integral relative cycles -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExcision
open RelativeBetti IntegralChains CategoryTheory Cycles.Transport
variable (P : TopPair.{0}) (n : ℕ)

variable {P} {Q : TopPair.{0}} (f : P ⟶ Q)

abbrev rmap := SSetPair.chainComplexMap (singularPairs.map f) Z
abbrev app := mapping f.hom.right.hom n

theorem send_map (c : Chain P.right n) :
    send Q n (app n f c) = (rmap f).f n (send P n c) := by
  change (proj Q).f n (encode _ _ (mapping _ _ _)) = _
  rw [encode_map]
  exact ConcreteCategory.congr_hom (congrArg (fun m => m.f n)
    (RelativeBetti.proj_natural Z (singularPairs.map f))) (encode P.right n c)

theorem under {c : Chain P.right n} (hc : c∈sub P n) : app n f c∈sub Q n := by
  rw [← killed] at hc ⊢
  rw [send_map,hc];exact ((rmap f).f n).hom.map_zero

def moved (c : cycle P n) : cycle Q n := ⟨app n f c.val,by
  change down Q.right n _ ∈ sub Q n.pred
  rw [app,mapping_down]
  exact under n.pred f c.prop⟩

theorem natural (c : cycle P n) :
    cl Q n (moved n f c)=(integral n).map f (cl P n c) := by
  let g := (HomologicalComplex.shortComplexFunctor _ _ n).map (rmap f)
  have he : closedMap Q n (moved n f c)=Kronecker.mapped g (closedMap P n c) :=
    Subtype.ext (send_map n f c.val)
  exact (congrArg (Kronecker.cls _) he).trans (Kronecker.class_map g (closedMap P n c)).symm

end SharpPeriods.DeligneExcision


end

/-! ## A criterion for integral relative homology equivalences -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExcision
open RelativeBetti IntegralChains Descent CategoryTheory Cycles
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {U V A W : Set X} {B : Set Y} {n : ℕ}

abbrev pair (A : Set X) := TopPair.ofSubset (X:=TopCat.of X) A

def move (f : C(X,Y)) (h : MapsTo f A B) : pair A ⟶ pair B :=
  TopPair.ofHom (TopCat.ofHom f)
    (TopCat.ofHom ⟨fun x:A => ⟨f x,h x.prop⟩,(f.continuous.comp continuous_subtype_val).subtype_mk _⟩)
    (by ext;rfl)

def Compares (f : C(X,Y)) (A : Set X) (B : Set Y) : Prop :=
  (∀ n (x : Chain X n),down X n x∈L A n.pred →
    Reduces univ B (mapping f n x) 0 → Reduces univ A x 0) ∧
  (∀ n (y : Chain Y n),down Y n y∈L B n.pred →
    ∃x:Chain X n,down X n x∈L A n.pred ∧ Reduces univ B y (mapping f n x))


theorem total (x y : Chain X n) :
    Reduces univ A x y ↔ ∃z, x-y-boundary X n z∈L A n :=
  ⟨fun ⟨z,_,h⟩ => ⟨z,h⟩,fun ⟨z,h⟩ => ⟨z,in_all z,h⟩⟩

theorem null_iff (x : Chain X n) :
    Reduces univ A x 0 ↔ ∃z, x-boundary X n z∈L A n := by rw [total,sub_zero]

theorem zero_iff (x : cycle (pair A) n) : cl _ _ x=0 ↔ Reduces univ A x.val 0 :=
  (zero _ _ x).trans (null_iff (A:=A) x.val).symm

theorem same (x y : cycle (pair A) n) : cl _ _ x=cl _ _ y ↔ Reduces univ A x.val y.val := by
  rw [← sub_eq_zero,← map_sub]
  exact (zero _ _ (x-y)).trans (total (A:=A) x.val y.val).symm


theorem Compares.iso {f : C(X,Y)} (p : Compares f A B) (h : MapsTo f A B) (k : ℕ) :
    IsIso ((integral k).map (move f h)) := by
  let g := move f h
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    obtain ⟨x,rfl⟩ := onto (pair _) k z
    change (integral k).map g _=0 at hz
    rw [← natural k g x] at hz
    exact (zero_iff x).mpr (p.1 k x.val x.prop ((zero_iff (moved k g x)).mp hz))
  intro z
  obtain ⟨y,rfl⟩ := onto (pair _) k z
  obtain ⟨x,hx,e⟩ := p.2 k y.val y.prop
  let c : cycle (pair A) k := ⟨x,hx⟩
  exact ⟨cl _ _ c,(natural _ g c).symm.trans ((same y (moved k g c)).mpr e).symm⟩

end SharpPeriods.DeligneExcision


end

/-! ## Relative excision on integral chain representatives -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExcision
open RelativeBetti IntegralChains Descent CategoryTheory Cycles
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {U V A W : Set X} {B : Set Y} {n : ℕ}

def inside (U V : Set X) : Set U := Subtype.val ⁻¹' V

theorem supported_map {f : C(X,Y)} (h : MapsTo f U B) {c : Chain X n} (hc : c∈L U n) :
    mapping f n c∈L B n := under n (move f h) hc

theorem on_iff (x : Chain U n) : x∈L (inside U V) n ↔ enter U n x∈L V n := by
  constructor
  · exact supported_map (f:=Chains.incl U) (fun _ h => h)
  intro e
  obtain ⟨v,rfl⟩ := (in_iff U V n x).mpr e
  exact supported_map (f:=into U V) (fun x _ => x.prop.2) (in_all v)

theorem summand {z : Chain X n} (e : IntegralChains.scalar z∈
    Chains.supports (Chains.small (Relation U V) n)) : z∈L U n ⊔ L V n := by
  rw [supports_iff] at e
  simp only [supported,supports,← Finsupp.supported_union]
  intro σ hσ
  by_cases hu : ∀p,σ p∈U
  · exact .inl hu
  push Not at hu
  obtain ⟨p,hp⟩ := hu
  exact .inr (fun q => ((e hσ p q).resolve_left (fun h => hp h.1)).2)

theorem excise {c : Chain X n} (hc : c∈L U n) (hd : down X n c∈L V n.pred)
    (h : Reduces (U∪V) V c 0) (hu : IsOpen U) (hv : IsOpen V) : Reduces U V c 0 := by
  obtain ⟨y,hy,ey⟩ := h
  rw [sub_zero] at ey
  obtain ⟨k,hk⟩ := small_chain U V (hu.preimage continuous_subtype_val)
    (hv.preimage continuous_subtype_val) hy
  obtain ⟨z,_,_,ez,_⟩ := iteration hy (in_all _) k
  obtain ⟨w,_,_,ew,hw⟩ := iteration hc hd k
  obtain ⟨r,hr,_,er,_⟩ := iteration ey (in_all _) k
  have e : w-boundary X n z=r := IntegralChains.injective (by
    rw [map_sub,bdry_eq,ew,ez,er,Chains.boundary_repeated,map_sub,map_sub,bdry_eq])
  obtain ⟨a,ha,b,hb,hz⟩ := Submodule.mem_sup.mp (summand (ez ▸ hk))
  refine hw.trans ⟨a,ha,?_⟩
  rw [sub_zero,show w-boundary X n a=r+boundary X n b by rw [← e,← hz,map_add];abel]
  exact (L V n).add_mem hr (in_bdry hb)

theorem excision (hu : IsOpen U) (hv : IsOpen V) (h : U∪V=univ) :
    Compares (Chains.incl U) (inside U V) V := by
  constructor
  · intro n c hd e
    have d : down X n (enter U n c)∈L V n.pred := by
      rw [mapping_down];exact (on_iff _).mp hd
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := excise (show enter U n c∈L U n from ⟨c,rfl⟩) d (by rwa [h]) hu hv
    refine (null_iff c).mpr ⟨a,(on_iff _).mpr ?_⟩
    rw [map_sub,← bdry_map];rwa [sub_zero] at ha
  intro n c hd
  obtain ⟨_,⟨a,rfl⟩,b,hb,hab,e⟩ := Descent.split U V (hu.preimage continuous_subtype_val)
    (hv.preimage continuous_subtype_val) (by rw [h];exact in_all c) hd
  rw [h] at e
  refine ⟨a,(on_iff _).mpr ?_,e.trans ⟨0,(L _ _).zero_mem,?_⟩⟩
  · rw [← mapping_down]
    rw [map_add] at hab
    exact ((L V _).add_mem_iff_left (in_down hb)).mp hab
  change enter U n a + b - enter U n a - boundary X n 0 ∈_
  rwa [add_sub_cancel_left,map_zero,sub_zero]

end SharpPeriods.DeligneExcision


end

/-! ## Recovering chain lifting from homology and preserving the lattice -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExcision
open RelativeBetti IntegralChains Descent CategoryTheory Cycles
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {U V A W : Set X} {B : Set Y} {n : ℕ}

theorem compares {f : C(X,Y)} (h : MapsTo f A B)
    (p : ∀k,IsIso ((integral k).map (move f h))) : Compares f A B := by
  let g := move f h
  have t (k : ℕ) : Bijective ((integral k).map g) :=
    (ConcreteCategory.isIso_iff_bijective _).mp (p k)
  constructor
  · intro n c hc e
    let x : cycle (pair A) n := ⟨c,hc⟩
    apply (zero_iff x).mp
    apply (t n).1
    exact (natural n g x).symm.trans (((zero_iff (moved n g x)).mpr e).trans
      ((integral n).map g).hom.map_zero.symm)
  intro n c hc
  let y : cycle (pair B) n := ⟨c,hc⟩
  obtain ⟨v,hv⟩ := (t n).2 (cl _ _ y)
  obtain ⟨x,rfl⟩ := onto (pair A) n v
  exact ⟨x.val,x.prop,(same y (moved n g x)).mp ((natural n g x).trans hv).symm⟩

variable {P Q : TopPair.{0}} (f : P ⟶ Q) (k : ℕ) (h : IsIso ((integral k).map f))

include h in
theorem complex_iso : IsIso ((Transport.singular k).map f) := by
  have _ := h
  have : IsIso ((change k).hom.app P ≫ (Transport.singular k).map f) := by
    rw [← (change k).hom.naturality]
    change IsIso (extend.map ((integral k).map f) ≫ (change k).hom.app Q)
    infer_instance
  exact IsIso.of_isIso_comp_left ((change k).hom.app P) _


def dual : Cohomology Q k ≃ₗ[ℂ] Cohomology P k :=
  (LinearEquiv.ofBijective ((Transport.singular k).map f).hom
    ((ConcreteCategory.isIso_iff_bijective _).mp (complex_iso f k h))).dualMap

theorem dual_apply (x : Cohomology Q k) : dual f k h x = RelativeBetti.pull k f x := rfl

theorem exact_lattice (x : Cohomology Q k) : dual f k h x∈lattice P k ↔ x∈lattice Q k := by
  constructor
  · intro hx t
    obtain ⟨r,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp h).2 t
    rw [inc_natural];exact hx r
  exact fun e => integral_pull _ _ e

end SharpPeriods.DeligneExcision
