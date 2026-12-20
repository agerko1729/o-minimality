module

public import PeriodDelignePairWeights
public import PeriodPureCup.Pairing
public import PeriodRationalHodge.Fiber

@[expose] public section

/-! # Relative singular cochains and their restrictions -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRelativeCup
open CategoryTheory RelativeBetti Cycles.Chains
open PureCup (Raw diff cup)
open Cycles.Transport (pair singular)
open DelignePairWeights (forget)
local notation "extend" => Cycles.Chains.extend
variable {X Y:TopCat.{0}} {U:Set X} {T:Set Y} {n:ℕ}

abbrev V (U:Set X) (n:ℕ) := Cohomology (pair U) n
abbrev strip (U:Set X) (n:ℕ) := DelignePairWeights.pull U n
def Reads (f:Raw X n) (v:V U n) : Prop := ∀c y,Represents U n c y → extend f c=v y
def Vanishes (U:Set X) (f:Raw X n) := ∀σ∈within U n,f σ=0

theorem exists_rep (v:V U n) : ∃f,Reads f v := by
  obtain ⟨g,rfl⟩ := DeligneRational.onto U n v
  let f : Raw X n := fun σ => g.val (rel U n (atom σ))
  have e : extend f=g.val.comp (rel U n) := ext_atoms fun σ => extend_atom _ σ
  refine ⟨f,fun c y h => ?_⟩
  rw [e]
  exact (DeligneRational.evaluation U n g h).symm

variable {f:Raw X n} {v:V U n}
theorem Reads.absolute (r:Reads f v) : PureCup.Reads f (strip U n v) :=
  fun c _ h => r c _ (DelignePairWeights.same U h)
theorem Reads.closed (r:Reads f v) : diff f=0 := r.absolute.closed
theorem Reads.vanishes (r:Reads f v) : Vanishes U f := by
  intro σ h
  rw [←extend_atom f σ]
  have w : Represents U n (atom σ) 0 := (residue_relative U n (supported_atom h)).trans (map_zero _).symm
  exact (r _ _ w).trans (map_zero _)

theorem Vanishes.kill (t:Vanishes U f) : supports (within U n)≤(extend f).ker := by
  intro c hc
  apply apply_supported LinearMap.id (T:=(extend f).ker) _ hc
  intro σ hσ
  exact (extend_atom f σ).trans (t σ hσ)
theorem exists_class (f:Raw X n) (h:diff f=0) (t:Vanishes U f) : ∃v:V U n,Reads f v := by
  have a : (residue U n).ker≤(extend f).ker := by
    intro c hc
    obtain ⟨b,hb⟩ := (residue_eq_zero_iff c).mp hc
    have g : extend f (c-boundary X n b)=0 := t.kill hb
    have w : extend f (boundary X n b)=0 := by
      rw [←LinearMap.comp_apply,←PureCup.d_eval,h,PureCup.extend_zero]
      rfl
    rwa [map_sub,w,sub_zero] at g
  obtain ⟨q,hq⟩ := Cochains.factor _ _ a
  exact ⟨q.comp (Cycles.Chains.image U n),fun c _ p =>
    (LinearMap.congr_fun hq c).symm.trans (congrArg q p)⟩

end SharpPeriods.DeligneRelativeCup


end

/-! ## The absolute cup product admits simultaneous relative lifts -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRelativeCup
open CategoryTheory RelativeBetti Cycles.Chains
open PureCup (Raw diff cup)
open Cycles.Transport (pair singular)
open DelignePairWeights (forget)
local notation "extend" => Cycles.Chains.extend
variable {X Y:TopCat.{0}} {U:Set X} {T:Set Y} {n:ℕ}

def pre (u:pair U ⟶ pair T) (f:Raw Y n) : Raw X n := fun σ => f ((underlying u).comp σ)
theorem Reads.pre {f:Raw Y n} {v:V T n} (t:Reads f v) (u:pair U⟶pair T) :
    Reads (pre u f) (RelativeBetti.pull n u v) := by
  have c : extend (DeligneRelativeCup.pre u f)=(extend f).comp (mapping (underlying u) n) := by
    apply ext_atoms
    intro σ
    simp only [LinearMap.comp_apply,mapping_atom,extend_atom]
    rfl
  intro z y h
  rw [c,LinearMap.comp_apply]
  exact t _ _ (h.map u)

abbrev Absolute (U:Set X) (v w:V U 1) := cup X (strip U 1 v) (strip U 1 w)
def Lifts (v w:V U 1) (t:V U 2) := ∃f g,Reads f v ∧ Reads g w ∧ Reads (PureCup.prod f g) t
theorem lifts (v w:V U 1) : ∃t:V U 2,Lifts v w t := by
  obtain ⟨f,hf⟩ := exists_rep v
  obtain ⟨g,hg⟩ := exists_rep w
  have r : Vanishes U (PureCup.prod f g) := by
    intro σ hs
    have a : face σ 2∈within U 1 := fun _ => hs _
    rw [PureCup.prod_eq,hf.vanishes _ a,zero_mul]
  obtain ⟨t,ht⟩ := exists_class _ (PureCup.closed hf.closed hg.closed) r
  exact ⟨t,f,g,hf,hg,ht⟩

theorem Lifts.reads {v w:V U 1} {t:V U 2} (a:Lifts v w t) : strip U 2 t=Absolute U v w := by
  obtain ⟨f,g,hf,hg,ht⟩ := a
  exact PureCup.unique ht.absolute (PureCup.reads hf.absolute hg.absolute)

theorem Lifts.natural {v w:V T 1} {t:V T 2} (a:Lifts v w t) (u:pair U⟶pair T) :
    Lifts (RelativeBetti.pull 1 u v) (RelativeBetti.pull 1 u w) (RelativeBetti.pull 2 u t) := by
  obtain ⟨f,g,hf,hg,ht⟩ := a
  exact ⟨pre u f,pre u g,hf.pre u,hg.pre u,ht.pre u⟩

end SharpPeriods.DeligneRelativeCup


end

/-! ## Compatibility of cup pairings with relative Betti transport -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRelativeCup
open CategoryTheory RelativeBetti Cycles.Chains
open PureCup (Raw diff cup)
open Cycles.Transport (pair singular)
open DelignePairWeights (forget)
local notation "extend" => Cycles.Chains.extend
variable {X Y:TopCat.{0}} {U:Set X} {T:Set Y} {n:ℕ}

def Joint (u:V U 1≃ₗ[ℂ]V T 1) (v:V U 2≃ₗ[ℂ]V T 2) :=
  ∀a b,∃w,Lifts a b w ∧ Lifts (u a) (u b) (v w)
theorem joint {Z:TopCat.{0}} {D:Set Z} (f:pair U⟶pair D) (g:pair T⟶pair D)
    (m:∀n,V U n≃ₗ[ℂ]V T n) (h:Surjective (RelativeBetti.pull 1 f))
    (r:∀n q,m n (RelativeBetti.pull n f q)=RelativeBetti.pull n g q) : Joint (m 1) (m 2) := by
  intro a b
  obtain ⟨s,rfl⟩ := h a
  obtain ⟨t,rfl⟩ := h b
  obtain ⟨w,hw⟩ := lifts s t
  refine ⟨RelativeBetti.pull 2 f w,hw.natural f,?_⟩
  rw [r,r,r]
  exact hw.natural g

section
open unitInterval
variable {B E:Type} [TopologicalSpace B] [TopologicalSpace E] (G:Family B E)
  (h:Local.Stable G) {x y:B} (γ:Path x y) (i:I) {w:B} (e:γ i=w)
def arrow : G.pair w⟶G.bundle.pull γ := (G.iso w).hom ≫ G.bundle.includeAt γ i e
theorem enter (k:ℕ) : ((singular k).map (arrow G γ i e)).hom=G.enter k γ i e := by
  rw [arrow,(singular k).map_comp]
  rfl

include h in
theorem lifts_cylinder (k:ℕ) : Surjective (RelativeBetti.pull k (arrow G γ i e)) := by
  intro z
  obtain ⟨v,hv⟩ := Cochains.factor (G.enter k γ i e) z (by
    rw [LinearMap.ker_eq_bot.mpr (Local.faithful G k γ h i e)];exact bot_le)
  exact ⟨v,by rw [RelativeBetti.pull,enter];exact hv⟩

abbrev move (k:ℕ) := RationalHodge.along G k h γ 1 γ.target
theorem reads_cylinder (k:ℕ) (z:Cohomology (G.bundle.pull γ) k) :
    move G h γ k (RelativeBetti.pull k (arrow G γ 0 γ.source) z)=RelativeBetti.pull k (arrow G γ 1 γ.target) z := by
  apply LinearMap.ext
  intro b
  obtain ⟨a,rfl⟩ := (RationalHodge.chain G k h γ 1 γ.target).surjective b
  rw [move,RationalHodge.evaluate,RelativeBetti.pull,enter,RelativeBetti.pull,enter]
  exact congrArg z (RationalHodge.enters G k h γ 1 γ.target a).symm
end

open AlgebraicGeometry
open scoped Schemes
variable {S:Schemes.Space} [Smooth S.hom] (P:GeometricPeriods.Pair S)
abbrev ambient (x:Schemes.Point S) := TopCat.of (Schemes.Point (Schemes.fiber P.p x))
abbrev marks (x:Schemes.Point S) : Set (ambient P x) := range (Schemes.along (Schemes.fiberMap P.p x P.i))
abbrev path {x y:Schemes.Point S} (γ:Path x y) (n:ℕ) : V (marks P x) n≃ₗ[ℂ]V (marks P y) n :=
  move P.space P.stable γ n
abbrev cylinder {x y:Schemes.Point S} (γ:Path x y) := (P.space.bundle.pull γ).right
abbrev edge {x y:Schemes.Point S} (γ:Path x y) : Set (cylinder P γ) :=
  {z|z.val.2∈P.space.bundle.boundary (γ z.val.1)}
theorem transport {x y:Schemes.Point S} (γ:Path x y) : Joint (path P γ 1) (path P γ 2) :=
  joint (U:=marks P x) (T:=marks P y) (D:=edge P γ) (arrow P.space γ 0 γ.source) (arrow P.space γ 1 γ.target) (path P γ)
    (lifts_cylinder P.space P.stable γ 0 γ.source 1) (reads_cylinder P.space P.stable γ)

structure Claims : Prop where
  transport : ∀{S:Schemes.Space} [Smooth S.hom] (P:GeometricPeriods.Pair S) {x y:Schemes.Point S}
    (γ:Path x y),Joint (path P γ 1) (path P γ 2)
  computes : ∀{X:TopCat.{0}} {U:Set X} {v w:V U 1} {t:V U 2},Lifts v w t → strip U 2 t=Absolute U v w
theorem verified : Claims := ⟨@transport,@Lifts.reads⟩

end SharpPeriods.DeligneRelativeCup
