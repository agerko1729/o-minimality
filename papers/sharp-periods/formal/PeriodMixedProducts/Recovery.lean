module

public import PeriodMixedProducts.Present

@[expose] public section

/-!
# Simultaneous recovery of both filtrations by generators and separating maps
-/

noncomputable section

namespace SharpPeriods.MixedProducts

open Set Function Module DeligneGeometry
open MixedSubobjects (ofMixed)
open Hodge (Full Vec intVector)
open SaitoExact (RationalMap)
open RationalHodge (Rational fractions conjugate)
open scoped BigOperators Classical
set_option autoImplicit false
variable {ι : Type} [Fintype ι] {V : ι → Type} [∀i,AddCommGroup (V i)] [∀i,Module ℂ (V i)]
  {L : (i : ι) → Set (V i)}
  {E : Type} [AddCommGroup E] [Module ℂ E] {K : Set E}

variable {κ : Type} [Fintype κ] {U : κ → Type} [∀i,AddCommGroup (U i)] [∀i,Module ℂ (U i)]
  {J : (i : κ) → Set (U i)} {M : ∀i,Mixed (L i)} {N : ∀i,Mixed (J i)} {X : Mixed K}
  (p : To V E) (q : From E U)

def Generates := (⨆i,(p i).range)=⊤
def Separates := (⨅j,(q j).ker)=⊥

theorem push (u : Generates p) (s : ∀i,(M i).Maps X (p i)) (k : ℤ) :
    X.W k=(⨆i,((M i).W k).map (p i)) ∧ X.F k=(⨆i,((M i).F k).map (p i)) := by
  obtain ⟨a,b⟩ := SaitoPresentations.projected (incoming p s) ((onto p).mpr u)
  exact ⟨(congrFun a k).trans (generates p _),(congrFun b k).trans (generates p _)⟩

theorem pull (v : Separates q) (s : ∀j,X.Maps (N j) (q j)) (k : ℤ) :
    X.W k=(⨅j,((N j).W k).comap (q j)) ∧ X.F k=(⨅j,((N j).F k).comap (q j)) := by
  obtain ⟨a,b⟩ := SaitoPresentations.induced (out q s) ((into q).mpr v)
  exact ⟨(congrFun a k).trans (tests q _),(congrFun b k).trans (tests q _)⟩

variable {D : Type} [AddCommGroup D] [Module ℂ D] {H : Set D} {Y : Mixed H}

theorem arrow (u : Generates p) (s : ∀i,(M i).Maps X (p i)) (f : E →ₗ[ℂ] D) (a : RationalMap f K H) :
    X.Maps Y f ↔ ∀i,(M i).Maps Y (f.comp (p i)) := by
  refine ⟨fun t i => compose (s i) t,fun t => ⟨a,fun k => ?_,fun k => ?_⟩⟩
  · rw [(push p u s k).1];exact iSup_le fun i => Submodule.map_le_iff_le_comap.mpr ((t i).weight k)
  rw [(push p u s k).2];exact iSup_le fun i => Submodule.map_le_iff_le_comap.mpr ((t i).hodge k)

theorem checks (v : Separates q) (s : ∀j,X.Maps (N j) (q j)) (f : D →ₗ[ℂ] E) (a : RationalMap f H K) :
    Y.Maps X f ↔ ∀j,Y.Maps (N j) ((q j).comp f) := by
  refine ⟨fun t j => compose t (s j),fun t => ⟨a,fun k => ?_,fun k => ?_⟩⟩
  · rw [(pull q v s k).1];exact fun _ b => (Submodule.mem_iInf _).mpr fun i => (t i).weight k b
  rw [(pull q v s k).2];exact fun _ b => (Submodule.mem_iInf _).mpr fun i => (t i).hodge k b

theorem push_unique (u : Generates p) (s : ∀i,(M i).Maps X (p i)) (X' : Mixed K)
    (t : ∀i,(M i).Maps X' (p i)) : X'=X :=
  Mixed.independent (fun k => by rw [(push p u t k).1,(push p u s k).1])
    (fun k => by rw [(push p u t k).2,(push p u s k).2])

theorem pull_unique (u : Separates q) (s : ∀i,X.Maps (N i) (q i)) (X' : Mixed K)
    (t : ∀i,X'.Maps (N i) (q i)) : X'=X :=
  Mixed.independent (fun k => by rw [(pull q u t k).1,(pull q u s k).1])
    (fun k => by rw [(pull q u t k).2,(pull q u s k).2])


end SharpPeriods.MixedProducts
