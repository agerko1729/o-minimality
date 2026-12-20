module

public import PeriodDeligneDiagram.Split

@[expose] public section

/-! # Opposition on finite products -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneDiagram
open Deligne DeligneComplex AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {G : Diagram.Shape} {C D : Block G} (P : Partition C) (Q : Partition D)

variable {ι : Type} {V : ι → Type} [∀i,AddCommGroup (V i)] [∀i,Module ℂ (V i)]
    (X : ∀i,Flags (V i))

def family : Flags (∀i,V i) where
  flag s p := box (fun i => (X i).flag s p)
  down s _ _ h := box_mono (fun i => (X i).down s h)

theorem bounded [Finite ι] (h : ∀i,(X i).Finite) : (family X).Finite := by
  intro s
  choose a ha using fun i => (h i s).1
  choose b hb using fun i => (h i s).2
  obtain ⟨x,hx⟩ := (Set.finite_range a).bddBelow
  obtain ⟨y,hy⟩ := (Set.finite_range b).bddAbove
  refine ⟨⟨x,top_unique ?_⟩,⟨y,bot_unique ?_⟩⟩
  · intro v _ i
    apply (X i).down s (hx ⟨i,rfl⟩)
    rw [ha];exact Submodule.mem_top
  intro v hv
  apply funext
  intro i
  have he : v i∈(X i).flag s (b i) := (X i).down s (hy ⟨i,rfl⟩) (hv i)
  rw [hb] at he
  exact he

theorem pure [Finite ι] {k : ℤ} (h : ∀i,(X i).Pure k) : (family X).Pure k where
  finite := bounded X (fun i => (h i).finite)
  opposed s p := by
    constructor
    · apply Submodule.disjoint_def.mpr
      intro x hx hy
      exact funext fun i => Submodule.disjoint_def.mp ((h i).opposed s p).disjoint (x i) (hx i) (hy i)
    apply codisjoint_iff_le_sup.mpr
    intro x _
    choose a ha b hb e using fun i => (h i).split s p (x i)
    exact Submodule.mem_sup.mpr ⟨a,ha,b,hb,funext e⟩

namespace Weights

variable {P} (T : Weights P) (F : Forms P) (n : ℕ) (k : ℤ)

theorem strict (h : ∀i,((T.node i).layer n).Strict (F.node i)) :
    (T.total.layer n).Strict F.total := by
  intro k p x hx hg hd
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp hd
  have hs (i) : ∃ y∈((T.node i).W (n+1)).v,y∈(F.node i).sub p ∧
      proj (row P i) k y=y ∧ (C.X i).d (x i)-(C.X i).d y∈((T.node i).W n).v := by
    apply h i k p _ (hx i) ((degree P k x i).symm.trans (congrFun hg i))
    apply (T.differential n hx i _ le_sup_right).mp
    exact Submodule.mem_sup.mpr ⟨a i,ha i,b i,hb i,congrFun e i⟩
  choose y hy hf he hd using hs
  refine ⟨y,hy,hf,funext fun i => (degree P k y i).trans (he i),?_⟩
  rw [← map_sub]
  intro i
  apply (T.differential n ((T.total.W (n+1)).v.sub_mem hx hy) i _ le_rfl).mpr
  change (C.X i).d (x i-y i)∈((T.node i).W n).v
  rw [map_sub]
  exact hd i

variable (R : T.total.Reality) (J : ∀i k,Conjugation (((T.node i).layer n).coh k))

def Compatible := ∀ k v i,T.split n k ((R.layer n k).bar v) i = (J i k).bar (T.split n k v i)

theorem opposes (e : T.Compatible n R J) (w : ℤ)
    (h : ∀i,(((T.node i).layer n).flags k (F.node i) (J i k)).Pure w) :
    (Levels.layerFlags R F.total n k).Pure w := by
  let X i := ((T.node i).layer n).flags k (F.node i) (J i k)
  have t : (Levels.layerFlags R F.total n k).Identifies (family X) (T.split n k) := by
    rintro (_|_) p x
    · exact (T.member n k F p x).symm
    change (∀i,(J i k).bar (T.split n k x i)∈((T.node i).layer n).Hodge k (F.node i) p) ↔
      (R.layer n k).bar x ∈ (T.total.layer n).Hodge k F.total p
    simp only [T.member,e k x]
  exact (pure X h).move t.symm

end Weights

end SharpPeriods.DeligneDiagram


end

/-! ## The comparison of a diagram through any filtered zigzag -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneDiagram
open Deligne DeligneComplex AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {G : Diagram.Shape} {C D : Block G} (P : Partition C) (Q : Partition D)

variable {P Q} {T : Weights P} {S : Weights Q}

/-- A simultaneous comparison on the total complexes and the individual nodes. -/
structure Bridge (T : Weights P) (S : Weights Q) where
  node : ∀i,Levels.Passage (T.node i) (S.node i)
  total : Levels.Passage T.total S.total
  eqn : ∀n k x i,S.split n k (total.grade n k x) i = (node i).grade n k (T.split n k x i)

namespace Bridge
variable (e : Bridge T S)

def symm : Bridge S T where
  node i := (e.node i).symm
  total := e.total.symm
  eqn n k y i := by
    obtain ⟨x,rfl⟩ := (e.total.grade n k).surjective y
    change T.split n k ((e.total.grade n k).symm _) i = ((e.node i).grade n k).symm _
    rw [e.eqn,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

def trans {B : Block G} {U : Partition B} {V : Weights U} (f : Bridge S V) : Bridge T V where
  node i := (e.node i).trans (f.node i)
  total := e.total.trans f.total
  eqn n k x i := (f.eqn n k _ i).trans (congrArg _ (e.eqn n k x i))

end Bridge

variable (p : C.Morphism D)
def Maps (T : Weights P) (S : Weights Q) := ∀i,Levels.Filtered (T.node i) (S.node i) (p.map i).f

namespace Maps
variable {p} (e : Maps p T S)
include e

theorem filtered : Levels.Filtered T.total S.total p.total.f where
  degree := P.preserves Q p (fun i => (e i).degree)
  diff := p.total.chain
  weight _ _ hv i := (e i).weight _ (hv i)

theorem diagonal (n k x i) : S.split n k (e.filtered.grade n k x) i =
    (e i).grade n k (T.split n k x i) := by
  obtain ⟨u,rfl⟩ := (T.total.layer n).onto k x
  rfl

theorem quasi (r : ∀i,(e i).Quasi) : e.filtered.Quasi := by
  intro n k
  constructor
  · intro x y h
    apply (T.split n k).injective
    funext i
    apply (r i n k).1
    rw [← e.diagonal,← e.diagonal,h]
  intro x
  choose y hy using fun i => (r i n k).2 (S.split n k x i)
  obtain ⟨v,hv⟩ := (T.split n k).surjective y
  refine ⟨v,(S.split n k).injective (funext fun i => ?_)⟩
  rw [e.diagonal,hv,hy]

def bridge (r : ∀i,(e i).Quasi) : Bridge T S :=
  ⟨fun i => (r i).passage,(e.quasi r).passage,e.diagonal⟩

end Maps

/-- A system of conjugations which on the weight grades acts node by node. -/
structure Reality (T : Weights P) where
  node : ∀i,(T.node i).Reality
  total : T.total.Reality
  compatible : ∀n,T.Compatible n total (fun i => (node i).layer n)

def Bridge.pull (g : Bridge T S) (R : Reality S) : Reality T where
  node i := (g.node i).pull (R.node i)
  total := g.total.pull R.total
  compatible n k x i := by
    change T.split n k (g.symm.total.grade n k ((R.total.layer n k).bar (g.total.grade n k x))) i =
      (g.symm.node i).grade n k (((R.node i).layer n k).bar ((g.node i).grade n k (T.split n k x i)))
    rw [g.symm.eqn,R.compatible,g.eqn]

theorem Reality.deligne (R : Reality T) (F : Forms P) {b : ℤ} {l : ℕ}
    (h : ∀i,Levels.Hypotheses (R.node i) (F.node i) b l) :
    Levels.Hypotheses R.total F.total b l where
  strict n hn := T.strict F n (fun i => (h i).strict n hn)
  pure n hn k := T.opposes F n k _ _ (R.compatible n) _ (fun i => (h i).pure n hn k)

end SharpPeriods.DeligneDiagram


end

/-! ## Conjugation of diagram cochains -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneDiagram
open Deligne DeligneComplex AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {G : Diagram.Shape} {C D : Block G} (P : Partition C) (Q : Partition D)

def Real (G : Diagram.Shape) := ∀i j e,star (G.weight i j e)=G.weight i j e
theorem sign (i : G.Node) : star (G.sign i)=G.sign i := by simp [Diagram.Shape.sign]

variable {P} (J : ∀i,Conjugation (C.X i).E)

def conjugation : Conjugation C.total.E where
  bar := { toFun x i := (J i).bar (x i)
           map_add' x y := funext fun i => map_add (J i).bar (x i) (y i)
           map_smul' c x := funext fun i => map_smulₛₗ (J i).bar c (x i) }
  invol x := funext fun i => (J i).invol (x i)

structure Conjugates (T : Weights P) : Prop where
  real : Real G
  filtered : ∀i,Levels.Filtered (T.node i) (T.node i) (J i).bar
  commutes : ∀i j e,(J i).Real (J j) (C.map i j e).f

namespace Conjugates
variable {J} {T : Weights P} (h : Conjugates J T)
include h

theorem total : Levels.Filtered T.total T.total (conjugation J).bar where
  degree k x := funext fun i => (h.filtered i).degree k (x i)
  weight n _ hv i := (h.filtered i).weight n (hv i)
  diff x := by
    funext j
    change C.d ((conjugation J).bar x) j + C.h ((conjugation J).bar x) j = (J j).bar (C.d x j+C.h x j)
    rw [map_add]
    apply congrArg₂ (· + ·)
    · rw [C.vert,C.vert,map_smulₛₗ,show starRingEnd ℂ (G.sign j)=G.sign j from sign j]
      exact congrArg _ ((h.filtered j).diff (x j))
    rw [C.horiz,C.horiz,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smulₛₗ,show starRingEnd ℂ (G.weight i j e)=G.weight i j e from h.real i j e]
    exact congrArg _ (h.commutes i j e (x i))

def reality : Reality T where
  total := Levels.induced _ h.total
  node i := Levels.induced _ (h.filtered i)
  compatible n k x i := by
    obtain ⟨v,rfl⟩ := (T.total.layer n).onto k x
    rfl

end Conjugates

end SharpPeriods.DeligneDiagram
