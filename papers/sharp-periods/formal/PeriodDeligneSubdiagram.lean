module

public import PeriodDeligneShift
public import PeriodCech.Incoming
public import PeriodCech.Change

@[expose] public section

/-! # Restricting a total complex along a diagram retaining all faces -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSubdiagram
open Deligne DeligneComplex DeligneDiagram DeligneShift AlgebraicBundleLine AlgebraicBundleGM
open AlgebraicBundleDiagram
variable {G H : Diagram.Shape}

abbrev In (G:Diagram.Shape) (j:G.Node) := Σi,G.Edge i j
structure Faces (G H:Diagram.Shape) where
  node : G.Node → H.Node
  level : ∀i,H.level (node i)=G.level i
  edge : ∀i j,G.Edge i j → H.Edge (node i) (node j)
  weight : ∀i j e,H.weight (node i) (node j) (edge i j e)=G.weight i j e
  bijective : ∀j,Bijective (fun a:In G j => (⟨node a.1,edge _ _ a.2⟩:In H (node j)))

namespace Faces
def identity (G:Diagram.Shape) : Faces G G where
  node := id
  level _ := rfl
  edge _ _ := id
  weight _ _ _ := rfl
  bijective _ := bijective_id
variable (r:Faces G H)
theorem sign (i) : H.sign (r.node i)=G.sign i := by simp [Diagram.Shape.sign,r.level]

theorem sums (j) {V:Type} [AddCommMonoid V] (f : ∀i,H.Edge i (r.node j) → V) :
    ∑i,∑e,f i e = ∑i,∑e:G.Edge i j,f (r.node i) (r.edge i j e) := by
  let u (a:In H (r.node j)) := f a.1 a.2
  let e := Equiv.ofBijective _ (r.bijective j)
  exact (Fintype.sum_sigma u).symm.trans ((e.sum_comp u).symm.trans (Fintype.sum_sigma _))
end Faces

structure Maps (r:Faces G H) (A:Block H) (B:Block G) where
  map : ∀i,Map (A.X (r.node i)) (B.X i)
  comm : ∀i j e,Map.Commutes (A.map _ _ (r.edge i j e)) (B.map i j e) (map i) (map j)

namespace Maps
variable {r:Faces G H} {A:Block H} {B:Block G} (g:Maps r A B)
def lin : A.E →ₗ[ℂ] B.E := LinearMap.pi fun i => (g.map i).f.comp (LinearMap.proj (r.node i))
theorem apply (v i) : g.lin v i=(g.map i).f (v (r.node i)) := rfl
theorem vertical (v) : g.lin (A.d v)=B.d (g.lin v) := by
  funext j
  rw [apply,Block.vert,Block.vert,map_smul,r.sign,apply,(g.map j).chain]
theorem horizontal (v) : g.lin (A.h v)=B.h (g.lin v) := by
  funext j
  rw [apply,Block.horiz,Block.horiz,r.sums]
  simp only [map_sum,map_smul,r.weight,apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
  exact congrArg (_ • ·) (g.comm i j e (v (r.node i)))

def total : Map A.total B.total where
  f := g.lin
  chain x := by change B.d _ + B.h _ = g.lin (A.d x+A.h x);rw [map_add,vertical,horizontal]

theorem grade (P:Partition A) (Q:Partition B)
    (w:∀i,(row P (r.node i)).Preserves (row Q i) (g.map i)) : P.grade.Preserves Q.grade g.total :=
  fun k x => funext fun i => w i k (x (r.node i))

theorem respects (P:Partition A) (Q:Partition B) (k n) :
    ((DeligneColumns.columns P).total.W (step k n H)).v ≤
      ((DeligneColumns.columns Q).total.W (step k n G)).v.comap g.total.f := by
  intro x hx
  refine (DeligneShift.support k n _).mpr fun i hi => ?_
  change (g.map i).f (x (r.node i))=0
  rw [(DeligneShift.support k n x).mp hx (r.node i) (by rw [r.level];exact hi),map_zero]
end Maps

end SharpPeriods.DeligneSubdiagram


end

/-! ## Retaining a subsequence of the vertices of an ordered Čech cover -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSubdiagram
open Deligne DeligneComplex DeligneDiagram DeligneShift AlgebraicBundleLine AlgebraicBundleGM
open AlgebraicBundleDiagram
variable {G H : Diagram.Shape}

open Cech Cech.Change
variable {l m:ℕ} {f : Fin m → Fin l} (u : StrictMono f)

include u in
theorem place_mono : StrictMono (place f) := by
  intro i j e
  obtain ⟨b,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) e))
  by_cases p:i=0
  · subst i;simp
  obtain ⟨a,rfl⟩ := Fin.exists_succ_eq_of_ne_zero p
  simp only [at_chart,Fin.succ_lt_succ_iff]
  exact u (Fin.succ_lt_succ_iff.mp e)

include u in
theorem injects : Injective (Cech.Change.target f) := by
  intro i j e
  apply setAt_injective
  apply Finset.image_injective (place_mono u).injective
  rw [←set_target,←set_target,e]

include u in
theorem level (i:Index m) : Cech.level (Cech.Change.target f i)=Cech.level i := by
  rw [Cech.level,Cech.level,set_target,Finset.card_image_of_injective _ (place_mono u).injective]

include u in
theorem adj {i j:Index m} (h:Adj i j) : Adj (Cech.Change.target f i) (Cech.Change.target f j) := by
  obtain ⟨b,hb,e⟩ := h
  refine ⟨place f b,?_,by rw [set_target,set_target,e,Finset.image_insert]⟩
  rw [set_target]
  rintro t
  obtain ⟨c,hc,he⟩ := Finset.mem_image.mp t
  exact hb ((place_mono u).injective he ▸ hc)

def edge (i j:Index m) (e:(shape m).Edge i j) : (shape l).Edge (Cech.Change.target f i) (Cech.Change.target f j) :=
  ⟨0,by simp [adj u (Cech.adj e)]⟩

include u in
theorem parity (s:Finset (Vertex m)) (b:Vertex m) :
    Cube.parity (s.image (place f)) (place f b)=Cube.parity s b := by
  unfold Cube.parity
  rw [Finset.prod_image (place_mono u).injective.injOn]
  simp only [Cube.swapSign,(place_mono u).lt_iff_lt]

theorem weight (i j:Index m) (e:(shape m).Edge i j) :
    (shape l).weight _ _ (edge u i j e)=(shape m).weight i j e := by
  obtain ⟨b,hb,he⟩ := Cech.adj e
  have t : place f b∉setAt (Cech.Change.target f i) := by
    rw [set_target]
    intro x
    obtain ⟨c,hc,ee⟩ := Finset.mem_image.mp x
    exact hb ((place_mono u).injective ee ▸ hc)
  have y : setAt (Cech.Change.target f j) = insert (place f b) (setAt (Cech.Change.target f i)) := by
    rw [set_target,set_target,he,Finset.image_insert]
  change coefficient (Cech.Change.target f i) (Cech.Change.target f j)=coefficient i j
  rw [coefficient_eq t y,coefficient_eq hb he,set_target,parity u]

end SharpPeriods.DeligneSubdiagram


end

/-! ## Bijection on the incoming Čech faces -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSubdiagram
open Deligne DeligneComplex DeligneDiagram DeligneShift AlgebraicBundleLine AlgebraicBundleGM
open AlgebraicBundleDiagram
variable {G H : Diagram.Shape}

open Cech Cech.Change
variable {l m:ℕ} {f : Fin m → Fin l} (u : StrictMono f)
theorem identified {j:Index m} (x y:Incoming j) (e:x.fst=y.fst) : x=y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  change a=c at e;subst c;rw [edge_unique b d]

def incoming (j) (t:Incoming j) : Incoming (Cech.Change.target f j) :=
  ⟨Cech.Change.target f t.1,edge u t.1 j t.2⟩

theorem bijective (j:Index m) : Bijective (incoming u j) := by
  constructor
  · exact fun x y e => identified x y ((injects u) (congrArg Sigma.fst e))
  rintro ⟨i,e⟩
  obtain ⟨b,hb,h⟩ := Cech.adj e
  have hy : b∈setAt (Cech.Change.target f j) := h.symm ▸ Finset.mem_insert_self _ _
  rw [set_target] at hy
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  have r : ((setAt j).erase v).image (place f)=setAt i := by
    rw [Finset.image_erase (place_mono u).injective,←set_target,h,Finset.erase_insert hb]
  have t : Active ((setAt j).erase v) := (image_active f _).mp (r.symm ▸ active i)
  let w : Removable j := ⟨v,hv,t⟩
  refine ⟨edgeOf j w,identified _ _ (setAt_injective ?_)⟩
  change setAt (Cech.Change.target f (drop j w))=setAt i
  rw [set_target,setAt_drop];exact r

def cech : Faces (shape m) (shape l) where
  node := Cech.Change.target f
  level := level u
  edge := edge u
  weight := weight u
  bijective := bijective u

structure Claims : Prop where
  cech : ∀{l m:ℕ}{f:Fin m→Fin l},StrictMono f →
    ∃r:Faces (shape m) (shape l),r.node=Cech.Change.target f
  weights : ∀{G H:Diagram.Shape} {r:Faces G H} {A:Block H} {B:Block G} (g:Maps r A B)
    (P:Partition A) (Q:Partition B) (k:ℕ) (n:ℤ),
      ((DeligneColumns.columns P).total.W (step k n H)).v ≤
      ((DeligneColumns.columns Q).total.W (step k n G)).v.comap g.total.f
theorem verified : Claims :=
  ⟨fun u => ⟨cech u,rfl⟩,@Maps.respects⟩

end SharpPeriods.DeligneSubdiagram
