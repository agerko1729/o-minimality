module

public import PeriodPureSubcover.Truncation

@[expose] public section

/-! # Filtered lifts of Čech cocycles and primitives -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureSubcover
open Cech AlgebraicPairs Embeddings Leray Hartshorne
variable {l k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {A B : Covering l K}
  {U W : Set (Index l)}
variable {m p : ℕ} {T : Covering m K} (f : Fin m → Fin l) (b : Hom (Refinement.shift A f) T)

def pull := b.total.comp (Refinement.total A f)

theorem chain (u : A.cochains.Cochain) : pull f b (A.cochains.D u) = T.cochains.D (pull f b u) := by
  rw [pull,LinearMap.comp_apply,Refinement.total_D,Hom.total_D];rfl

theorem degree_pull {u} (hg : u ∈ A.cochains.grade k) : pull f b u ∈ T.cochains.grade k :=
  b.graded _ (Refinement.graded _ _ _ hg)

theorem above_pull {u} (hp : Above A p u) : Above T p (pull f b u) := by
  intro n hn;funext i
  rw [pull,LinearMap.comp_apply,Hom.total_apply,Refinement.total_apply,hp n hn,Pi.zero_apply,smul_zero,map_zero]
  rfl

def cycles := (b.cycles k).comp (Refinement.cycles A f k)

theorem cls (u : A.cochains.cycles k) :
    Refinement.pull f k b (A.cochains.classOf k u) = T.cochains.classOf k (cycles f b u) := rfl

structure Good : Prop where
  plain : PlainOrEmpty A
  injective : Injective f
  retained : b.Closed
  localCover : AffineDescent.LocalCover A f

variable {f b} (g : Good f b)
include g
theorem Good.cells (n i) : Bijective (b.cell n i) := bijective_cells b (fun _ => g.plain _) g.retained _ _

theorem Good.kernel (x) : pull f b x = 0 ↔ x ∈ supported A (deleted f) := by
  rw [← Leray.kernel _ _ g.injective]
  constructor
  · intro hx; funext n i
    exact (g.cells n i).1 ((congrFun (congrFun hx n) i).trans (map_zero _).symm)
  intro hx; rw [pull,LinearMap.comp_apply,hx,map_zero]

theorem Good.lift {u} (hg : u ∈ T.cochains.grade k) (hp : Above T p u) :
    ∃ x ∈ A.cochains.grade k, Above A p x ∧ pull f b x = u := by
  choose y hy using fun n i => (g.cells n i).2 (u n i)
  have kill n i (e : u n i = 0) : y n i = 0 := (g.cells n i).1 (by rw [hy,e,map_zero])
  obtain ⟨x,hx,he⟩ := Leray.lift _ f g.injective (u:=y) (fun n i hi => kill n i (hg n i hi))
  let z : A.cochains.Cochain := fun n => if n<p then 0 else x n
  refine ⟨z,fun n i hi => ?_,fun n hn => ite_eq_left hn,?_⟩
  · unfold z; split
    · rfl
    exact hx n i hi
  funext n i
  rw [pull,LinearMap.comp_apply,Hom.total_apply,Refinement.total_apply]
  unfold z
  split
  · rename_i h
    rw [hp n h,Pi.zero_apply,smul_zero,map_zero]; rfl
  rw [←Refinement.total_apply,he,hy]

theorem Good.exact : Filtered A (deleted f) :=
  filtered (deleted_rows f g.plain g.localCover) (Leray.upper f)

theorem Good.lift_cycle (z : T.cochains.cycles k) (hp : Above T p z.val) :
    ∃ w : A.cochains.cycles k, Above A p w.val ∧ cycles f b w = z := by
  obtain ⟨x,hx,ha,he⟩ := g.lift z.prop.1 hp
  have hd := A.cochains.complex A.cancel (k+1) ⟨x,hx,rfl⟩
  have hn : pull f b (A.cochains.D x) = 0 := by rw [chain,he]; exact z.prop.2
  obtain ⟨y,hy,hb,hc,hw⟩ := g.exact _ p _ ((g.kernel _).mp hn) hd ha.d
  have hh : x-y ∈ A.cochains.cycles k :=
    ⟨Submodule.sub_mem _ hx hb.grade,show A.cochains.D (x-y) = 0 by rw [map_sub,hw,sub_self]⟩
  refine ⟨⟨x-y,hh⟩,above_sub ha hc,Subtype.ext ?_⟩
  change pull f b (x-y) = z.val
  rw [map_sub,he,(g.kernel _).mpr hy,sub_zero]

theorem Good.lift_boundary {x : A.cochains.Cochain} (hx : x ∈ A.cochains.cycles k) (hp : Above A p x)
    {u : T.cochains.Cochain} (hu : Before T k u) (ha : Above T p u) (hh : T.cochains.D u = pull f b x) :
    ∃ y, Before A k y ∧ Above A p y ∧ A.cochains.D y = x := by
  cases k with
  | zero =>
    rw [hu.zero rfl,map_zero] at hh
    obtain ⟨y,_,hb,hg,he⟩ := g.exact _ _ _ ((g.kernel _).mp hh.symm) hx hp
    exact ⟨y,hb,hg,he⟩
  | succ k =>
    obtain ⟨v,hv,hg,he⟩ := g.lift hu.grade ha
    have hker : pull f b (x-A.cochains.D v) = 0 := by rw [map_sub,chain,he,hh,sub_self]
    have hb : Before A (k+1) v := Subcover.before_iff.mpr ⟨hv,by omega⟩
    obtain ⟨w,_,hw,hp',hh'⟩ := g.exact _ _ _ ((g.kernel _).mp hker)
      (Submodule.sub_mem _ hx hb.cycle) (above_sub hp hg.d)
    exact ⟨w+v,hw.add hb,above_add hp' hg,by rw [map_add,hh',sub_add_cancel]⟩

end SharpPeriods.PureSubcover
