module

public import PeriodRelativeBettiBaseChange.Embed

@[expose] public section

/-!
# Semialgebraicity of a union of charts with semialgebraic overlap graphs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open SharpLN.LN Set Topology Stokes.Description Hyperdescent
open scoped Classical
namespace Padding

variable {X : Type} [TopologicalSpace X] (C D : Patch X)

def overlap (v : RealSpace C.dim) (w : RealSpace D.dim) :=
  ∃ (x : C.region) (y : D.region), x.val = v ∧ y.val = w ∧ C.f x = D.f y

def Compatible := ∀ {k} {p : RealSpace k → RealSpace C.dim} {q : RealSpace k → RealSpace D.dim},
  Tuple p → Tuple q → Described (fun z => overlap C D (p z) (q z))

def block (v : RealSpace C.dim) (w : Option (Fin D.dim) → ℝ) :=
  ((¬∃ t, overlap C D v t) → w = 0) ∧ (∀ t, overlap C D v t → map t = w)

theorem block_iff (x : C.region) (w : Option (Fin D.dim) → ℝ) :
    block C D x.val w ↔ pad D (C.f x) = w := by
  have eq (t) : overlap C D x.val t ↔ ∃ y : D.region, y.val = t ∧ C.f x = D.f y := by
    constructor
    · rintro ⟨v,u,he,h',e⟩
      exact ⟨u,h',Subtype.ext he ▸ e⟩
    exact fun ⟨u,h,h'⟩ => ⟨x,u,rfl,h,h'⟩
  have iff' : (∃ t, overlap C D x.val t) ↔ C.f x ∈ range D.f :=
    ⟨fun ⟨_,ht⟩ => let ⟨y,_,he⟩ := (eq _).mp ht;⟨y,he.symm⟩,fun ⟨y,hy⟩ => ⟨_,(eq _).mpr ⟨y,rfl,hy.symm⟩⟩⟩
  constructor
  · rintro ⟨h,k⟩
    by_cases he : C.f x ∈ range D.f
    · obtain ⟨y,hy⟩ := he
      rw [← hy,on];exact k _ ((eq _).mpr ⟨y,rfl,hy.symm⟩)
    rw [off D he,h (mt iff'.mp he)]
  rintro rfl
  refine ⟨fun h => off D (mt iff'.mpr h),fun t ht => ?_⟩
  obtain ⟨y,rfl,he⟩ := (eq _).mp ht
  rw [he,on]

theorem blocked (h : Compatible C D) {k} {p : RealSpace k → RealSpace C.dim}
    {q : RealSpace k → Option (Fin D.dim) → ℝ} (hp : Tuple p) (hq : Tuple q) :
    Described (fun z => block C D (p z) (q z)) := by
  have he : Described (fun z => ∃ t,overlap C D (p z) t) :=
    Described.ex fun hf hg => h (hp.pre hf) hg
  have hh : Described (fun z => ∃ t,¬(overlap C D (p z) t → map t = q z)) :=
    Described.ex fun hf hg => ((h (hp.pre hf) hg).imp (described hg (hq.pre hf))).neg
  exact (he.neg.imp (hq.eqv (fun _ => Stokes.Description.Poly.const 0))).both
    (hh.neg.of_iff (fun _ => by simp only [not_exists,not_not]))

namespace Collection

variable {m} (A : Collection X m)

def Coherent := ∀ i j, Compatible (A.C i) (A.C j)

theorem tame {P : Set X} (h : A.Coherent) (hp : ∀ i, (A.C i).Valid (· ∈ P)) :
    Described (· ∈ A.store '' P) := by
  have test (i : Fin m) : Described (fun z =>
      ∃ x, x ∈ (A.C i).region ∧ (hp i).choose x ∧ ∀ j,block (A.C i) (A.C j) x (A.atIndex z j)) := by
    apply Described.ex
    intro k g x hg hx
    exact ((A.C i).tame.pull hx).both (((hp i).choose_spec.1.pull hx).both
      (Described.all fun j => blocked _ _ (h i j) hx (fun n => Tuple.copy hg _)))
  refine (Described.any test).of_iff fun z => ?_
  constructor
  · rintro ⟨i,x,hx,he,hs⟩
    let y : (A.C i).region := ⟨x,hx⟩
    refine ⟨_,((hp i).choose_spec.2 y).mpr he,A.equal fun j => ?_⟩
    rw [coords]
    exact (block_iff _ _ y _).mp (hs j)
  rintro ⟨x,hx,rfl⟩
  obtain ⟨i,y,rfl⟩ := A.covers x
  refine ⟨i,y.val,y.2,((hp i).choose_spec.2 y).mp hx,fun j => ?_⟩
  exact (block_iff _ _ _ _).mpr (A.coords _ _).symm

theorem model (h : A.Coherent) : Described (· ∈ A.ambient) := by
  simpa only [image_univ] using A.tame (P := univ) h (fun _ => ⟨_,Described.const True,fun _ => Iff.rfl⟩)

end Collection
end Padding

end SharpPeriods.RelativeBetti.BaseChange
