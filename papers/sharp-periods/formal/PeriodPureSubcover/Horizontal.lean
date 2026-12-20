module

public import PeriodAffineDescent.Singular

@[expose] public section

/-! # Horizontal acyclicity on ordinary affine intersection diagrams -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureSubcover
open Cech AlgebraicPairs Embeddings Leray Hartshorne
variable {l k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {A B : Covering l K}
  {U W : Set (Index l)}
/-- Vanishing of the supported horizontal cohomology on each
homogeneous component. -/
def Horizontal (A : Covering l K) (U : Set (Index l)) :=
  ∀ k x, x ∈ supported A U → x ∈ A.cochains.grade k → A.cochains.H x = 0 →
    ∃ y ∈ supported A U, Before A k y ∧ A.cochains.H y = x

theorem grade_H {x : A.cochains.Cochain} (h : x ∈ A.cochains.grade k) :
    A.cochains.H x ∈ A.cochains.grade (k+1) := by
  intro n j he
  rw [Algebras.H_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : (shape l).level j = (shape l).level i+1
  · rw [h n i (by omega),map_zero]
  rw [Algebras.edge_zero _ _ _ _ hi,LinearMap.zero_apply]

theorem before_H {x : A.cochains.Cochain} (h : Before A k x) :
    A.cochains.H x ∈ A.cochains.grade k := by
  cases k with
  | zero => rw [h.zero rfl,map_zero]; exact Submodule.zero_mem _
  | succ k => exact grade_H h.grade

theorem horizontal_of_rows (h : Rows A U) : Horizontal A U := by
  intro k x hx hg hc
  choose y hy he using fun n => h x hx n (congrFun hc n)
  let z : A.cochains.Cochain := fun n => Leray.cut A k n (y n) n
  refine ⟨z,fun n j hj => by simp only [z,Leray.cut,hy n n j hj,ite_self],
    fun n j hj => ite_eq_right (fun e => hj e.2),?_⟩
  funext n
  exact Leray.cut_row (he n) hg

/-- A closed map of diagrams acts bijectively on completed
form modules if the source ideal is zero or the unit ideal. -/
def PlainOrEmpty (A : Covering l K) := ∀ i,A.ideal i = ⊥ ∨ A.ideal i = ⊤

omit [Algebra ℂ K] in
theorem cell_equiv {R T : Type} [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {I : Ideal R} {J : Ideal T} (f : R →ₐ[K] T) (hf : Surjective f) (h : I=J.comap f)
    (g : I=⊥ ∨ I=⊤) (e : I ≤ J.comap f) (n : ℕ) : Bijective (DeRham.transfer f e n) := by
  rcases g with g | g
  · have hh : Injective f := by
      intro x y a
      have b : x-y ∈ I := by
        rw [h]
        change f (x-y) ∈ J
        rw [map_sub,a,sub_self]; exact J.zero_mem
      rw [g] at b
      exact sub_eq_zero.mp b
    let t := AlgEquiv.ofBijective f ⟨hh,hf⟩
    let u := t.symm.toAlgHom
    have v (x) : f (u x) = x := t.apply_symm_apply x
    have w (x) : u (f x) = x := t.symm_apply_apply x
    have a : J ≤ I.comap u := by
      intro x hx
      change u x ∈ I
      rw [h]
      change f (u x) ∈ J
      rwa [v]
    let s := DeRham.transfer u a n
    have hs : LeftInverse s (DeRham.transfer f e n) := by
      intro x
      have eq : u.comp f = AlgHom.id K R := AlgHom.ext w
      rw [show s = DeRham.transfer u a n from rfl, ← DeRham.transfer_comp f e u a (fun _ hx => a (e hx))]
      simp only [eq,DeRham.transfer_id]
    have ht : RightInverse s (DeRham.transfer f e n) := by
      intro x
      have eq : f.comp u = AlgHom.id K T := AlgHom.ext v
      rw [show s = DeRham.transfer u a n from rfl, ← DeRham.transfer_comp u a f e (fun _ hx => e (a hx))]
      simp only [eq,DeRham.transfer_id]
    exact ⟨hs.injective,ht.surjective⟩
  have ht : J = ⊤ := (Ideal.eq_top_iff_one _).mpr (by
    rw [← map_one f]
    exact e (by rw [g]; trivial))
  have := Subcover.empty (K:=K) n g
  have := Subcover.empty (K:=K) n ht
  exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun x => ⟨0,Subsingleton.elim _ _⟩⟩

theorem bijective_cells (f : Hom A B) (g : PlainOrEmpty A) (h : f.Closed) (n i) :
    Bijective (f.cell n i) := cell_equiv _ (h i).1 (h i).2 (g i) (f.along i) n

theorem reflect (f : Hom A B) (g : PlainOrEmpty A) (h : f.Closed) (a : Horizontal B U) :
    Horizontal A U := by
  have b := bijective_cells f g h
  intro k x hx hg he
  obtain ⟨y,hy,hy',hh⟩ := a k (f.total x) (Subcover.transfer_supp _ hx) (f.graded _ hg)
    (by rw [←f.total_H,he,map_zero])
  choose z hz using fun n i => (b n i).2 (y n i)
  have eq : f.total z = y := funext fun n => funext fun i => hz n i
  have kill n i (e : y n i = 0) : z n i = 0 := (b n i).1 (by rw [hz,e,map_zero])
  refine ⟨z,fun n i hi => kill n i (hy n i hi),fun n i hi => kill n i (hy' n i hi),?_⟩
  have ee : f.total (A.cochains.H z) = f.total x := by rw [f.total_H,eq,hh]
  exact funext fun n => funext fun i => (b n i).1 (congrFun (congrFun ee n) i)

end SharpPeriods.PureSubcover
