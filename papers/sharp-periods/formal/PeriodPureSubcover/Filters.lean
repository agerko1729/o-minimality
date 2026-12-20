module

public import PeriodPureSubcover.Lifting

@[expose] public section

/-! # Isomorphisms on filtered cohomology and invariance of strictness -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureSubcover
open Cech AlgebraicPairs Embeddings Leray Hartshorne
variable {l k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {A B : Covering l K}
  {U W : Set (Index l)}
def formSteps (A : Covering l K) (p : ℤ) : Submodule K A.cochains.Cochain where
  carrier := {x | Above A p.toNat x}
  zero_mem' _ _ := rfl
  add_mem' := above_add
  smul_mem' _ _ hx := fun n hn => by
    funext i
    rw [Pi.smul_apply,Pi.smul_apply,hx n hn,Pi.zero_apply,smul_zero]

def flag (A : Covering l K) (k : ℕ) (p : ℤ) : Submodule K (A.cochains.Cohomology k) :=
  ((formSteps A p).comap (A.cochains.cycles k).subtype).map (A.cochains.classOf k)

def Strict (A : Covering l K) := ∀ (k p : ℕ) x, x ∈ A.cochains.grade k → Above A p (A.cochains.D x) →
  ∃ y ∈ A.cochains.grade k, Above A p y ∧ A.cochains.D y = A.cochains.D x

theorem start (x : A.cochains.Cochain) : Above A 0 x := fun _ e => (Nat.not_lt_zero _ e).elim

theorem before {x : A.cochains.Cochain} (h : x ∈ A.cochains.grade k) : Before A (k+1) x :=
  Subcover.before_iff.mpr ⟨h,by omega⟩

variable {m : ℕ} {T : Covering m K} (f : Fin m → Fin l) (b : Hom (Refinement.shift A f) T)

theorem flag_mono (k p) : ∀ x ∈ flag A k p, Refinement.pull f k b x ∈ flag T k p := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨cycles f b z,above_pull f b hz,(cls f b z).symm⟩

variable {f b} (g : Good f b)
include g

theorem Good.flag (k p) : (flag A k p).map (Refinement.pull f k b) = flag T k p := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (flag_mono f b k p)) ?_
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨v,hv,he⟩ := g.lift_cycle z hz
  exact ⟨_,⟨v,hv,rfl⟩,by rw [cls,he]⟩

theorem Good.bijective (k : ℕ) : Bijective (Refinement.pull f k b) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x he
    obtain ⟨z,rfl⟩ := A.cochains.surj k x
    rw [cls,←(T.cochains.classOf k).map_zero,T.cochains.same,Submodule.coe_zero,sub_zero] at he
    rw [←(A.cochains.classOf k).map_zero,A.cochains.same,Submodule.coe_zero,sub_zero]
    cases k with
    | zero =>
      obtain ⟨y,_,hy,_,hz⟩ := g.exact _ _ _ ((g.kernel _).mp he) z.prop (start _)
      rw [hy.zero rfl,map_zero] at hz
      exact hz.symm
    | succ k =>
      obtain ⟨u,hu,hx⟩ := he
      obtain ⟨y,hy,_,eq⟩ := g.lift_boundary z.prop (start _) (before hu) (start _) hx
      exact ⟨y,hy.grade,eq⟩
  intro x
  obtain ⟨z,rfl⟩ := T.cochains.surj k x
  obtain ⟨u,_,rfl⟩ := g.lift_cycle z (start _)
  exact ⟨_,cls f b u⟩

theorem Good.strict : Strict A ↔ Strict T := by
  constructor
  · intro h k p x hx hp
    obtain ⟨z,hz,he⟩ := g.lift_cycle ⟨T.cochains.D x,(before hx).cycle⟩ hp
    have eq : T.cochains.D x = pull f b z.val := (congrArg Subtype.val he).symm
    obtain ⟨u,hu,_,hw⟩ := g.lift_boundary z.prop (start _) (before hx) (start _) eq
    obtain ⟨v,hv,ha,hb⟩ := h k p u hu.grade (by rw [hw]; exact hz)
    exact ⟨_,degree_pull f b hv,above_pull f b ha,by rw [←chain,hb,hw,eq]⟩
  intro h k p x hx hp
  obtain ⟨u,hu,hv,hw⟩ := h k p (pull f b x) (degree_pull f b hx) (by rw [←chain]; exact above_pull f b hp)
  obtain ⟨y,hy,he,hg⟩ := g.lift_boundary (before hx).cycle hp (before hu) hv (hw.trans (chain f b x).symm)
  exact ⟨y,hy.grade,he,hg⟩

end SharpPeriods.PureSubcover
