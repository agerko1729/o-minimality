module

public import PeriodRestriction.Directed
public import PeriodRestriction.Specialization

@[expose] public section

/-!
# Algebraic structure on the stalks of intrinsic classes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

/-! ## Common affine representatives of any finite set of germs -/

section Sites

attribute [local irreducible] Schemes.Regions.covering Embeddings.generators

namespace LocalClass.Germ

open Site TopologicalSpace

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X}
  [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  {k : ℕ} {x : S.left}

def Has (A : Site p f) (h : x ∈ A.openSet) (z : Germ p f k x) := ∃ y : A.Classes k, A.atPoint x h y = z

omit [LocallyOfFiniteType S.hom] [QuasiCompact p.left] in
theorem Has.smaller {A B : Site p f} {h : x ∈ A.openSet} {z : Germ p f k x} (hz : Has A h z)
    (i : B ≤ A) (hb : x ∈ B.openSet) : Has B hb z := by
  obtain ⟨a,ha⟩ := hz
  exact ⟨res i k a,(respects i a x hb).trans ha⟩

omit [LocallyOfFiniteType S.hom] [QuasiCompact p.left] in
theorem has (z : Germ p f k x) : ∃ (A : Site p f) (h : x ∈ A.openSet), Has A h z := by
  induction z using Quot.inductionOn with
  | h a => exact ⟨a.val.site,a.2,a.val.z,rfl⟩

theorem jointly (V : Opens S.left) (hx : x ∈ V) (zs : List (Germ p f k x)) :
    ∃ (A : Site p f) (h : x ∈ A.openSet), A.openSet ≤ V ∧ ∀ z ∈ zs, Has A h z := by
  induction zs with
  | nil =>
    obtain ⟨A,h,i⟩ := below (p := p) (f := f) x V hx
    exact ⟨A,h,i,fun _ hz => (List.not_mem_nil hz).elim⟩
  | cons z zs ih =>
    obtain ⟨A,h,i,ha⟩ := ih
    obtain ⟨B,g,hb⟩ := has z
    obtain ⟨T,hx,ht⟩ := below (p := p) (f := f) x (A.openSet ⊓ B.openSet) ⟨h,g⟩
    have u : T ≤ A := ht.trans inf_le_left
    have v : T ≤ B := ht.trans inf_le_right
    refine ⟨T,hx,(ht.trans inf_le_left).trans i,fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with he | he
    · exact he ▸ hb.smaller v hx
    exact (ha _ he).smaller u hx

theorem two (V : Opens S.left) (hx : x ∈ V) (z w : Germ p f k x) :
    ∃ (A : Site p f) (h : x ∈ A.openSet) (_ : A.openSet ≤ V) (a b : A.Classes k),
      A.atPoint x h a = z ∧ A.atPoint x h b = w := by
  obtain ⟨A,h,i,hz⟩ := jointly V hx [z,w]
  obtain ⟨a,ha⟩ := hz z (by simp)
  obtain ⟨b,hb⟩ := hz w (by simp)
  exact ⟨A,h,i,a,b,ha,hb⟩

theorem three (z w y : Germ p f k x) :
    ∃ (A : Site p f) (h : x ∈ A.openSet) (a b c : A.Classes k),
      A.atPoint x h a = z ∧ A.atPoint x h b = w ∧ A.atPoint x h c = y := by
  obtain ⟨A,h,_,hz⟩ := jointly ⊤ (mem_univ _) [z,w,y]
  obtain ⟨a,ha⟩ := hz z (by simp)
  obtain ⟨b,hb⟩ := hz w (by simp)
  obtain ⟨c,hc⟩ := hz y (by simp)
  exact ⟨A,h,a,b,c,ha,hb,hc⟩

end LocalClass.Germ

end Sites

/-! ## Operations natural under affine restriction -/

section Operation

attribute [local irreducible] Schemes.Regions.covering Embeddings.generators

namespace LocalClass.Germ

open Site TopologicalSpace

variable {S X Y : Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X)
  [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  (k : ℕ) (V : Opens S.left)

/-- An operation on the relative cohomologies natural under
affine restriction. -/
structure Operation where
  op : ∀ (A : Site p f), A.openSet ≤ V → A.Classes k → A.Classes k → A.Classes k
  commutes : ∀ (A B : Site p f) i j (h : B ≤ A) (z w),
    res h k (op A i z w) = op B j (res h k z) (res h k w)

namespace Operation

variable {p f k V} (q : Operation p f k V) {x : S.left}
  (z w v : Germ p f k x)

def gives := ∃ (A : Site p f) (h : x ∈ A.openSet) (i : A.openSet ≤ V) (a b : A.Classes k),
  A.atPoint x h a = z ∧ A.atPoint x h b = w ∧ A.atPoint x h (q.op A i a b) = v

theorem exists_value (hx : x ∈ V) : ∃ v, q.gives z w v := by
  obtain ⟨A,h,i,a,b,ha,hb⟩ := two V hx z w
  exact ⟨_,A,h,i,a,b,ha,hb,rfl⟩

def act (hx : x ∈ V) := (q.exists_value z w hx).choose

variable {z w v}

attribute [local irreducible] Site.res Site.arrow Site.atPoint

theorem unique {v' : Germ p f k x} (h : q.gives z w v) (g : q.gives z w v') : v = v' := by
  obtain ⟨A,ha,i,a,b,h₁,h₂,rfl⟩ := h
  obtain ⟨B,hb,j,c,d,g₁,g₂,rfl⟩ := g
  obtain ⟨T,ht,s,t,he⟩ := (same_iff ha hb a c).mp (h₁.trans g₁.symm)
  obtain ⟨R,hr,s',t',hf⟩ := (same_iff ha hb b d).mp (h₂.trans g₂.symm)
  obtain ⟨C,hc,l⟩ := below (p := p) (f := f) x (T.openSet ⊓ R.openSet) ⟨ht,hr⟩
  have m : C ≤ T := l.trans inf_le_left
  have n : C ≤ R := l.trans inf_le_right
  have u := m.trans s
  have r := m.trans t
  have hv : C.openSet ≤ V := fun _ hx => i (u hx)
  have h₃ : res u k a = res r k c := (twice s m a).symm.trans ((congrArg (res m k) he).trans (twice t m c))
  have h₄ : res u k b = res r k d := (twice s' n b).symm.trans ((congrArg (res n k) hf).trans (twice t' n d))
  refine (same_iff ha hb _ _).mpr ⟨C,hc,u,r,?_⟩
  rw [q.commutes A C i hv u,q.commutes B C j hv r,h₃,h₄]

theorem eval (A : Site p f) (h : x ∈ A.openSet) (i : A.openSet ≤ V) (a b : A.Classes k) :
    q.act (A.atPoint x h a) (A.atPoint x h b) (i h) = A.atPoint x h (q.op A i a b) :=
  q.unique (q.exists_value _ _ (i h)).choose_spec ⟨A,h,i,a,b,rfl,rfl,rfl⟩

end Operation
end LocalClass.Germ

end Operation

/-! ## The additive group on each stalk -/

section Add

attribute [local irreducible] Schemes.Regions.covering Embeddings.generators

namespace LocalClass.Germ

open Site TopologicalSpace

variable {S X Y : Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X)
  [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  (k : ℕ) (x : S.left)

def plus : Operation p f k ⊤ where
  op _ _ z w := z+w
  commutes _ _ _ _ h := (res h k).map_add

def minus : Operation p f k ⊤ where
  op _ _ z _ := -z
  commutes _ _ _ _ h z _ := (res h k).map_neg z

instance : Zero (Germ p f k x) where
  zero :=
    let h := below (p := p) (f := f) x ⊤ (mem_univ _)
    h.choose.atPoint x h.choose_spec.1 0

instance : Add (Germ p f k x) where
  add z w := (plus p f k).act z w (mem_univ _)

instance : Neg (Germ p f k x) where
  neg z := (minus p f k).act z z (mem_univ _)

variable {p f k x} (A : Site p f) (h : x ∈ A.openSet) (a b : A.Classes k)

theorem zero_at : (0 : Germ p f k x) = A.atPoint x h 0 := by
  let H := below (p := p) (f := f) x ⊤ (mem_univ _)
  let B := H.choose
  have hb : x ∈ B.openSet := H.choose_spec.1
  obtain ⟨T,ht,he⟩ := below (p := p) (f := f) x (B.openSet ⊓ A.openSet) ⟨hb,h⟩
  have i : T ≤ B := he.trans inf_le_left
  have j : T ≤ A := he.trans inf_le_right
  exact (same_iff hb h 0 0).mpr ⟨T,ht,i,j,(res i k).map_zero.trans (res j k).map_zero.symm⟩

theorem add_at : A.atPoint x h a + A.atPoint x h b = A.atPoint x h (a+b) :=
  (plus p f k).eval A h le_top a b

theorem neg_at : -A.atPoint x h a = A.atPoint x h (-a) :=
  (minus p f k).eval A h le_top a a

variable (p f k x)

instance : AddCommGroup (Germ p f k x) where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_add z := by
    obtain ⟨A,h,a,rfl⟩ := has z
    rw [zero_at A h,add_at,zero_add]
  add_zero z := by
    obtain ⟨A,h,a,rfl⟩ := has z
    rw [zero_at A h,add_at,add_zero]
  add_assoc z w y := by
    obtain ⟨A,h,a,b,c,rfl,rfl,rfl⟩ := three z w y
    simp only [add_at,add_assoc]
  neg_add_cancel z := by
    obtain ⟨A,h,a,rfl⟩ := has z
    rw [neg_at,add_at,neg_add_cancel,zero_at A h]
  add_comm z w := by
    obtain ⟨A,h,_,a,b,rfl,rfl⟩ := two ⊤ (mem_univ _) z w
    rw [add_at,add_at,add_comm]

end LocalClass.Germ

end Add

/-! ## The action of regular functions on a stalk -/

section Scale

attribute [local irreducible] Schemes.Regions.covering Embeddings.generators

namespace LocalClass.Germ

open Site TopologicalSpace

variable {S X Y : Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X)
  [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  (k : ℕ) {V : Opens S.left}

def scale (r : Γ(S.left,V)) : Operation p f k V where
  op A i a _ := A.patch.regular i r • a
  commutes A B i j h z _ := by
    have he := ConcreteCategory.congr_hom (A.patch.regular_pull i (arrow h) j) r
    rw [(res h k).map_smulₛₗ]
    exact congrArg (· • res h k z) he

instance (x : V) : SMul Γ(S.left,V) (Germ p f k x.val) where
  smul r z := (scale p f k r).act z z x.2

variable {p f k} (x : V) (A : Site p f) (h : x.val ∈ A.openSet) (i : A.openSet ≤ V) (a : A.Classes k)

theorem smul_at (r : Γ(S.left,V)) :
    r • A.atPoint x.val h a = A.atPoint x.val h (A.patch.regular i r • a) :=
  (scale p f k r).eval A h i a a

variable (p f k)

instance : Module Γ(S.left,V) (Germ p f k x.val) where
  smul := (· • ·)
  one_smul z := by
    obtain ⟨T,h,i,a,_,rfl,_⟩ := two V x.2 z z
    rw [smul_at x T h i,map_one,one_smul]
  mul_smul r s z := by
    obtain ⟨T,h,i,a,_,rfl,_⟩ := two V x.2 z z
    rw [smul_at x T h i,smul_at x T h i,smul_at x T h i,map_mul,mul_smul]
  add_smul r s z := by
    obtain ⟨T,h,i,a,_,rfl,_⟩ := two V x.2 z z
    rw [smul_at x T h i,smul_at x T h i,smul_at x T h i,map_add,add_smul,add_at]
  zero_smul z := by
    obtain ⟨T,h,i,a,_,rfl,_⟩ := two V x.2 z z
    rw [smul_at x T h i,map_zero,zero_smul,zero_at T h]
  smul_zero r := by
    obtain ⟨T,h,i⟩ := below (p := p) (f := f) x.val V x.2
    rw [zero_at T h,smul_at x T h i,smul_zero]
  smul_add r z w := by
    obtain ⟨T,h,i,a,b,rfl,rfl⟩ := two V x.2 z w
    rw [add_at,smul_at x T h i,smul_at x T h i,smul_at x T h i,smul_add,add_at]

end LocalClass.Germ

end Scale

/-! ## Stalks and sections admit small models -/

section Small

namespace LocalClass

open TopologicalSpace
variable {S X Y : Space} (p : X ⟶ S) (f : Y ⟶ X)
  [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  (k : ℕ) (x : S.left)

/-- Only one presentation per affine open is needed in
the stalk. In particular the large type of diagrams does
not force large stalks. -/
instance germSmall : Small.{0} (Germ p f k x) := by
  let I := {V : Opens S.left // x ∈ V ∧ ∃ A : Site p f, A.openSet = V}
  let T := fun j : I => j.property.2.choose
  have ht (j : I) : (T j).openSet = j.val := j.property.2.choose_spec
  have hx (j : I) : x ∈ (T j).openSet := (ht j).symm ▸ j.2.1
  let F := fun z : Σ j : I, (T j).Classes k => (T z.1).atPoint x (hx z.1) z.2
  have hf : Function.Surjective F := by
    intro z
    obtain ⟨A,h,a,rfl⟩ := Germ.has z
    let j : I := ⟨A.openSet,h,A,rfl⟩
    have i : T j ≤ A := (ht j).le
    exact ⟨⟨j,Site.res i k a⟩,Site.respects i a x (hx j)⟩
  exact small_of_surjective hf

instance sectionSmall (V : Opens S.left) : Small.{0} (Section p f k V) := by
  unfold Section
  infer_instance

end LocalClass

end Small
end SharpPeriods.LocalPeriods
