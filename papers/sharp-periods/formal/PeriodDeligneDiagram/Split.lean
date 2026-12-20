module

public import PeriodDeligneComplex

@[expose] public section

/-! # Weight filtrations on total complexes of diagrams -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneDiagram
open Deligne DeligneComplex AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {G : Diagram.Shape} {C D : Block G} (P : Partition C) (Q : Partition D)

variable {ι : Type} {M : ι → Type} [∀i,AddCommGroup (M i)] [∀i,Module ℂ (M i)]

def box (X : ∀i,Submodule ℂ (M i)) : Submodule ℂ (∀i,M i) where
  carrier := {x | ∀i,x i ∈ X i}
  add_mem' hx hy i := (X i).add_mem (hx i) (hy i)
  zero_mem' i := (X i).zero_mem
  smul_mem' c _ hx i := (X i).smul_mem c (hx i)

theorem box_bot : box (fun i => (⊥ : Submodule ℂ (M i)))=⊥ :=
  bot_unique (fun _ hx => funext hx)
theorem box_top : box (fun i => (⊤ : Submodule ℂ (M i)))=⊤ :=
  top_unique (fun _ _ _ => Submodule.mem_top)
theorem box_mono {X Y : ∀i,Submodule ℂ (M i)} (h : ∀i,X i ≤ Y i) : box X ≤ box Y :=
  fun _ hx i => h i (hx i)

abbrev row (i : G.Node) : Grade (C.X i) :=
  ⟨P.cut i,P.idem i,P.up i,P.zero i⟩

theorem degree (k : ℤ) (v : C.E) (i : G.Node) :
    proj P.grade k v i = proj (row P i) k (v i) := by
  cases k <;> rfl

theorem vertical (M : ∀i,Face (row P i)) {v : C.E} (h : ∀i,v i∈(M i).v) (j) :
    C.d v j∈(M j).v := (M j).v.smul_mem _ ((M j).diff (h j))

theorem horizontal (M N : ∀i,Face (row P i))
    (g : ∀i j e,(M i).v ≤ (N j).v.comap (C.map i j e).f)
    {v : C.E} (h : ∀i,v i∈(M i).v) (j) : C.h v j∈(N j).v := by
  rw [C.horiz]
  exact (N j).v.sum_mem (fun i _ => (N j).v.sum_mem (fun e _ =>
    (N j).v.smul_mem _ (g i j e (h i))))

def assembled (M : ∀i,Face (row P i))
    (g : ∀i j e,(M i).v ≤ (M j).v.comap (C.map i j e).f) : Face P.grade where
  v := box (fun i => (M i).v)
  proj k v hv i := by rw [degree];exact (M i).proj k (hv i)
  diff _ hv i := (M i).v.add_mem (vertical P M hv i) (horizontal P M M g hv i)

/-- An extra step of weight is lost along each horizontal arrow. -/
structure Weights where
  node : ∀i,Levels (row P i)
  loss : ∀n i j e, ((node i).W (n+1)).v ≤ ((node j).W n).v.comap (C.map i j e).f

/-- Horizontal arrows preserve form degree. -/
structure Forms where
  node : ∀i,Filtration (row P i)
  keeps : ∀p i j e,(node i).sub p ≤ ((node j).sub p).comap (C.map i j e).f

variable {P}
namespace Weights
variable (T : Weights P)
def face (n : ℕ) := assembled P (fun i => (T.node i).W n)
  (fun i j e => ((T.node i).step n).trans (T.loss n i j e))

theorem members (n : ℕ) (v : C.E) : v∈(T.face n).v ↔ ∀i,v i∈((T.node i).W n).v := Iff.rfl

def total : Levels P.grade where
  W := T.face
  first := by
    have eq : (T.face 0).v = (Face.bot P.grade).v := by
      change box _ = ⊥
      simp only [Levels.first,Face.bot,box_bot]
    cases h : T.face 0
    rw [h] at eq
    cases eq; rfl
  mono _ _ h := box_mono (fun i => (T.node i).mono h)

theorem full (n : ℕ) (h : ∀i,((T.node i).W n).v=⊤) : (T.total.W n).v=⊤ :=
  top_unique (fun v _ i => by change v i∈((T.node i).W n).v;rw [h];exact Submodule.mem_top)

theorem lower (n : ℕ) {x : C.E} (hx : x∈(T.total.W (n+1)).v) : C.h x∈(T.total.W n).v :=
  horizontal P _ _ (T.loss n) hx

end Weights
namespace Forms
variable (F : Forms P)
def face (p : ℤ) := assembled P (fun i => Face.step (F.node i) p) (F.keeps p)
def total : Filtration P.grade where
  sub p := (F.face p).v
  down _ _ h := box_mono (fun i => (F.node i).down h)
  diff p := (F.face p).diff
  part k p := (F.face p).proj k
theorem members (p : ℤ) (v : C.E) : v∈F.total.sub p ↔ ∀i,v i∈(F.node i).sub p := Iff.rfl
end Forms

end SharpPeriods.DeligneDiagram


end

/-! ## A weight layer splits into one complex for each node -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneDiagram
open Deligne DeligneComplex AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {G : Diagram.Shape} {C D : Block G} (P : Partition C) (Q : Partition D)

variable {P} (T : Weights P) (n : ℕ) (k : ℤ)

namespace Weights

theorem differential {x : C.E} (hx : x∈(T.total.W (n+1)).v)
    (i : G.Node) (U : Submodule ℂ (C.X i).E) (hU : ((T.node i).W n).v ≤ U) :
    C.total.d x i∈U ↔ (C.X i).d (x i)∈U := by
  have he : C.h x i∈U := hU (T.lower n hx i)
  have hs : G.sign i ≠ 0 := (flag G).nz i
  change G.sign i • (C.X i).d (x i) + C.h x i∈U ↔ _
  rw [U.add_mem_iff_left he,U.smul_mem_iff hs]

theorem cycles (x : C.E) : x∈(T.total.layer n).cycles k ↔ ∀i, x i∈((T.node i).layer n).cycles k := by
  constructor
  · intro hx i
    obtain ⟨v,hv⟩ := hx.2
    exact ⟨⟨hx.1.1 i,(T.differential n hx.1.1 i _ le_rfl).mp (hx.1.2 i)⟩,
      v i,(degree P k v i).symm.trans (congrFun hv i)⟩
  intro hx
  have hw : x∈(T.total.W (n+1)).v := fun i => (hx i).1.1
  refine ⟨⟨hw,fun i => (T.differential n hw i _ le_rfl).mpr (hx i).1.2⟩,x,funext fun i => ?_⟩
  rw [degree]
  exact ((T.node i).layer n).degree k ⟨x i,hx i⟩

theorem bounds (x : C.E) :
    x ∈ (T.total.W n).v ⊔ (T.total.W (n+1)).v.map C.total.d ↔
      ∀i,x i ∈ ((T.node i).W n).v ⊔ ((T.node i).W (n+1)).v.map (C.X i).d := by
  constructor
  · rw [Submodule.mem_sup]
    rintro ⟨v,hv,_,⟨w,hw,rfl⟩,rfl⟩ i
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hv i))
      ((T.differential n hw i _ le_sup_left).mpr (Submodule.mem_sup_right ⟨_,hw i,rfl⟩))
  intro h
  have he (i) : ∃ v∈((T.node i).W (n+1)).v, x i-G.sign i • (C.X i).d v∈((T.node i).W n).v := by
    obtain ⟨t,ht,_,⟨u,hu,rfl⟩,eu⟩ := Submodule.mem_sup.mp (h i)
    refine ⟨(G.sign i)⁻¹ • u,Submodule.smul_mem _ _ hu,?_⟩
    rw [map_smul,smul_inv_smul₀ (show G.sign i ≠ 0 from (flag G).nz i),← eu,add_sub_cancel_right]
    exact ht
  choose v hv he' using he
  have hw : v∈(T.total.W (n+1)).v := hv
  refine Submodule.mem_sup.mpr ⟨x-C.total.d v,?_,_,⟨v,hw,rfl⟩,sub_add_cancel ..⟩
  intro i
  change x i-(G.sign i • (C.X i).d (v i)+C.h v i) ∈ ((T.node i).W n).v
  rw [sub_add_eq_sub_sub]
  exact Submodule.sub_mem _ (he' i) (T.lower n hw i)

theorem project (i : G.Node) :
    (T.total.layer n).Action ((T.node i).layer n) k k (LinearMap.proj i) :=
  ⟨fun v hv => (T.cycles n k v).mp hv i,fun v hv => (T.bounds n v).mp hv i⟩

abbrev group := ∀i,((T.node i).layer n).coh k
def projections : (T.total.layer n).coh k →ₗ[ℂ] T.group n k :=
  LinearMap.pi (fun i => (T.project n k i).map)
theorem eqn (x : (T.total.layer n).cycles k) (i) :
    T.projections n k ((T.total.layer n).cls k x) i = ((T.node i).layer n).cls k ((T.project n k i).z x) := rfl

def assemble (v : ∀i,((T.node i).layer n).cycles k) : (T.total.layer n).cycles k :=
  ⟨fun i => (v i).val,(T.cycles n k _).mpr (fun i => (v i).prop)⟩

theorem bijective : Bijective (T.projections n k) := by
  constructor
  · refine LinearMap.ker_eq_bot.mp (bot_unique ?_)
    intro x hx
    obtain ⟨v,rfl⟩ := (T.total.layer n).onto k x
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply (T.bounds n v.val).mpr
    intro i
    have hz := congrFun (show T.projections n k ((T.total.layer n).cls k v)=0 from hx) i
    exact (Submodule.Quotient.mk_eq_zero (((T.node i).layer n).boundaries k)).mp
      (show ((T.node i).layer n).cls k ((T.project n k i).z v) = 0 from hz)
  intro x
  choose v hv using fun i => ((T.node i).layer n).onto k (x i)
  exact ⟨(T.total.layer n).cls k (T.assemble n k v),funext hv⟩

abbrev split := LinearEquiv.ofBijective (T.projections n k) (T.bijective n k)

theorem member (F : Forms P) (p : ℤ) (x) :
    x ∈ (T.total.layer n).Hodge k F.total p ↔
      ∀i,T.split n k x i ∈ ((T.node i).layer n).Hodge k (F.node i) p := by
  constructor
  · rintro ⟨u,hu,rfl⟩ i;exact ⟨(T.project n k i).z u,hu i,rfl⟩
  intro hx
  choose v hv ev using hx
  exact ⟨T.assemble n k v,hv,(T.split n k).injective (funext ev)⟩

end Weights

end SharpPeriods.DeligneDiagram
