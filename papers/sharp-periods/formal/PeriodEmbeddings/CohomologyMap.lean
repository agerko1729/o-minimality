module

public import PeriodEmbeddings.LiftAtlas
public import PeriodHartshorne.ClassPairing

@[expose] public section

/-!
# Pullback on completed cochains

Nested restrictions and exterior differentiation
commute separately with pullback.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.DeRham SharpPeriods.Hartshorne
open scoped Classical

namespace SharpPeriods.Embeddings.Hom

variable {m : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {A B C : Covering m K}
    (f : Hom A B) (g : Hom B C) (n : ℕ) (i j : (shape m).Node)

def cell : A.cochains.Space n i →ₗ[K] B.cochains.Space n i where
  toFun := transfer (f.map i) (f.along i) n
  map_add' := (transfer (f.map i) (f.along i) n).map_add
  map_smul' b x := by
    have h := transfer_scale (f.map i) (f.along i) x (algebraMap K (A.ring i) b)
    simpa only [AlgHom.commutes,IsScalarTower.algebraMap_smul,RingHom.id_apply] using h

def total : A.cochains.Cochain →ₗ[K] B.cochains.Cochain where
  toFun u n i := f.cell n i (u n i)
  map_add' x y := by funext n i; exact (f.cell n i).map_add _ _
  map_smul' b x := by funext n i; exact (f.cell n i).map_smul _ _

theorem total_apply (x : A.cochains.Cochain) : f.total x n i = f.cell n i (x n i) := rfl

theorem cell_next (x : A.cochains.Space n i) :
    f.cell (n+1) i (A.cochains.next n i x) = B.cochains.next n i (f.cell n i x) :=
  commute (f.map i) (f.along i) x

theorem cell_act (e : (shape m).Edge i j) (x : A.cochains.Space n i) :
    f.cell n j (A.cochains.act n i j e x) = B.cochains.act n i j e (f.cell n i x) := by
  let h := (adj e).subset
  have hi : A.ideal i ≤ (B.ideal j).comap ((f.map j).comp (A.restrict i j h)) :=
    fun _ hx => f.along j (A.along i j h hx)
  have hj : A.ideal i ≤ (B.ideal j).comap ((B.restrict i j h).comp (f.map i)) :=
    fun _ hx => B.along i j h (f.along i hx)
  refine (transfer_comp (A.restrict i j h) (A.along i j h) (f.map j) (f.along j) hi x).symm.trans ?_
  refine Eq.trans ?_ (transfer_comp (f.map i) (f.along i) (B.restrict i j h) (B.along i j h) hj x)
  simp only [f.comm]

theorem cell_edge (x : A.cochains.Space n i) :
    f.cell n j (A.cochains.edge n i j x) = B.cochains.edge n i j (f.cell n i x) := by
  simp only [Algebras.edge_apply,map_sum,map_smul,cell_act]

variable (x : A.cochains.Cochain)

theorem total_H : f.total (A.cochains.H x) = B.cochains.H (f.total x) := by
  funext n i
  simp only [total_apply,Algebras.H_apply,map_sum,cell_edge]

theorem total_V : f.total (A.cochains.V x) = B.cochains.V (f.total x) := by
  funext n i
  cases n with
  | zero => simp only [total_apply,Algebras.V_zero,map_zero]
  | succ n => simp only [total_apply,Algebras.V_succ,map_smul,cell_next]

theorem total_D : f.total (A.cochains.D x) = B.cochains.D (f.total x) := by
  simp only [Algebras.D,LinearMap.add_apply,map_add,total_H,total_V]

theorem total_comp : (g.comp f).total x = g.total (f.total x) :=
  funext fun n => funext fun i => transfer_comp (f.map i) (f.along i) (g.map i) (g.along i) ((g.comp f).along i) (x n i)

theorem total_id : (id A).total x = x :=
  funext fun n => funext fun i => transfer_id (x n i) ((id A).along i)

end SharpPeriods.Embeddings.Hom

end

/-!
## Functoriality of completed cohomology
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.DeRham SharpPeriods.Hartshorne
open scoped Classical

namespace SharpPeriods.Embeddings.Hom

variable {m : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {A B C : Covering m K}
    (f : Hom A B) (g : Hom B C) (k : ℕ)

theorem graded {u : A.cochains.Cochain} (h : u ∈ A.cochains.grade k) : f.total u ∈ B.cochains.grade k :=
  fun n i hn => by rw [total_apply,h n i hn,map_zero]

theorem cycle {u : A.cochains.Cochain} (h : u ∈ A.cochains.cycles k) : f.total u ∈ B.cochains.cycles k :=
  ⟨f.graded k h.1,(f.total_D u).symm.trans ((congrArg f.total h.2).trans f.total.map_zero)⟩

theorem boundary {u : A.cochains.Cochain} (h : u ∈ A.cochains.boundaries k) :
    f.total u ∈ B.cochains.boundaries k := by
  cases k with
  | zero => exact (congrArg f.total h).trans f.total.map_zero
  | succ k =>
    obtain ⟨x,hx,rfl⟩ := h
    exact ⟨f.total x,f.graded k hx,(f.total_D x).symm⟩

def cycles : A.cochains.cycles k →ₗ[K] B.cochains.cycles k :=
  (f.total.domRestrict _).codRestrict _ (fun x => f.cycle k x.2)

def induced : A.cochains.Cohomology k →ₗ[K] B.cochains.Cohomology k :=
  Diagram.System.Classes.lift _ _ _ _ ((B.cochains.classOf k).comp (f.cycles k)) (by
    intro x hx
    change B.cochains.classOf k (f.cycles k x) = 0
    rw [← (B.cochains.classOf k).map_zero,B.cochains.same,Submodule.coe_zero,sub_zero]
    exact f.boundary k hx)

theorem induced_class (x : A.cochains.cycles k) :
    f.induced k (A.cochains.classOf k x) = B.cochains.classOf k (f.cycles k x) := rfl

theorem comp_induced : (g.comp f).induced k = (g.induced k).comp (f.induced k) := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y,rfl⟩ := A.cochains.surj k x
  simp only [LinearMap.comp_apply,induced_class]
  exact congrArg _ (Subtype.ext (f.total_comp g y.val))

theorem id_induced : (id A).induced k = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y,rfl⟩ := A.cochains.surj k x
  rw [induced_class,LinearMap.id_apply]
  exact congrArg _ (Subtype.ext (total_id y.val))

end SharpPeriods.Embeddings.Hom