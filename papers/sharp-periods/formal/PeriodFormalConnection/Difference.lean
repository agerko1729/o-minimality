module

public import PeriodFormalConnection.Cartan
public import PeriodHomotopy.Homotopic

@[expose] public section

/-! # Compatible ambient vector fields on the total completed complex -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.DeRham SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Hartshorne SharpPeriods.Hartshorne.Algebras
open scoped Classical
namespace SharpPeriods.FormalConnection

variable {m : ℕ} {K : Type} [CommRing K] [Algebra ℂ K]
    (τ : Derivation ℂ K K) (A : Covering m K)

structure Vector where
  lift : ∀ i, Lift τ (A.ring i)
  compatible : ∀ i j (h : Le i j), (lift i).Preserves (lift j) (A.restrict i j h)

namespace Vector

variable {A τ} (F : Vector τ A) (n : ℕ) (i j : (shape m).Node)

def cell : A.cochains.Space n i →+ A.cochains.Space n i :=
  (F.lift i).complete (A.ideal i) n

theorem scale (a : K) (x : A.cochains.Space n i) :
    F.cell n i (a • x) = τ a • x + a • F.cell n i x := (F.lift i).leibniz a x

theorem constant (c : ℂ) (x : A.cochains.Space n i) :
    F.cell n i (algebraMap ℂ K c • x) = algebraMap ℂ K c • F.cell n i x := by
  rw [scale,Derivation.map_algebraMap,zero_smul,zero_add]

theorem twist_scale (x : A.cochains.Space n i) : F.cell n i (twist K i • x) = twist K i • F.cell n i x := by
  have he : twist K i = algebraMap ℂ K (twist ℂ i) := by simp only [twist,map_pow,map_neg,map_one]
  rw [he,constant]

theorem cell_d (x : A.cochains.Space n i) :
    F.cell (n+1) i (A.cochains.next n i x) = A.cochains.next n i (F.cell n i x) :=
  (F.lift i).commute x

theorem cell_act (e : (shape m).Edge i j) (x : A.cochains.Space n i) :
    F.cell n j (A.cochains.act n i j e x) = A.cochains.act n i j e (F.cell n i x) :=
  (F.lift i).natural (F.lift j) _ (A.along i j _) x (F.compatible i j (adj e).subset)

theorem cell_edge (x : A.cochains.Space n i) :
    F.cell n j (A.cochains.edge n i j x) = A.cochains.edge n i j (F.cell n i x) := by
  simp only [edge_apply,map_sum,constant,cell_act]

def total : A.cochains.Cochain →+ A.cochains.Cochain where
  toFun u n i := F.cell n i (u n i)
  map_add' x y := by funext n i;exact (F.cell n i).map_add _ _
  map_zero' := by funext n i;exact (F.cell n i).map_zero

variable (x : A.cochains.Cochain)

theorem total_apply : F.total x n i = F.cell n i (x n i) := rfl

theorem total_scale (a : K) : F.total (a • x) = τ a • x + a • F.total x := by
  funext n i
  exact F.scale n i a (x n i)

theorem total_H : F.total (A.cochains.H x) = A.cochains.H (F.total x) := by
  funext n i
  simp only [total_apply,H_apply,map_sum,cell_edge]

theorem total_V : F.total (A.cochains.V x) = A.cochains.V (F.total x) := by
  funext n i
  cases n with
  | zero => simp only [total_apply,V_zero,map_zero]
  | succ n => simp only [total_apply,V_succ,twist_scale,cell_d]

theorem total_D : F.total (A.cochains.D x) = A.cochains.D (F.total x) := by
  simp only [Algebras.D,LinearMap.add_apply,map_add,total_H,total_V]

end Vector
end SharpPeriods.FormalConnection


end

/-! # The induced additive action and its Leibniz identity over the base -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.DeRham SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Hartshorne SharpPeriods.Hartshorne.Algebras
open scoped Classical
namespace SharpPeriods.FormalConnection.Vector

variable {m : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {τ : Derivation ℂ K K}
    {A : Covering m K} (F : Vector τ A) {k : ℕ} {x : A.cochains.Cochain}

theorem graded (h : x ∈ A.cochains.grade k) : F.total x ∈ A.cochains.grade k :=
  fun n i hn => by rw [total_apply,h n i hn,map_zero]

theorem cycle (h : x ∈ A.cochains.cycles k) : F.total x ∈ A.cochains.cycles k :=
  ⟨F.graded h.1,(F.total_D x).symm.trans ((congrArg F.total h.2).trans F.total.map_zero)⟩

theorem boundary (h : x ∈ A.cochains.boundaries k) : F.total x ∈ A.cochains.boundaries k := by
  cases k with
  | zero => exact (congrArg F.total h).trans F.total.map_zero
  | succ k =>
    obtain ⟨u,hu,rfl⟩ := h
    exact ⟨F.total u,F.graded hu,(F.total_D u).symm⟩

variable (k)

def cycles : A.cochains.cycles k →+ A.cochains.cycles k where
  toFun w := ⟨F.total w.1,F.cycle w.2⟩
  map_add' _ _ := Subtype.ext (map_add F.total _ _)
  map_zero' := Subtype.ext (map_zero F.total)

theorem well_defined (x y : A.cochains.cycles k) (h : A.cochains.classOf k x = A.cochains.classOf k y) :
    A.cochains.classOf k (F.cycles k x) = A.cochains.classOf k (F.cycles k y) := by
  rw [A.cochains.same] at h ⊢
  change F.total x.1-F.total y.1 ∈ _
  rw [← map_sub]
  exact F.boundary h

def action (z : A.cochains.Cohomology k) :=
  A.cochains.classOf k (F.cycles k (A.cochains.surj k z).choose)

theorem evaluates (x : A.cochains.cycles k) :
    F.action k (A.cochains.classOf k x) = A.cochains.classOf k (F.cycles k x) :=
  F.well_defined k _ _ (A.cochains.surj k _).choose_spec

def induced : A.cochains.Cohomology k →+ A.cochains.Cohomology k where
  toFun := F.action k
  map_zero' := by rw [← (A.cochains.classOf k).map_zero,evaluates,map_zero]
  map_add' x y := by
    obtain ⟨u,rfl⟩ := A.cochains.surj k x
    obtain ⟨v,rfl⟩ := A.cochains.surj k y
    rw [← map_add,evaluates,evaluates,evaluates,map_add,map_add]

theorem induced_class (x : A.cochains.cycles k) :
    F.induced k (A.cochains.classOf k x) = A.cochains.classOf k (F.cycles k x) := F.evaluates k x

theorem leibniz (c : K) (z : A.cochains.Cohomology k) :
    F.induced k (c • z) = τ c • z + c • F.induced k z := by
  obtain ⟨x,rfl⟩ := A.cochains.surj k z
  have hx : F.cycles k (c • x) = τ c • x + c • F.cycles k x := Subtype.ext (F.total_scale x.1 c)
  rw [← map_smul,induced_class,induced_class,hx,map_add,map_smul,map_smul]

end SharpPeriods.FormalConnection.Vector


end

/-! # The diagram homotopy for two unrelated lifts -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.DeRham SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Hartshorne SharpPeriods.Hartshorne.Algebras
open scoped Classical
namespace SharpPeriods.FormalConnection

variable {m : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] (τ : Derivation ℂ K K) (A B : Covering m K)

structure Difference where
  source : Vector τ A
  target : Vector τ B
  hom : Hom A B

namespace Difference

variable {A B τ} (F : Difference τ A B) (n : ℕ) (i j : (shape m).Node)

def defect := (F.source.lift i).defect (F.target.lift i) (F.hom.map i)

theorem commute (h : Le (m:=m) i j) (a : A.ring i) :
    B.restrict i j h ((F.defect i).rate a) = (F.defect j).rate (A.restrict i j h a) := by
  have e (x) : B.restrict i j h (F.hom.map i x) = F.hom.map j (A.restrict i j h x) :=
    DFunLike.congr_fun (F.hom.comm _ _ h) x
  simp only [defect,Lift.defect_rate,map_sub,← F.target.compatible i j h (F.hom.map i a),e,
    F.source.compatible i j h a]

def cell : A.cochains.Space (n+1) i →ₗ[K] B.cochains.Space n i := (F.defect i).linear (F.hom.along i) n

theorem commute_act (e : (shape m).Edge i j) (z : A.cochains.Space (n+1) i) :
    F.cell n j (A.cochains.act (n+1) i j e z) = B.cochains.act n i j e (F.cell n i z) := by
  let h := (adj e).subset
  exact ((F.defect i).square_commutes (F.defect j) (A.restrict i j h) (B.restrict i j h)
    (F.hom.comm i j h) (F.commute i j h) (F.hom.along i) (F.hom.along j) (A.along i j h) (B.along i j h) z).symm

theorem commute_edge (z : A.cochains.Space (n+1) i) :
    F.cell n j (A.cochains.edge (n+1) i j z) = B.cochains.edge n i j (F.cell n i z) := by
  simp only [edge_apply,map_sum,map_smul,commute_act]

def total : A.cochains.Cochain →ₗ[K] B.cochains.Cochain where
  toFun u n i := twist K i • F.cell n i (u (n+1) i)
  map_add' x y := by funext n i; simp only [Pi.add_apply,map_add,smul_add]
  map_smul' b x := by
    funext n i
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply]
    exact smul_comm ..

theorem total_apply (u : A.cochains.Cochain) : F.total u n i = twist K i • F.cell n i (u (n+1) i) := rfl

theorem horizontal (u : A.cochains.Cochain) : B.cochains.H (F.total u) = -F.total (A.cochains.H u) := by
  funext n i
  simp only [Pi.neg_apply,H_apply,total_apply,map_sum,Algebras.flip,commute_edge,Finset.smul_sum,Finset.sum_neg_distrib]

theorem graded {k : ℕ} {x : A.cochains.Cochain} (h : x ∈ A.cochains.grade (k+1)) :
    F.total x ∈ B.cochains.grade k :=
  fun n i hn => by rw [total_apply,h (n+1) i (by omega),map_zero,smul_zero]

theorem degree_zero {x : A.cochains.Cochain} (h : x ∈ A.cochains.grade 0) : F.total x = 0 := by
  funext n i
  rw [total_apply,h (n+1) i (by omega),map_zero,smul_zero]
  rfl

variable (u : A.cochains.Cochain)

theorem vertical : F.target.total (F.hom.total u) - F.hom.total (F.source.total u) =
    B.cochains.V (F.total u) + F.total (A.cochains.V u) := by
  funext n i
  have h := (F.source.lift i).homotopy (F.target.lift i) _ (F.hom.along i) (u n i)
  cases n with
  | zero =>
    simp only [Pi.sub_apply,Pi.add_apply,Hom.total_apply,Vector.total_apply,V_zero,total_apply,V_succ,
      map_smul,smul_smul,Homotopy.Flow.twist_sq,one_smul]
    exact h
  | succ n =>
    simp only [Pi.sub_apply,Pi.add_apply,Hom.total_apply,Vector.total_apply,total_apply,V_succ,
      map_smul,smul_smul,Homotopy.Flow.twist_sq,one_smul]
    exact h

theorem homotopy : F.target.total (F.hom.total u) - F.hom.total (F.source.total u) =
    B.cochains.D (F.total u) + F.total (A.cochains.D u) := by
  rw [vertical,Algebras.D,Algebras.D,LinearMap.add_apply,LinearMap.add_apply,map_add,horizontal,
    add_add_add_comm,neg_add_cancel,add_zero]

theorem induced (k : ℕ) (x : A.cochains.Cohomology k) :
    F.target.induced k (F.hom.induced k x) = F.hom.induced k (F.source.induced k x) := by
  obtain ⟨y,rfl⟩ := A.cochains.surj k x
  simp only [Hom.induced_class,Vector.induced_class,B.cochains.same]
  change F.target.total (F.hom.total y.val) - F.hom.total (F.source.total y.val) ∈ B.cochains.boundaries k
  rw [homotopy,show A.cochains.D y.val = 0 from y.2.2,map_zero,add_zero]
  cases k with
  | zero => rw [F.degree_zero y.2.1,map_zero];exact Submodule.zero_mem _
  | succ k => exact ⟨_,F.graded y.2.1,rfl⟩

end Difference

variable {τ A B}

theorem Vector.natural (F : Vector τ A) (G : Vector τ B) (u : Hom A B) {k : ℕ} (x : A.cochains.Cohomology k) :
    G.induced k (u.induced k x) = u.induced k (F.induced k x) := (Difference.mk F G u).induced k x

theorem Vector.independent (F G : Vector τ A) (k : ℕ) : F.induced k = G.induced k := by
  refine AddMonoidHom.ext fun x => ?_
  simpa only [Hom.id_induced,LinearMap.id_apply] using G.natural F (Hom.id A) x

end SharpPeriods.FormalConnection
