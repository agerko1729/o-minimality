module

public import PeriodPurePeriods.Paths
public import PeriodAlgebraicBundleStokes.Naturality

@[expose] public section

/-! # The endpoint formula on tame complex simplices. -/

noncomputable section

open Set Function Filter
open scoped Topology Classical
namespace SharpPeriods.PurePeriods
open AlgebraicBundleSheet
open AlgebraicBundleLine Cycles.Chains
open scoped AffineRings
open AlgebraicBundleForms AlgebraicBundleStokes
variable {R J : Type} [CommRing R] [Algebra ℂ R] [Fintype J]
    {E : Emb R} {X : Sheet ℂ R J} {U : Set (Pt R)}

def scalar (a : R) : Alt.Space J R := ⟨fun v => if v=[] then a else 0, by
  intro u v i j
  simp⟩

omit [Fintype J] [Algebra ℂ R] in
theorem gradient (D : Cartan.Frame J R) (a : R) (i : J) :
    (Alt.delta D (scalar a)).val [i] = (D i).op a := by
  simp [Alt.delta,Cartan.exterior_cons,scalar]

omit [Fintype J] [Algebra ℂ R] in
theorem homogeneous (D : Cartan.Frame J R) (a : R) :
    (Alt.delta D (scalar a)).val ∈ Cartan.homogeneous J R 1 := by
  intro v h
  cases v with
  | nil => rfl
  | cons i v =>
    have hv : v ≠ [] := by rintro rfl; exact h rfl
    have hi : Cartan.ins i (scalar a : Alt.Space J R).val = 0 := by funext v; rfl
    change Cartan.exterior D (scalar a).val (i::v) = 0
    rw [Cartan.exterior_cons,hi,map_zero]
    simp [scalar,hv]

abbrev PointOf {n : ℕ} (σ : (kind E U).pick n) (i : Fin (n+1)) : U :=
  ⟨σ.val (.single i),σ.property.1 _⟩

theorem origin (A : Model E X U) (w : A.form) (σ : (kind E U).pick 0) :
    A.send w 0 σ = A.atPoint (PointOf σ 0) (w.val []) := by
  let B := A.A
  let g := sample ((frame E).map.comp σ.val)
  have e : g = fun _ => g 0 := funext fun _ => congrArg g (Subsingleton.elim _ _)
  let t : Intrinsic.Test ((frame E).map '' U) 0 := ⟨g,0,by rw [e]; exact contDiffAt_const,
    Eventually.of_forall fun _ => ⟨_,σ.prop.1 _,rfl⟩⟩
  change Cycles.simplexIntegral g (B.trace w 0) = _
  rw [Cycles.simplexIntegral,Cycles.integral_zero_simplex]
  have h := B.density w t
  rw [List.ofFn_zero,Cartan.Map.pull_nil] at h
  refine h.trans ((B.reads.point_apply t (Cycles.frame 0) _).trans ?_)
  change A.A.V _ (E.store (σ.val (asDelta 0))) = _
  rw [Subsingleton.elim (asDelta 0) (.single 0)]
  exact A.read (PointOf σ 0) _

theorem fundamental (A : Model E X U) (a : A.L) (σ : (kind E U).pick 1) :
    A.send (Alt.delta A.P.frame (scalar a)) 1 σ =
      A.atPoint (PointOf σ 1) a - A.atPoint (PointOf σ 0) a := by
  have h := A.map.chain (scalar a)
  change (kind E U).d (A.send (scalar a)) = A.send (Alt.delta A.P.frame (scalar a)) at h
  rw [←h]
  change (∑i : Fin 2, sign i * A.send (scalar a) 0 ⟨face σ.val i,_⟩) = _
  rw [Fin.sum_univ_two,origin,origin]
  simp [PointOf,face,scalar,sign,sub_eq_add_neg]

end SharpPeriods.PurePeriods
