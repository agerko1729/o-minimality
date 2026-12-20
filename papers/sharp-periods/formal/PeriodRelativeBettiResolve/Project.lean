module

public import PeriodRelativeBettiResolve.Differential

@[expose] public section

/-!
# Comparing the finite diagram augmentation on representatives
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open CategoryTheory Cycles.Chains

variable {G : Diagram.Shape} {X : TopCat.{0}} (L : Diagram.System G) (g : ∀ i, C(L.X i,X))

/-- For chains homogeneous of degree k, all terms in this sum
with positive level vanish. -/
def project (k : ℕ) : L.Total →ₗ[ℂ] Chain X k where
  toFun x := ∑ i, mapping (g i) k (x k i)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

variable (N : ℕ) {D E : Object} (f : E.Hom D)

abbrev Target := ∀ c : Column, c.index < N → C((fragment N f).atCol c,X)

def read (T : Target (X := X) N f) : ∀ j, C((system N f).X j,X) :=
  fun j => T (slot N j) (slot_le N j)

theorem sum_project {k : ℕ} (hn : 0 < N) (T : Target (X := X) N f)
    {x : f.cone.V} (h : x ∈ f.cone.grade k) :
    project _ (read N f T) k (pack N f x) = mapping (T (.a 0) hn) k (x.1 0 k) := by
  let u (i : Column) (hi : i.index < N) := mapping (T i hi) k (sectionAt N f i x k)
  have he (i) (hi : i.index < N) (ht : i.level ≠ 0) : u i hi = 0 := by
    have e := section_degree N f h i k (by omega)
    unfold u
    rw [e,map_zero]
  change ∑ i, u (slot N i) (slot_le N i) = _
  rw [sum_slot]
  rw [show ∑ i : Fin N, u (.b i.val) i.isLt = 0 from
    Finset.sum_eq_zero fun i _ => he _ _ (by simp [Column.level]),add_zero]
  let v (i : ℕ) (hi : i < N) := u (.a i) hi
  change (∑ i : Fin N, v i.val i.isLt) = v 0 hn
  rw [sum_place _ 0 (fun j hj hh => he (.a j) hj hh),dite_eq_left hn]

theorem pack_cycle {k : ℕ} (hk : k < N) {x : f.cone.V} (hx : x ∈ f.cone.cycles k) :
    pack N f x ∈ (system N f).cycles k := by
  refine ⟨pack_grade N f hx.1,?_⟩
  change (system N f).diff (pack N f x) = 0
  rw [pack_d N f (by omega) hx.1,show f.cone.d x = 0 from hx.2,map_zero]

theorem extend_cycle {k : ℕ} (hk : k < N) {z : (system N f).Total} (hz : z ∈ (system N f).cycles k) :
    ∃ x ∈ f.cone.cycles k, pack N f x = z := by
  obtain ⟨x,hx,rfl⟩ := pack_onto N f hz.1
  refine ⟨x,⟨hx,pack_zero N f (by omega) (f.cone.lowers hx) ?_⟩,rfl⟩
  rw [← pack_d N f (by omega) hx]
  exact hz.2

theorem pack_bound {k : ℕ} (hk : k+1 < N) {x : f.cone.V} (hx : x ∈ f.cone.bounds k) :
    pack N f x ∈ (system N f).boundaries k := by
  obtain ⟨u,hu,rfl⟩ := hx
  exact ⟨_,pack_grade N f hu,pack_d N f (by omega) hu⟩

end SharpPeriods.Hyperdescent.Pair
