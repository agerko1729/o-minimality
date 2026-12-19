module

public import PeriodFormalComparison.Injective

@[expose] public section

/-!
# Acyclicity of the diagram repeated on both levels
-/

namespace SharpPeriods.FormalPair

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## The ordinary and relative indices of a pair
-/

section Indices

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

def Relative (i : Index m) := 0 ∈ setAt i

def upper (i : Index m) := index (insert 0 (setAt i)) ((active i).mono (Finset.subset_insert _ _))

def lower (i : Index m) := index ((setAt i).erase 0) (by
  obtain ⟨j,hj,h⟩ := active i
  exact ⟨j,Finset.mem_erase.mpr ⟨h,hj⟩,h⟩)

@[simp] theorem slots_upper (i : Index m) : setAt (upper i) = insert 0 (setAt i) := setAt_index _ _

@[simp] theorem slots_lower (i : Index m) : setAt (lower i) = (setAt i).erase 0 := setAt_index _ _

theorem raised (i : Index m) : Relative (upper i) := by simp [Relative]

theorem ordinary (i : Index m) : ¬Relative (lower i) := by simp [Relative]

theorem up (i : Index m) : Le i (upper i) := by simp [Le]

theorem mono {i j : Index m} (h : Le i j) : Le (upper i) (upper j) := by
  unfold Le
  rw [slots_upper,slots_upper]
  exact Finset.insert_subset_insert _ h

variable {i j : Index m}

theorem fixed (h : Relative i) : upper i = i := by
  apply setAt_injective
  rw [slots_upper,Finset.insert_eq_of_mem h]

theorem restore (h : Relative i) : upper (lower i) = i := by
  apply setAt_injective
  rw [slots_upper,slots_lower,Finset.insert_erase h]

theorem unique (h : ¬Relative i) (g : ¬Relative j) (he : Adj j (upper i)) : j = i := by
  obtain ⟨a,_,ha⟩ := he
  have hz : 0 ∈ insert a (setAt j) := ha ▸ raised i
  have hg : 0 = a := (Finset.mem_insert.mp hz).resolve_right g
  subst a
  rw [slots_upper] at ha
  apply setAt_injective
  have hu := congrArg (fun s : Finset (Vertex m) => s.erase 0) ha
  rwa [Finset.erase_insert h,Finset.erase_insert g,eq_comm] at hu

end Indices

/-!
## The two absolute pieces of an algebraic pair
-/

section Variants

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

variable {K : Type} [Field K] (A : Covering m K)

/-- Repeat the closed part on both levels of the relative diagram. -/
abbrev repeatPart : Covering m K where
  ring i := A.ring (upper i)
  ideal i := A.ideal (upper i)
  restrict _ _ h := A.restrict _ _ (mono h)
  id _ := A.id _
  comp _ _ _ h k := A.comp _ _ _ (mono h) (mono k)
  along _ _ h := A.along _ _ (mono h)

/-- Remove the closed part by completing its rows at the unit ideal. -/
abbrev absolute : Covering m K :=
  { A with
    ideal i := if Relative i then ⊤ else A.ideal i
    along i j h := by
      by_cases b : Relative j
      · simp [b]
      have g : ¬Relative i := fun hi => b (h hi)
      simp only [ite_eq_right b,ite_eq_right g]
      exact A.along i j h }

abbrev closedPart := absolute (repeatPart A)

def forget : Hom A (absolute A) where
  map i := AlgHom.id K (A.ring i)
  comm _ _ _ := rfl
  along i _ h := by
    change _ ∈ if Relative i then ⊤ else A.ideal i
    split
    · exact Submodule.mem_top
    · exact h

def raise : Hom A (repeatPart A) where
  map i := A.restrict i _ (up i)
  comm i j h := (A.comp i _ _ (up i) (mono h)).trans (A.comp i _ _ h (up j)).symm
  along i := A.along _ _ (up i)

variable {A} {B : Covering m K} (f : Hom A B)

def repeatMap : Hom (repeatPart A) (repeatPart B) where
  map i := f.map (upper i)
  comm _ _ h := f.comm _ _ (mono h)
  along _ := f.along _

def absoluteMap : Hom (absolute A) (absolute B) where
  map := f.map
  comm := f.comm
  along i := by
    change (if Relative i then ⊤ else A.ideal i) ≤ (if Relative i then ⊤ else B.ideal i).comap (f.map i)
    split
    · simp
    · exact f.along _

theorem repeat_closed (h : f.Closed) : (repeatMap f).Closed := fun i => h (upper i)

theorem absolute_closed (h : f.Closed) : (absoluteMap f).Closed := by
  intro i
  refine ⟨(h i).1,?_⟩
  change (if Relative i then ⊤ else A.ideal i) = (if Relative i then ⊤ else B.ideal i).comap (f.map i)
  split
  · simp
  · exact (h i).2

variable (A)

def boundary : Hom (absolute A) (closedPart A) := absoluteMap (raise A)

theorem commutes : (boundary A).comp (forget A) = (forget (repeatPart A)).comp (raise A) := Hom.ext rfl

end Variants

/-!
## Identical charts and empty formal supports
-/

section Identity

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

variable {K : Type} [Field K] (A : Covering m K)

open DeRham
variable {R : Type} [CommRing R] [Algebra K R] {Z U : Ideal R}

theorem identity {f : R →ₐ[K] R} (g : Z ≤ U.comap f) (he : Z=U) (h : f = AlgHom.id K R) (d : ℕ) :
    Function.Bijective (transfer f g d) := by
  subst U; subst f
  change Function.Bijective (fun x => transfer _ g d x)
  simp only [transfer_id]
  exact Function.bijective_id

theorem empty (hz : Z=⊤) (n : ℕ) (x : Completed K Z n) : x = 0 := by
  refine Adic.ext fun r => ?_
  have he : Adic.power Z (Omega K R n) r = ⊤ := by simp [Adic.power,hz,← Ideal.one_eq_top]
  have h := Adic.lifts Z r x
  have hv := h.vanishes (by rw [he]; exact Submodule.mem_top)
  exact ⟨0,(map_zero _).trans hv.symm,Adic.zero _ _⟩

variable [Algebra ℂ K]

def row (n : ℕ) {i j : Index m} (h : Le i j) : A.cochains.Space n i →+ A.cochains.Space n j :=
  transfer (A.restrict i j h) (A.along i j h) n

theorem equal_rows (n : ℕ) {i j : Index m} (h : Le i j) (he : i=j) : Function.Bijective (row A n h) := by
  subst j
  exact identity _ rfl (A.id _) n

theorem relative_row (n : ℕ) (i : Index m) (h : Relative i) : Function.Bijective ((raise A).cell n i) :=
  equal_rows A n (up i) (fixed h).symm

theorem ordinary_row (n : ℕ) (i : Index m) (h : ¬Relative i) : Function.Bijective ((forget A).cell n i) :=
  identity ((forget A).along i) (ite_eq_right h).symm rfl n

theorem empty_row (n : ℕ) (i : Index m) (h : Relative i) (x : (absolute A).cochains.Space n i) : x = 0 :=
  empty (ite_eq_left h) n x

theorem repeated (n : ℕ) (i : Index m) : Function.Bijective (row (repeatPart A) n (up i)) :=
  equal_rows A n (mono (up i)) (fixed (raised i)).symm

end Identity

/-!
## The unit coefficient of the vertical cone arrow
-/

section Cone

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

variable {K : Type} [Field K] (A : Covering m K)

open Hartshorne.Algebras
variable [Algebra ℂ K]

theorem cone_edge (n : ℕ) (i : Index m) (h : ¬Relative i) (x : A.cochains.Space n i) :
    A.cochains.edge n i (upper i) x = row A n (up i) x := by
  have he : (∑ e, A.cochains.weight i (upper i) e) = 1 := by
    change ∑ e, algebraMap ℂ K ((shape m).weight i (upper i) e) = 1
    rw [← map_sum,weight_sum,cone_weight h (slots_upper i),map_one]
  rw [edge_apply]
  change (∑ e, A.cochains.weight i (upper i) e • row A n (up i) x) = _
  rw [← Finset.sum_smul,he,one_smul]

def Ordinary (x : A.cochains.Cochain) := ∀ n (i : Index m), Relative i → x n i = 0

theorem cone_d {x : A.cochains.Cochain} (hx : Ordinary A x) (n : ℕ) (i : Index m) (h : ¬Relative i) :
    A.cochains.D x n (upper i) = row A n (up i) (x n i) := by
  have hv : A.cochains.V x n (upper i) = 0 := by
    cases n with
    | zero => exact A.cochains.V_zero _ _
    | succ n => rw [V_succ,hx _ _ (raised i),map_zero,smul_zero]
  change A.cochains.V x n (upper i) + A.cochains.H x n (upper i) = _
  rw [hv,zero_add,H_apply,Finset.sum_eq_single i]
  · exact cone_edge A n i h _
  · intro j _ hj
    by_cases g : Relative (m := m) j
    · rw [hx _ _ g,map_zero]
    rw [edge_apply]
    exact Finset.sum_eq_zero fun e _ => (hj (unique h g (adj e))).elim
  simp

theorem determines {x : (repeatPart A).cochains.Cochain} (h : Ordinary (repeatPart A) x)
    (he : (repeatPart A).cochains.D x = 0) : x = 0 := by
  funext n i
  by_cases g : Relative (m := m) i
  · exact h n i g
  apply (repeated A n i).1
  rw [← cone_d _ h n i g,he]
  exact (map_zero _).symm

end Cone

/-!
## Acyclicity of the diagram repeated on both levels
-/

section Vanishing

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

variable {K : Type} [Field K] (A : Covering m K)

variable [Algebra ℂ K]

theorem lift_rows (z : (repeatPart A).cochains.Cochain) : ∃ y, Ordinary (repeatPart A) (z - (repeatPart A).cochains.D y) := by
  choose x hx using fun n i => (repeated A n i).2 (z n (upper i))
  let y : (repeatPart A).cochains.Cochain := fun n i => if Relative (m := m) i then 0 else x n i
  have h : Ordinary (repeatPart A) y := fun _ _ g => ite_eq_left g
  refine ⟨y,fun n j g => ?_⟩
  have he : ∃ i, ¬Relative i ∧ upper i = j := ⟨lower j,ordinary j,restore g⟩
  obtain ⟨i,hi,rfl⟩ := he
  change z n (upper i) - (repeatPart A).cochains.D y n (upper i) = 0
  rw [cone_d _ h n i hi,show y n i = x n i from ite_eq_right hi,hx,sub_self]

theorem acyclic {k : ℕ} {z : (repeatPart A).cochains.Cochain} (hz : z ∈ (repeatPart A).cochains.cycles k) :
    z ∈ (repeatPart A).cochains.boundaries k := by
  obtain ⟨y,hy⟩ := lift_rows A z
  have hd : (repeatPart A).cochains.D (z - (repeatPart A).cochains.D y) = 0 := by
    rw [map_sub,(repeatPart A).cochains.squared (repeatPart A).cancel,sub_zero]
    exact hz.2
  have he := sub_eq_zero.mp (determines A hy hd)
  rw [he]
  exact FormalComparison.pure_exact _ y (he ▸ hz.1)

theorem vanishes (k : ℕ) (x : (repeatPart A).cochains.Cohomology k) : x = 0 := by
  obtain ⟨y,rfl⟩ := (repeatPart A).cochains.surj k x
  rw [← ((repeatPart A).cochains.classOf k).map_zero,(repeatPart A).cochains.same,Submodule.coe_zero,sub_zero]
  exact acyclic A y.2

end Vanishing

end
end SharpPeriods.FormalPair
