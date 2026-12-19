module

public import PeriodDeRham.Exterior
public import PeriodFormalConnection.Intrinsic
public import PeriodFormalUnion.Adic

@[expose] public section

/-!
# The degreewise exact square of completed forms
-/

namespace SharpPeriods.FormalUnion

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Finiteness of polynomial differential forms
-/

section Finite

open MvPolynomial DeRham
open scoped Classical

variable (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]

theorem generates {n : ℕ} (U : Submodule A (Omega K A n)) (h : ∀ v, symbol K v ∈ U) : U = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨p,rfl⟩ := symbol_surj K x
  rw [project_sum]
  exact U.sum_mem fun v _ => U.smul_mem _ (h v)

theorem finite_zero : Module.Finite A (Omega K A 0) := by
  let f : A →ₗ[A] Omega K A 0 := LinearMap.id.smulRight (symbol K Fin.elim0)
  refine Module.Finite.of_surjective f (LinearMap.range_eq_top.mp (generates K f.range fun v => ?_))
  rw [Subsingleton.elim v Fin.elim0]
  exact ⟨1,one_smul _ _⟩

variable (ι : Type) [Fintype ι]

abbrev Poly := MvPolynomial ι K

def wedges (d : ℕ) : (ι → Omega K (Poly K ι) d) →ₗ[Poly K ι] Omega K (Poly K ι) (d+1) :=
  ∑ i, (wedge K (X i) d).comp (LinearMap.proj i)

theorem variable_form (d : ℕ) (i : ι) (u : Omega K (Poly K ι) d) : wedge K (X i) d u ∈ (wedges K ι d).range := by
  refine ⟨fun j => if i=j then u else 0,?_⟩
  simp [wedges,LinearMap.sum_apply,apply_ite]

theorem first_form (a : Poly K ι) (d : ℕ) (u : Omega K (Poly K ι) d) : wedge K a d u ∈ (wedges K ι d).range := by
  let U := (wedges K ι d).range
  induction a using MvPolynomial.induction_on with
  | C c =>
    rw [show C c = algebraMap K (Poly K ι) c from rfl,wedge_base,LinearMap.zero_apply]
    exact U.zero_mem
  | add p q hp hq =>
    rw [wedge_add,LinearMap.add_apply]
    exact U.add_mem hp hq
  | mul_X p i h =>
    rw [wedge_mul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply]
    exact U.add_mem (U.smul_mem _ (variable_form K ι d i u)) (U.smul_mem _ h)

theorem finite_forms (d : ℕ) : Module.Finite (Poly K ι) (Omega K (Poly K ι) d) := by
  induction d with
  | zero => exact finite_zero K
  | succ d ih =>
    let : Module.Finite (Poly K ι) (Omega K (Poly K ι) d) := ih
    let f := wedges K ι d
    refine Module.Finite.of_surjective f (LinearMap.range_eq_top.mp (generates K f.range fun v => ?_))
    rw [← Fin.cons_self_tail v,← wedge_apply]
    exact first_form K ι _ _ _

end Finite

/-!
## Closed supports in a polynomial ambient covering
-/

section Family

open AlgebraicPairs
open scoped Classical

variable {K : Type} [Field K] {m : ℕ} (A : Covering m K)

structure Support where
  ideal : ∀ i, Ideal (A.ring i)
  along : ∀ i j h, ideal i ≤ (ideal j).comap (A.restrict i j h)

namespace Support

def original : Support A := ⟨A.ideal,A.along⟩

variable {A} (U V : Support A)

def union : Support A where
  ideal i := U.ideal i ⊓ V.ideal i
  along i j h _ ha := ⟨U.along i j h ha.1,V.along i j h ha.2⟩

def inter : Support A where
  ideal i := U.ideal i ⊔ V.ideal i
  along i j h := sup_le (fun _ hu => (le_sup_left : U.ideal j ≤ _) (U.along i j h hu))
                         (fun _ hv => (le_sup_right : V.ideal j ≤ _) (V.along i j h hv))

abbrev variety : Covering m K := { A with ideal := U.ideal, along := U.along }

def Sub := ∀ i, V.ideal i ≤ U.ideal i

theorem first : U.Sub (U.union V) := fun _ => inf_le_left

theorem second : V.Sub (U.union V) := fun _ => inf_le_right

theorem front : (U.inter V).Sub U := fun _ => le_sup_left

theorem back : (U.inter V).Sub V := fun _ => le_sup_right

variable [∀ i, Algebra.FiniteType K (A.ring i)]

instance finite (i) : Algebra.FiniteType K (U.variety.ring i) := inferInstanceAs <| Algebra.FiniteType K (A.ring i)

abbrev generate : Embeddings.Generators U.variety :=
  ⟨(Embeddings.generators A).count,(Embeddings.generators A).project,(Embeddings.generators A).onto⟩

theorem canonical : U.generate = Embeddings.generators U.variety := rfl

abbrev diagram := U.generate.ambient

abbrev equations (i : Cech.Index m) : Ideal ((Embeddings.generators A).Ring i) :=
  (U.ideal i).comap ((Embeddings.generators A).projection i)

theorem inter_eq (i : Cech.Index m) : (U.inter V).equations i = U.equations i ⊔ V.equations i := by
  let f := (Embeddings.generators A).projection i
  apply le_antisymm
  · intro x hx
    change f x ∈ U.ideal i ⊔ V.ideal i at hx
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hx
    obtain ⟨w,hw⟩ := (Embeddings.generators A).surjective i u
    change f w = u at hw
    refine Submodule.mem_sup.mpr ⟨w,show f w ∈ U.ideal i from hw.symm ▸ hu,x-w,?_,add_sub_cancel _ _⟩
    change f (x-w) ∈ V.ideal i
    rw [map_sub,hw,← he,add_sub_cancel_left]
    exact hv
  exact sup_le (Ideal.comap_mono le_sup_left) (Ideal.comap_mono le_sup_right)

theorem union_eq (i : Cech.Index m) : (U.union V).equations i = U.equations i ⊓ V.equations i := rfl

variable {U V}

def pull (h : U.Sub V) : Embeddings.Hom V.diagram U.diagram where
  map i := AlgHom.id K ((Embeddings.generators A).Ring i)
  comm _ _ _ := rfl
  along i _ hx := h i hx

end Support

end Family

/-!
## The degreewise exact square of completed forms
-/

section Square

open scoped Classical

structure Exact {A B C D : Type} [Zero A] [Zero B] [Zero C] [Sub D]
    (a : A → B) (b : A → C) (c : B → D) (d : C → D) : Prop where
  detects : ∀ x, a x = 0 → b x = 0 → x = 0
  glues : ∀ x y, c x = d y → ∃ z, a z = x ∧ b z = y
  onto : ∀ z, ∃ x y, c x - d y = z

namespace Completion

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] [IsNoetherianRing A] [Module.Finite A M]
  {I J X Y : Ideal A}

theorem square (hX : X=I⊓J) (hY : Y=I⊔J) (a : X ≤ I) (b : X ≤ J) (c : I ≤ Y) (d : J ≤ Y) :
    Exact (project (M := M) a) (project b) (project c) (project d) := by
  subst X; subst Y
  exact ⟨detects I J,fun x y h => glues x y h,difference I J⟩

end Completion

namespace Support

variable {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} {A : AlgebraicPairs.Covering m K}
  [∀ i, Algebra.FiniteType K (A.ring i)] {U V : Support A}

omit [Algebra ℂ K] in
theorem nested (h : U.Sub V) (i : Cech.Index m) : V.equations i ≤ U.equations i := Ideal.comap_mono (h i)

abbrev Cell (U : Support A) (n : ℕ) (i : Cech.Index m) := DeRham.Completed K (U.equations i) n

def restrict (h : U.Sub V) (n : ℕ) (i : Cech.Index m) : V.Cell n i → U.Cell n i := (pull h).cell n i

theorem comparison (h : U.Sub V) (n : ℕ) (i : Cech.Index m) : restrict h n i = Completion.project (nested h i) := by
  funext x
  refine DeRham.Adic.ext fun r => ?_
  have he := DeRham.Adic.lifts (V.equations i) r x
  have hh := DeRham.pull_lift (AlgHom.id K ((Embeddings.generators A).Ring i)) ((pull h).along i) he
  rw [DeRham.pull_id] at hh
  exact ⟨_,hh,Completion.lifts_project _ he⟩

variable (U V)

theorem cell_exact (n : ℕ) (i : Cech.Index m) :
    Exact (restrict (U.first V) n i) (restrict (U.second V) n i)
      (restrict (U.front V) n i) (restrict (U.back V) n i) := by
  let : Module.Finite ((Embeddings.generators A).Ring i) (DeRham.Omega K ((Embeddings.generators A).Ring i) n) :=
    finite_forms K _ n
  simp only [comparison]
  exact Completion.square (U.union_eq V i) (U.inter_eq V i) _ _ _ _

end Support

end Square

end
end SharpPeriods.FormalUnion
