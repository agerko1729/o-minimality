module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PeriodBoundaryFlag.Fraction

@[expose] public section

/-!
# Invariance under further ramification
-/

namespace SharpPeriods.BoundaryFlag

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## Changing coefficients in a finite free frame
-/

section d1row

open scoped Classical
abbrev Row (K : Type) (r : ℕ) := Fin r → K
variable {R K : Type} [CommRing R] [CommRing K] (f : R →+* K) (r : ℕ)
def rows : Row R r →ₛₗ[f] Row K r where
  toFun x := f ∘ x
  map_add' x y := funext fun j => map_add f (x j) (y j)
  map_smul' a x := funext fun j => map_mul f a (x j)

theorem rows_injective (h : Injective f) : Injective (rows f r) := fun _ _ he =>
  funext fun j => h (congrFun he j)

theorem rows_surjective (h : Surjective f) : Surjective (rows f r) := by
  intro y
  choose x hx using fun j => h (y j)
  exact ⟨x,funext hx⟩

variable {L : Type} [Field L] [Algebra R L] [IsDomain R] [IsFractionRing R L]
theorem rows_full : Full (rows (algebraMap R L) r) := by
  intro x
  obtain ⟨d,u,hd,hu⟩ := denominator (R:=R) x
  exact ⟨d,u,hd,(funext hu).symm⟩

variable {k : Type} [Field k] (φ : R →+* k) {t : R}
omit [IsDomain R] in
theorem rows_reduce (h : Irreducible t) (he : ∀a,φ a=0 ↔ t∣a) : Reduction (rows φ r) t := by
  refine ⟨h,(he t).mpr (dvd_refl _), fun x hx => ?_⟩
  choose u hu using fun j => (he _).mp (congrFun hx j)
  exact ⟨u,(funext hu).symm⟩

end d1row

/-!
## Scalar extension of subspaces commutes with both lattice operations
-/

section d1extend

open scoped Classical
variable {K L : Type} [Field K] [Field L] (f : K →+* L) {r : ℕ}
  (P Q : Submodule K (Row K r))
abbrev extend := span (rows f r) P
theorem maps_row {x : Row K r} (hx : x∈P) : rows f r x ∈ extend f P :=
  Submodule.subset_span ⟨x,hx,rfl⟩

theorem extends_le : P≤Q → extend f P≤extend f Q := fun h =>
  Submodule.span_mono (Set.image_mono h)

theorem extend_independent {ι : Type} [Fintype ι] {v : ι → Row K r} (h : LinearIndependent K v) :
    LinearIndependent L (rows f r ∘ v) := by
  let _ := f.toAlgebra
  refine Fintype.linearIndependent_iff.mpr fun c hc j => by_contra fun hn => ?_
  obtain ⟨a,ha⟩ := Module.Projective.exists_dual_ne_zero K hn
  refine ha ((Fintype.linearIndependent_iff.mp h) (a ∘ c) ?_ j)
  funext t
  have ht := congrArg a (congrFun hc t)
  simp only [Finset.sum_apply,Pi.zero_apply,map_sum,map_zero] at ht ⊢
  refine Eq.trans ?_ ht
  refine Finset.sum_congr rfl fun i _ => ?_
  change a (c i) * v i t = a (c i * f (v i t))
  rw [mul_comm (c i),mul_comm (a _)]
  exact (a.map_smul (v i t) (c i)).symm

theorem extend_rank : Module.finrank L (extend f P) = Module.finrank K P := by
  let b := Module.finBasis K P
  have h : LinearIndependent K (P.subtype ∘ b) :=
    (P.subtype.linearIndependent_iff (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).mpr b.linearIndependent
  have hg : LinearIndependent L (vectors (rows f r) b) := extend_independent f h
  rw [extend,span_vectors _ b,finrank_span_eq_card hg,Fintype.card_fin]

theorem extend_sup : extend f (P⊔Q) = extend f P ⊔ extend f Q := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (extends_le f _ _ le_sup_left) (extends_le f _ _ le_sup_right))
  rintro z ⟨v,hv,rfl⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
  exact Submodule.mem_sup.mpr ⟨_,maps_row f P ha,_,maps_row f Q hb,(map_add _ _ _).symm⟩

theorem extend_inf : extend f (P⊓Q) = extend f P ⊓ extend f Q := by
  refine Submodule.eq_of_le_of_finrank_eq (le_inf (extends_le f _ _ inf_le_left) (extends_le f _ _ inf_le_right)) ?_
  have h := (extend f P).finrank_sup_add_finrank_inf_eq (extend f Q)
  rw [← extend_sup,extend_rank,extend_rank,extend_rank] at h
  have h' := P.finrank_sup_add_finrank_inf_eq Q
  rw [extend_rank]
  omega
theorem extend_top : extend f (⊤ : Submodule K (Row K r)) = ⊤ := by
  apply Submodule.eq_of_le_of_finrank_eq le_top
  rw [extend_rank,finrank_top,finrank_top,Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card]

end d1extend

/-!
## The local freeness test in a meromorphic frame
-/

section d1place0

open scoped Classical
variable (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] (k : Type) [Field k]
structure Place where
  residue : R →+* k
  [surjective : RingHomSurjective residue]
  parameter : R
  prime : Irreducible parameter
  divides : ∀a, residue a = 0 ↔ parameter ∣ a
attribute [instance] Place.surjective

abbrev inc (r : ℕ) := rows (algebraMap R K) r
omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem injective (r : ℕ) : Injective (inc R K r) := rows_injective _ _ (IsFractionRing.injective _ _)
variable {K k} {r l : ℕ} (P : Submodule K (Row K r))
abbrev lattice := closure (inc R K r) P
def C1 (F : ℤ → Submodule K (Row K r)) (W : Fin (l+1) → Submodule K (Row K r)) :=
  FreeGrades (lattice R ∘ F) (lattice R ∘ W)
variable {R}
namespace Place
variable (x : Place R k)
abbrev map (r : ℕ) := rows x.residue r
abbrev limit (L : Submodule K (Row K r)) := center (inc R K r) (x.map r) L
omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem at_zero (r : ℕ) : Reduction (x.map r) x.parameter := rows_reduce r x.residue x.prime x.divides
theorem rank (L : Submodule K (Row K r)) : Module.finrank k (x.limit L) = Module.finrank K L :=
  center_dim (injective _ _ _) (rows_full _) (x.at_zero r) _
theorem criterion (F : ℤ → Submodule K (Row K r)) (W : Fin (l+1) → Submodule K (Row K r))
    (hf : Antitone F) (hw : Monotone W) (f : ∃p,F p=⊤) (w : W (Fin.last l) = ⊤) :
    C1 R F W ↔ ∀i p,Module.finrank k ↥(x.limit (F p) ⊓ x.limit (W i)) = Module.finrank K ↥(F p⊓W i) :=
  ranks F W (injective _ _ _) (rows_full _) (x.at_zero _) hf hw f w
end Place

end d1place0

/-!
## Invariance under further ramification
-/

section d1ram

open scoped Classical
variable {R K S L k : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Field L] [Algebra S L]
  [IsFractionRing S L] [Field k] (x : Place R k) (y : Place S k) (u : R →+* S) (v : K →+* L)
  (a : ∀z, y.residue (u z)=x.residue z) (b : ∀z,algebraMap S L (u z)=v (algebraMap R K z))
  {r l : ℕ} (F : ℤ → Submodule K (Row K r)) (W : Fin (l+1) → Submodule K (Row K r))
include a b
theorem limit_base (P : Submodule K (Row K r)) : x.limit P = y.limit (extend v P) := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [x.rank,y.rank,extend_rank])
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨rows u r p,?_,funext fun i => a (p i)⟩
  change inc S L r (rows u r p)∈extend v P
  rw [show inc S L r (rows u r p) = rows v r (inc R K r p) from funext fun i => b (p i)]
  exact maps_row _ _ hp

theorem invariant (hf : Antitone F) (hw : Monotone W) (f : ∃p,F p=⊤) (w : W (Fin.last l) = ⊤) :
    C1 R F W ↔ C1 S (extend v ∘ F) (extend v ∘ W) := by
  have d : Monotone (extend (r:=r) v) := extends_le v
  obtain ⟨p,hp⟩ := f
  rw [x.criterion _ _ hf hw ⟨p,hp⟩ w, y.criterion _ _ (d.comp_antitone hf) (d.comp hw)
    ⟨p,by rw [comp_apply,hp,extend_top]⟩ (by rw [comp_apply,w,extend_top])]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  change Module.finrank k ↥(x.limit (F j) ⊓ x.limit (W i)) = Module.finrank K ↥(F j ⊓ W i) ↔
    Module.finrank k ↥(y.limit (extend v (F j)) ⊓ y.limit (extend v (W i))) =
      Module.finrank L ↥(extend v (F j) ⊓ extend v (W i))
  rw [←extend_inf,extend_rank,limit_base x y u v a b,limit_base x y u v a b]

end d1ram

end
end SharpPeriods.BoundaryFlag
