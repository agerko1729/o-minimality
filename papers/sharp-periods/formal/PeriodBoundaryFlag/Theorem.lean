module

public import Mathlib.Tactic.FinCases
public import PeriodBoundaryFlag.Comparison

@[expose] public section

/-!
# Boundary freeness of given filtration steps over a discrete valuation ring
-/

namespace SharpPeriods.BoundaryFlag

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## Tests for freeness on a curve
-/

section d1claim1

variable {R K k : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Field k] (x : Place R k) {r l : ℕ}
  (F : ℤ → Submodule K (Row K r)) (W : Fin (l+1) → Submodule K (Row K r))
def Flags := Antitone F ∧ Monotone W ∧ (∃p,F p=⊤) ∧ (∃p,F p=⊥) ∧ W 0=⊥ ∧ W (Fin.last l)=⊤
def AdaptedFrame :=
  ∃b : Module.Basis (Fin r) R (Row R r),Adapted (lattice R ∘ F) (lattice R ∘ W) b

def Criterion :=
  let A := lattice R ∘ F
  let B := lattice R ∘ W
  let h := C1 R F W
  (h ↔ ConstantRanks (inc R K r) (x.map r) F W) ∧
  (h ↔ ∀i p,x.limit (F p⊓W i)=x.limit (F p)⊓x.limit (W i)) ∧
  (h ↔ Compatible A B) ∧ (h ↔ Splits A B) ∧ (h ↔ AdaptedFrame (R:=R) F W) ∧
  (Nested F W ∨ RegularSplit (inc R K r) F W ∨ (∀i,W i=⊥ ∨ W i=⊤) → h)

theorem criteria (t : Flags F W) : Criterion x F W := by
  obtain ⟨hf,hw,⟨lo,hlo⟩,⟨hi,hhi⟩,w₀,w₁⟩ := t
  let g := inc R K r
  let A := lattice R ∘ F
  let B := lattice R ∘ W
  have z : lattice R (⊥ : Submodule K (Row K r)) = ⊥ := LinearMap.ker_eq_bot.mpr (injective R K r)
  have a : Antitone A := fun _ _ h => Submodule.comap_mono (hf h)
  have b : Monotone B := fun _ _ h => Submodule.comap_mono (hw h)
  have u : ∃p,A p=⊤ := ⟨lo,by simp [A,hlo]⟩
  have v : ∃p,A p=⊥ := ⟨hi,(congrArg (lattice R) hhi).trans z⟩
  have w : B 0=⊥ := (congrArg (lattice R) w₀).trans z
  have q : B (Fin.last l)=⊤ := by simp [B,w₁]
  have ht := criterion A B b a u q
  refine ⟨x.criterion F W hf hw ⟨lo,hlo⟩ w₁,ht.trans ?_,ht,
    splits_iff _ _ a b u v w q (fun _ => stable _ _),?_,?_⟩
  · refine forall_congr' fun i => forall_congr' fun p => ?_
    exact ⟨intersections (x.at_zero _),reflects (x.at_zero _) (stable g _) (stable g _)⟩
  · have he := basis_iff A B a b u v w q
    rw [show Module.finrank R (Row R r)=r from (Module.finrank_fintype_fun_eq_card R).trans (Fintype.card_fin r)] at he
    exact he
  rintro (h|h|h)
  · exact nested _ _ _ hw h
  · exact regular_split _ _ _ hw (injective R K r) h
  exact pure _ _ _ hw h

end d1claim1

/-!
## The two-step extension criterion
-/

section d1pair

open scoped Classical
variable {R M K V : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup V] [Module K V]
  (g : M →ₛₗ[algebraMap R K] V)
variable {g} (hg : Full g) (hj : Injective g) (A : Module.End K V)
def Integral (g : M →ₛₗ[algebraMap R K] V) := MapsTo A (Set.range g) (Set.range g)

include hg in
omit [IsDomain R] [IsFractionRing R K] in
theorem projection_iff (he : ∀x,A (A x)=A x) :
    Saturated (closure g A.range ⊔ closure g A.ker) ↔ Integral A g := by
  constructor
  · rintro h _ ⟨x,rfl⟩
    obtain ⟨a,u,ha,hu⟩ := hg (A (g x))
    have hm : a • x ∈ closure g A.range ⊔ closure g A.ker := by
      refine Submodule.mem_sup.mpr ⟨u,?_,a • x-u,?_,add_sub_cancel ..⟩
      · exact ⟨_,(A.map_smul (algebraMap R K a) _).trans hu⟩
      change A (g (a • x-u))=0
      rw [map_sub,g.map_smulₛₗ,←hu,map_sub,map_smul,map_smul,he,sub_self]
    obtain ⟨v,⟨z,hz⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp (h a ha _ hm)
    refine ⟨v,?_⟩
    rw [map_add,map_add,show A (g w)=0 from hw,add_zero,←hz,he]
  intro h
  suffices ht : closure g A.range ⊔ closure g A.ker=⊤ by rw [ht];exact Saturated.top
  refine top_unique fun v _ => ?_
  obtain ⟨x,hx⟩ := h (mem_range_self v)
  refine Submodule.mem_sup.mpr ⟨x,⟨_,hx.symm⟩,v-x,?_,add_sub_cancel ..⟩
  change A (g (v-x))=0
  rw [map_sub,map_sub,hx,he,sub_self]

def upper (p : ℤ) := if p<0 then ⊤ else if p=0 then A.range else ⊥
def lower (i : Fin 3) := if i=0 then ⊥ else if i=1 then A.ker else ⊤

theorem antitone_upper : Antitone (upper A) := by
  intro p q hp
  unfold upper
  split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega

theorem monotone_lower : Monotone (lower A) := by
  intro i j h
  unfold lower
  split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega

variable [IsPrincipalIdealRing R] [Module.Finite R M]
include hg hj in
theorem extension_iff (he : ∀x,A (A x)=A x) :
    FreeGrades (closure g ∘ upper A) (closure g ∘ lower A) ↔ Integral A g := by
  rw [criterion (closure g ∘ upper A) (closure g ∘ lower A) (fun _ _ h => Submodule.comap_mono (monotone_lower A h))
    (fun _ _ h => Submodule.comap_mono (antitone_upper A h)) ⟨-1,by simp [upper]⟩ (by simp [lower,Fin.last]),
    ← projection_iff hg A he]
  refine ⟨fun h => ?_,fun h i p => ?_⟩
  · simpa [upper,lower] using h 1 0
  have hb : closure g ⊥ = ⊥ := LinearMap.ker_eq_bot.mpr hj
  change Saturated (closure g (upper A p) ⊔ closure g (lower A i))
  unfold upper lower
  split_ifs <;> (try simp only [hb,Submodule.comap_top,bot_sup_eq,sup_bot_eq,top_sup_eq,sup_top_eq]) <;>
    first | exact h | exact Saturated.top | exact stable _ _ | rw [←hb];exact stable _ _

end d1pair

/-!
## A rank two variation of the filtration
-/

section d1example

open scoped Classical
variable (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  {K : Type} [Field K] [Algebra R K] [IsFractionRing R K] (a : K)
def graph : Module.End K (Row K 2) where
  toFun x := ![a*x 1,x 1]
  map_add' x y := by ext i;fin_cases i <;> simp [mul_add]
  map_smul' x y := by ext i;fin_cases i <;> simp [mul_left_comm]

theorem graph_idempotent (v : Row K 2) : graph a (graph a v)=graph a v := rfl

theorem graph_iff : C1 R (upper (graph a)) (lower (graph a)) ↔ ∃x, algebraMap R K x=a := by
  rw [C1,extension_iff (rows_full 2) (injective R K 2) _ (graph_idempotent a)]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h (mem_range_self (![0,1] : Row R 2))
    refine ⟨x 0,?_⟩
    have he : algebraMap R K (x 0)=a * algebraMap R K 1 := congrFun hx 0
    rwa [map_one,mul_one] at he
  rintro ⟨x,rfl⟩ _ ⟨z,rfl⟩
  refine ⟨![x*z 1,z 1],funext fun i => ?_⟩
  fin_cases i
  · exact map_mul (algebraMap R K) x (z 1)
  rfl

theorem pole (t : R) (ht : Irreducible t) :
    ¬C1 R (upper (graph (algebraMap R K t)⁻¹)) (lower (graph (algebraMap R K t)⁻¹)) := by
  rw [graph_iff]
  rintro ⟨u,hu⟩
  apply ht.not_isUnit
  apply isUnit_iff_exists_inv.mpr
  refine ⟨u, IsFractionRing.injective R K ?_⟩
  rw [map_mul,hu,mul_inv_cancel₀ (IsFractionRing.to_map_eq_zero_iff.not.mpr ht.ne_zero),map_one]

end d1example

/-!
## Boundary freeness of given filtration steps over a discrete valuation ring
-/

section d1audit

structure Claims : Prop where
  tests : ∀ {R K k : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] [Field k] (x : Place R k) {r l : ℕ}
    (F : ℤ → Submodule K (Row K r)) (W : Fin (l+1) → Submodule K (Row K r)),
    Flags F W → Criterion x F W
  extensions : ∀ {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] {r : ℕ} (P : Submodule K (Row K r)),
    ∃!L : Submodule R (Row R r),span (inc R K r) L=P ∧ Module.Free R (Row R r ⧸ L)
  base : ∀ {R K S L k : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Field L] [Algebra S L]
    [IsFractionRing S L] [Field k] (x : Place R k) (y : Place S k) (u : R →+* S) (v : K →+* L)
    (_ : ∀z, y.residue (u z)=x.residue z) (_ : ∀z,algebraMap S L (u z)=v (algebraMap R K z))
    {r l : ℕ} (F : ℤ → Submodule K (Row K r)) (W : Fin (l+1) → Submodule K (Row K r)),
    Flags F W → (C1 R F W ↔ C1 S (extend v ∘ F) (extend v ∘ W))
  frame : ∀ {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
    {r l : ℕ} (e : Row R r ≃ₗ[R] Row R r) (u : Row K r ≃ₗ[K] Row K r)
    (_ : ∀x,inc R K r (e x) = u (inc R K r x))
    (F : ℤ → Submodule K (Row K r)) (W : Fin (l+1) → Submodule K (Row K r)),
    Flags F W → (C1 R (act u ∘ F) (act u ∘ W) ↔ C1 R F W)
  two_step : ∀ {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] {r : ℕ} (A : Module.End K (Row K r)), (∀x,A (A x)=A x) →
    (C1 R (upper A) (lower A) ↔ Integral A (inc R K r))
  graph : ∀ {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (a : K), C1 R (upper (BoundaryFlag.graph a)) (lower (BoundaryFlag.graph a)) ↔
    ∃x, algebraMap R K x=a

theorem verified : Claims where
  tests x _ _ := criteria x
  extensions P := canonical (injective _ _ _) (rows_full _) P
  base x y u v a b _ _ F W h := invariant x y u v a b F W h.1 h.2.1 h.2.2.1 h.2.2.2.2.2
  frame e u a F W h := moves e u a F W h.1 h.2.1 h.2.2.1 h.2.2.2.2.2
  two_step A h := extension_iff (rows_full _) (injective _ _ _) A h
  graph a := graph_iff _ a

end d1audit

end
end SharpPeriods.BoundaryFlag
