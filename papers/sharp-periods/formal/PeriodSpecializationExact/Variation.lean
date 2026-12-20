module

public import PeriodSpecializationExact.Stage

@[expose] public section

/-!
# Supported sections in the kernel of the variation morphism
-/

namespace SharpPeriods.SpecializationExact

open SharpPeriods.Lattice Nearby Specialization SpecializationSmooth Submodule Function

set_option autoImplicit false

noncomputable section

/-!
## The unipotent variation morphism of the graph
-/

section Var

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {E : EulerOp R N} (G : Graph E)

theorem shift {x : N} (hx : x ∈ G.source 0) : E.t • x ∈ G.source 1 := by
  change Jets.base R N (E.t • x) ∈ G.V 1
  rw [← Jets.target_base,← zero_add (1:ℚ)]
  exact G.shift 0 hx

def advance : G.source 0 →ₗ[R] G.source 1 :=
  (E.t • (G.source 0).subtype).codRestrict _ fun x => shift G x.prop

/-- The unipotent variation is induced by the target coordinate t of the graph. -/
def target : (Jets N ⧸ more G 0) →ₗ[R] (Jets N ⧸ more G 1) :=
  (more G 0).mapQ (more G 1) (Jets.target E.t) (by
    rintro _ ⟨b,hb,hx⟩
    exact ⟨_,lt_add_of_pos_left _ hb,G.shift b hx⟩)

theorem target_rep (x : G.source 0) :
    target G (representative G 0 x).val = (representative G 1 (advance G x)).val := by
  change (more G 1).mkQ (Jets.target E.t (Jets.base R N x.val)) = (more G 1).mkQ (Jets.base R N (E.t • x.val))
  rw [Jets.target_base]

def variation : stage G 0 →ₗ[R] stage G 1 :=
  ((target G).domRestrict (stage G 0)).codRestrict _ (fun x => by
    obtain ⟨y,rfl⟩ := representative_surj G 0 x
    change target G (representative G 0 y).val ∈ stage G 1
    rw [target_rep]
    exact Subtype.prop _)

theorem variation_rep (x : G.source 0) : variation G (representative G 0 x) = representative G 1 (advance G x) :=
  Subtype.ext (target_rep G x)

end Var

/-!
## The natural map from unipotent nearby sections to the ordinary tensor quotient
-/

section Map

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {E : EulerOp R N}
  (G : Graph E) (h : G.Admissible) (S : Steps G.V)

abbrev multiples (E : EulerOp R N) := lower (⊤ : Submodule R N) E.t

def toQuotient : G.source 1 →ₗ[R] (N ⧸ multiples E) := (multiples E).mkQ.domRestrict (G.source 1)

include h in
theorem descends : (representative G 1).ker ≤ (toQuotient G).ker := by
  intro x hx
  obtain ⟨b,hb,hx⟩ := (representative_zero G 1 h x).mp hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr (SpecializationSmooth.upper (G.filtered h) hb hx)

def quotient : stage G 1 →ₗ[R] (N ⧸ multiples E) :=
  LinearMap.liftOfSurjective (representative_surj G 1) ⟨_,descends G h⟩

theorem quotient_rep (x : G.source 1) :
    quotient G h (representative G 1 x) = (multiples E).mkQ x.val :=
  LinearMap.equivOfSurjective_apply _ (descends G h)

include S in
theorem quotient_surj : Surjective (quotient G h) := by
  intro z
  obtain ⟨x,rfl⟩ := (multiples E).mkQ_surjective z
  obtain ⟨y,hy,w,hw,rfl⟩ := mem_sup.mp (show x ∈ G.source 1 ⊔ lower ⊤ E.t by rw [graph_cover G h S]; trivial)
  refine ⟨representative G 1 ⟨y,hy⟩,?_⟩
  have he : (multiples E).mkQ w = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hw
  rw [quotient_rep,map_add,he,add_zero]

include S in
theorem quotient_ker : (quotient G h).ker = (variation G).range := by
  ext x
  obtain ⟨y,rfl⟩ := representative_surj G 1 x
  constructor
  · intro hz
    rw [LinearMap.mem_ker,quotient_rep] at hz
    obtain ⟨w,_,hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
    change E.t • w = y.val at hw
    let z : G.source 0 := ⟨w,graph_preimage G h S (hw.symm ▸ y.prop)⟩
    exact ⟨representative G 0 z,by rw [variation_rep,show advance G z = y from Subtype.ext hw]⟩
  · rintro ⟨z,hz⟩
    obtain ⟨w,rfl⟩ := representative_surj G 0 z
    rw [← hz,variation_rep,LinearMap.mem_ker,quotient_rep]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (lower_mem _ _ mem_top)

end Map

/-!
## Supported sections in the kernel of the variation morphism
-/

section Inject

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {E : EulerOp R N}
  (G : Graph E) (h : G.Admissible) (S : Steps G.V)

abbrev killed (E : EulerOp R N) := LinearMap.ker (E.t • (LinearMap.id : N →ₗ[R] N))

def fromKernel : killed E →ₗ[R] G.source 0 :=
  Submodule.inclusion (fun x hx => graph_preimage G h S (by
    change E.t • x = 0 at hx
    rw [hx]; exact zero_mem _))

def inject : killed E →ₗ[R] stage G 0 :=
  (representative G 0).comp (fromKernel G h S)

theorem inject_rep (x : killed E) : inject G h S x = representative G 0 (fromKernel G h S x) := rfl

theorem injective [IsNoetherianRing R] : Injective (inject G h S) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext
  have hv := (representative_zero G 0 h (fromKernel G h S x)).mp hx
  refine torsion_free (G.filtered h) G.D (steps G h S) hv 1 ?_
  rw [pow_one]
  exact x.prop

theorem inject_range : (inject G h S).range = (variation G).ker := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    have he : advance G (fromKernel G h S x) = 0 := Subtype.ext x.prop
    rw [LinearMap.mem_ker,inject_rep,variation_rep,he,map_zero]
  · intro x hx
    obtain ⟨y,rfl⟩ := representative_surj G 0 x
    rw [LinearMap.mem_ker,variation_rep,representative_zero G 1 h,plus_shift] at hx
    obtain ⟨z,hz,he⟩ := hx
    change E.t • z = E.t • y.val at he
    let u : G.source 0 := ⟨z,plus_le (G.filtered h) 0 hz⟩
    have hu := (representative_zero G 0 h u).mpr hz
    let v : killed E := ⟨y.val-z,by change E.t • (y.val-z) = 0; rw [smul_sub,he,sub_self]⟩
    have hv : fromKernel G h S v = y - u := rfl
    exact ⟨v,by rw [inject_rep,hv,map_sub,hu,sub_zero]⟩

end Inject

end
end SharpPeriods.SpecializationExact
