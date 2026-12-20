module

public import PeriodSpecializationRelative.Scalar

@[expose] public section

/-!
# Rational V-filtration for a coherent algebraic connection
-/

namespace SharpPeriods.SpecializationRelative

open Set Function AlgebraicBundleGrowth

set_option autoImplicit false

noncomputable section

/-!
## Tensor extension of the rational filtration
-/

section rTensor

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def copy (m : M) := jet (LinearMap.toSpanSingleton R M m)

theorem copied (m : M) (v : Jet R) (j : ℕ) : copy m v j = v j • m := rfl

def multiplyRight (v : Jet R) : M →ₗ[R] Jet M where
  toFun m := copy m v
  map_add' u w := Finsupp.ext fun _ => smul_add _ u w
  map_smul' a u := Finsupp.ext fun _ => smul_comm _ a u

variable [Algebra ℂ R] {g : R} (A : KM (scalar R) g) (M)

def tensor (a : ℚ) := ⨆ m : M, (A.V a).map (copy m)

theorem tensor_anti : Antitone (tensor M A) :=
  fun _ _ h => iSup_mono fun _ => Submodule.map_mono (A.decreasing h)

variable {M}

theorem into (m : M) {a : ℚ} {v : Jet R} (hv : v ∈ A.V a) : copy m v ∈ tensor M A a :=
  (le_iSup (fun w : M => (A.V a).map (copy w)) m) ⟨v,hv,rfl⟩

theorem tensor_contains (v : Jet M) : ∃ a, v ∈ tensor M A a := by
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0,Submodule.zero_mem _⟩
  | add _ _ h k =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := k
    exact ⟨min a b,(tensor M A _).add_mem (tensor_anti M A (min_le_left ..) ha)
      (tensor_anti M A (min_le_right ..) hb)⟩
  | single k m =>
    obtain ⟨a,ha⟩ := A.exhaustive (Finsupp.single k 1)
    refine ⟨a,?_⟩
    simpa [copy,jet_single] using into A m ha

theorem tensor_maps {L : Module.End R (Jet M)} {D : Module.End R (Jet R)}
    (h : ∀ m v,L (copy m v) = copy m (D v)) {a b : ℚ} (he : MapsTo D (A.V a) (A.V b)) :
    MapsTo L (tensor M A a) (tensor M A b) := by
  change tensor M A a ≤ (tensor M A b).comap L
  refine iSup_le fun m => ?_
  rintro _ ⟨v,hv,rfl⟩
  rw [Submodule.mem_comap,h]
  exact into A m (he hv)

theorem along_copied (F : FormalConnection.Flat R M) (d : Derivation ℂ R R) (m : M) (v : Jet R) :
    along F g d (copy m v) = copy m (along (scalar R) g d v) + copy (F.apply d m) v := by
  ext j
  have e : up R M (copy m v) = copy m (up R R v) := raise_jet _ v
  simp only [apply_along,Finsupp.add_apply,e,copied,F.leibniz,smul_eq_mul,sub_smul,mul_smul]
  change d (v j) • m + v j • F.apply d m - d g • up R R v j • m =
    d (v j) • m - d g • up R R v j • m + v j • F.apply d m
  abel

end rTensor

/-!
## Finite horizontal generation after tensor extension
-/

section rHorizontal

open scoped Classical
variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
variable {g : R} (A : KM (scalar R) g)

variable (F : FormalConnection.Flat R M) (a : ℚ)
theorem tensor_stable : Stable F g (tensor M A a) := by
  refine ⟨tensor_maps A (fun m v => target_jet _ g v) (A.stable a).t,
    tensor_maps A (fun m v => euler_jet _ g v) (A.stable a).E,?_⟩
  intro d x hx
  let S := tensor M A a
  refine Submodule.iSup_induction _ (motive := fun x => along F g d x ∈ S) hx
    (fun m x hx => ?_) (by simp) (fun _ _ h h' => by rw [map_add];exact S.add_mem h h')
  obtain ⟨v,hv,rfl⟩ := hx
  rw [along_copied]
  exact S.add_mem (into A _ ((A.stable a).fields d hv)) (into A _ hv)

theorem tensor_coherent [Module.Finite R M] : Finite F g (tensor M A a) := by
  obtain ⟨s,hs⟩ := (Module.Finite.fg_top (R := R) (M := M))
  obtain ⟨u,hu,he⟩ := A.coherent a
  refine ⟨s.biUnion (fun m => u.image (copy m)),?_,?_⟩
  · intro x hx
    obtain ⟨m,_,hv⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨v,hw,rfl⟩ := Finset.mem_image.mp hv
    exact into A _ (hu _ hw)
  intro S hS hv
  let U := ⨅ m : M,S.comap (copy m)
  have hm (v : Jet R) : v ∈ U ↔ ∀ m: M, copy m v ∈ S := Submodule.mem_iInf _
  have hU : Stable (scalar R) g U := by
    refine ⟨fun v h => (hm _).mpr fun m => ?_,fun v h => (hm _).mpr fun m => ?_,
      fun d v h => (hm _).mpr fun m => ?_⟩
    · rw [copy,← target_jet]
      exact hS.t ((hm _).mp h _)
    · rw [copy,← euler_jet]
      exact hS.E ((hm _).mp h _)
    rw [eq_sub_of_add_eq (along_copied F d m v).symm]
    exact S.sub_mem (hS.fields d ((hm _).mp h _)) ((hm _).mp h _)
  have him : A.V a ≤ U := by
    refine he U hU fun v h => (hm _).mpr ?_
    have hh : ⊤ ≤ S.comap (multiplyRight v) := by
      rw [← hs]
      refine Submodule.span_le.mpr fun m h' => ?_
      exact hv _ (Finset.mem_biUnion.mpr ⟨m,h',Finset.mem_image_of_mem _ h⟩)
    exact fun m => hh (Submodule.mem_top : m ∈ (⊤ : Submodule R M))
  refine iSup_le fun m => ?_
  rintro v ⟨w,hw,rfl⟩
  exact (hm w).mp (him hw) _

end rHorizontal

/-!
## Rational V-filtration for a coherent algebraic connection
-/

section rConnection

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
variable {g : R} (A : KM (scalar R) g)

variable (F : FormalConnection.Flat R M)

def Uniform {g : R} {F : FormalConnection.Flat R M} (B : KM F g) :=
  ∀ a,∃ (b : ℚ) (k : ℕ), a < b ∧ MapsTo (step M g a ^ k) (B.V a) (B.V b)

theorem tensor_uniform (h : Uniform A) (a : ℚ) :
    ∃ (b : ℚ) (k : ℕ), a < b ∧ MapsTo (step M g a ^ k) (tensor M A a) (tensor M A b) := by
  obtain ⟨b,k,hb,hk⟩ := h a
  exact ⟨b,k,hb,tensor_maps A (fun m v => nil_jet _ g a k v) hk⟩

variable [Module.Finite R M]
def fromScalar (h : Uniform A) : KM F g where
  V := tensor M A
  decreasing := tensor_anti M A
  exhaustive := tensor_contains A
  m := A.m
  pos := A.pos
  grid j a h := iSup_mono fun _ => Submodule.map_mono (A.grid j a h)
  coherent a := tensor_coherent A F a
  stable := tensor_stable A F
  x a := tensor_maps A (fun m v => target_jet _ g v) (A.x a)
  d a := tensor_maps A (fun m v => raise_jet _ v) (A.d a)
  positive a ha := iSup_le fun m => by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,rfl⟩ := A.positive a ha hv
    exact ⟨copy m w,into A m hw,target_jet _ _ _⟩
  nil a v hv := by
    obtain ⟨b,k,hb,hk⟩ := tensor_uniform (M := M) A h a
    exact ⟨b,k,hb,hk hv⟩

variable [Algebra.Smooth ℂ R] {n : ℕ} (D : Coframe.Coordinates ℂ R (Fin n))
def canonical (g : R) := fromScalar (structureSheaf D g) F (bound (SpecializationLaurent.canonical D g))

theorem canonical_uniform (g : R) : Uniform (canonical F D g) :=
  tensor_uniform _ (bound (SpecializationLaurent.canonical D g))

end rConnection

end
end SharpPeriods.SpecializationRelative
