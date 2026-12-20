module

public import PeriodSpecializationAffine.Cover

@[expose] public section

/-!
# Rational specialization on any smooth affine variety
-/

namespace SharpPeriods.SpecializationAffine

open Set Function SpecializationRelative SpecializationBaseChange

set_option autoImplicit false

noncomputable section

/-!
## Finitely many global generators over the zero-order specialization operators
-/

section dFinite

open scoped Classical
variable {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R] {g : R}

theorem reduced : IsReduced R := by
  obtain ⟨C⟩ := cover (0:R)
  refine ⟨fun r hr => ?_⟩
  apply (⊥ : Submodule R R).mem_of_span_eq_top_of_smul_pow_mem _ C.full r
  intro i
  let _ := C.std i
  have _ := (standard (0 : Away i.val)).1
  have hh : cut i.val r = 0 := isNilpotent_iff_eq_zero.mp (hr.map (cut i.val))
  obtain ⟨k,hk⟩ := IsLocalization.Away.exists_of_eq (S := Away i.val) i.val
    (hh.trans (map_zero (cut i.val)).symm)
  exact ⟨k,hk.trans (mul_zero _)⟩

namespace Cover
variable (C : Cover g) (a : ℚ)

theorem generators (i : C.s) : ∃ s : Finset (Jet R),(∀ v ∈ s,v ∈ C.V a) ∧
    ∀ L : Submodule R (Jet R),Stable (scalar R) g L → (∀ v ∈ s,v ∈ L) → (C.B i).V a ≤ expand (cut i.val) L := by
  obtain ⟨u,hu,h⟩ := (C.B i).coherent a
  choose k v hv he using fun j : u => C.numerator i (hu j.val j.prop)
  refine ⟨Finset.univ.image v,fun w hw => ?_,fun L hL h' => h _ (SpecializationBaseChange.stable _ hL) ?_⟩
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    exact hv j
  intro w hw
  let j : u := ⟨w,hw⟩
  apply cancel _ ((unit _).pow (k j))
  rw [show cut i.val i.val ^ k j • w = push (cut i.val) (v j) from he j]
  exact lift _ (h' _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

theorem coherent : SpecializationRelative.Finite (scalar R) g (C.V a) := by
  choose s hs hk using C.generators a
  refine ⟨Finset.univ.biUnion s,fun v hv => ?_,fun L hL h v hv => local_mem L C.s C.full fun i => ?_⟩
  · obtain ⟨i,_,h'⟩ := Finset.mem_biUnion.mp hv
    exact hs i _ h'
  exact hk i _ hL (fun w hw => h w (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hw⟩)) (C.mem.mp hv i)

end Cover

end dFinite

/-!
## One grid and one nilpotence exponent at each jump
-/

section dGrid

open scoped Classical
open SpecializationRoots (tick)
variable {R : Type} [CommRing R] [Algebra ℂ R] {g : R}

theorem refine_grid (A : KM (scalar R) g) {m : ℕ} (hm : 0 < m) (hd : A.m ∣ m) {j : ℤ} {a : ℚ}
    (h : tick m j < a) : A.V a ≤ A.V (tick m (j+1)) := by
  obtain ⟨i,hi,hi'⟩ := SpecializationRoots.covers A.pos (tick m j)
  refine le_trans (A.grid i _ (hi.trans_lt h)) (A.decreasing ?_)
  obtain ⟨n,hn⟩ := hd
  have hq : 0 < (m:ℚ) := by exact_mod_cast hm
  have hp : 0 < (A.m:ℚ) := by exact_mod_cast A.pos
  have t : tick A.m (i+1) = tick m ((i+1)*n) := by
    unfold tick
    apply (div_eq_div_iff hp.ne' hq.ne').mpr
    rw [hn]
    push_cast
    ring
  rw [t,tick,tick,div_lt_div_iff_of_pos_right hq] at hi'
  rw [t,tick,tick,div_le_div_iff_of_pos_right hq]
  exact_mod_cast (show j+1 ≤ (i+1)*(n:ℤ) from Int.add_one_le_iff.mpr (by exact_mod_cast hi'))

theorem step_stable (A : KM (scalar R) g) (a b : ℚ) (k : ℕ) :
    MapsTo (step R g a ^ k) (A.V b) (A.V b) := by
  induction k with
  | zero => exact fun _ h => h
  | succ k ih =>
    rw [pow_succ']
    intro v hv
    exact (A.V b).sub_mem ((A.stable b).E (ih hv)) ((A.V b).smul_mem _ (ih hv))

namespace Cover
variable (C : Cover g)
def m := ∏ i : C.s,(C.B i).m
theorem pos : 0 < C.m := Finset.prod_pos fun i _ => (C.B i).pos
theorem grid (j : ℤ) (a : ℚ) (h : tick C.m j < a) : C.V a ≤ C.V (tick C.m (j+1)) := by
  intro v hv
  exact C.mem.mpr fun i => refine_grid (C.B i) C.pos
    (Finset.dvd_prod_of_mem (fun i => (C.B i).m) (Finset.mem_univ i)) h (C.mem.mp hv i)

theorem exhaustive (v : Jet R) : ∃ a,v ∈ C.V a := by
  choose b hb using fun i => (C.B i).exhaustive (push (cut i.val) v)
  obtain ⟨a,ha⟩ := (finite_range b).bddBelow
  exact ⟨a,C.mem.mpr fun i => (C.B i).decreasing (ha (mem_range_self i)) (hb i)⟩

theorem uniform (a : ℚ) : ∃ (b : ℚ) (k : ℕ),a < b ∧ MapsTo (step R g a ^ k) (C.V a) (C.V b) := by
  choose b k hb hk using fun i => C.nil i a
  obtain ⟨j,hj,hj'⟩ := SpecializationRoots.covers C.pos a
  let l := Finset.univ.sup k
  refine ⟨_,l,hj',fun v hv => C.mem.mpr fun i => ?_⟩
  rw [← pushed_nil]
  apply refine_grid (C.B i) C.pos (Finset.dvd_prod_of_mem (fun i => (C.B i).m) (Finset.mem_univ i))
    (hj.trans_lt (hb i))
  have h : k i ≤ l := Finset.le_sup (Finset.mem_univ i)
  rw [← Nat.sub_add_cancel h,pow_add,Module.End.mul_apply]
  exact step_stable _ _ _ _ (hk i (C.mem.mp hv i))
end Cover

end dGrid

/-!
## Rational specialization on any smooth affine variety
-/

section dGlue

variable {R : Type} [CommRing R] [Algebra ℂ R] {g : R}

namespace Cover
variable (C : Cover g)

theorem stable (a : ℚ) : Stable (scalar R) g (C.V a) := by
  have h := fun i : C.s => pull_stable (cut i.val) (etale i.val) ((C.B i).stable a)
  exact ⟨fun _ hv => C.mem.mpr (fun i => (h i).t (C.mem.mp hv i)),
    fun _ hv => C.mem.mpr (fun i => (h i).E (C.mem.mp hv i)),
    fun d _ hv => C.mem.mpr (fun i => (h i).fields d (C.mem.mp hv i))⟩

theorem positive (a : ℚ) (ha : 0 < a) : C.V (a+1) ≤ (C.V a).map (target R g) := by
  intro v hv
  apply local_mem _ C.s C.full
  intro i
  rw [← SpecializationBaseChange.image _ (pushed_target _ _),C.recovers]
  exact (C.B i).positive a ha (C.mem.mp hv i)

variable [Algebra.Smooth ℂ R]
def glue : KM (scalar R) g where
  V := C.V
  decreasing _ _ h _ hv := C.mem.mpr fun i => (C.B i).decreasing h (C.mem.mp hv i)
  exhaustive := C.exhaustive
  m := C.m
  pos := C.pos
  grid := C.grid
  coherent := C.coherent
  stable := C.stable
  x a v hv := C.mem.mpr fun i => by rw [← pushed_target];exact (C.B i).x a (C.mem.mp hv i)
  d a v hv := C.mem.mpr fun i => by rw [← pushed_up];exact (C.B i).d a (C.mem.mp hv i)
  positive := C.positive
  nil a v hv := by
    obtain ⟨b,k,hb,hk⟩ := C.uniform a
    exact ⟨b,k,hb,hk hv⟩

end Cover

variable [Algebra.Smooth ℂ R] (g : R)
def functions := (cover g).some.glue
theorem functions_uniform : Uniform (functions g) := (cover g).some.uniform

variable {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]
def canonical (F : FormalConnection.Flat R M) := fromScalar (functions g) F (functions_uniform g)

variable {g} {F : FormalConnection.Flat R M}
theorem formula (A : KM F g) : A.V = tensor M (functions g) :=
  from_scalar A _ (functions_uniform _)
theorem uniform (A : KM F g) : Uniform A := uniform_of_scalar A _ (functions_uniform _)

theorem bijective (A : KM F g) (hb : Saturated g (⊥ : Submodule R M))
    (L : ℕ → Submodule R M) (hl : Antitone L) (hs : ∀ j,Saturated g (L j)) {a : ℚ} (ha : 0 < a) :
    BijOn (target M g) (↑(A.V a ⊓ flag L)) (↑(A.V (a+1) ⊓ flag L)) := by
  have _ := reduced (R := R)
  exact division A _ (functions_uniform _) hb L hl hs ha

end dGlue

end
end SharpPeriods.SpecializationAffine
