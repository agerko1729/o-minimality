module

public import PeriodSpecializationRelative.Module

@[expose] public section

/-!
# The intrinsic filtration does not depend on the coordinates
-/

namespace SharpPeriods.SpecializationRelative

open Set Function AlgebraicBundleGrowth

set_option autoImplicit false

noncomputable section

/-!
## The normal axis over the complex numbers
-/

section rWeyl

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
variable [Module ℂ M] [IsScalarTower ℂ R M] (M) (g : R)

def normal : Weyl ℂ 1 (Jet M) where
  x _ := (target M g).restrictScalars ℂ
  d _ := (up R M).restrictScalars ℂ
  xx _ _ := .refl _
  dd _ _ := .refl _
  dx i j := by
    rw [ite_eq_left (Subsingleton.elim i j)]
    exact LinearMap.ext fun v => sub_eq_iff_eq_add'.mpr (weyl g v)

theorem translates (a : ℚ) (v : Jet M) : SpecializationNearby.step (normal M g) a v = step M g a v := by
  rw [SpecializationNearby.step,SpecializationRoots.eval,Rat.cast_sub,Rat.cast_one,
    sub_smul,one_smul,step,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
    IsScalarTower.algebraMap_smul R,weyl]
  change target M g (up R M v) - ((a:ℂ) • v - v) = _
  abel

theorem translates_power (a : ℚ) (k : ℕ) (v : Jet M) :
    (SpecializationNearby.step (normal M g) a ^ k) v = (step M g a ^ k) v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih,translates]

variable {M g} {F : FormalConnection.Flat R M} (A : KM F g)

def pre : SpecializationRoots.PreV (normal M g) 0 where
  V a := (A.V a).restrictScalars ℂ
  decreasing _ _ h := A.decreasing h
  exhaustive := A.exhaustive
  grid := ⟨A.m,A.pos,A.grid⟩
  action s a := by
    rcases s with i|i <;> rw [show i=0 from Subsingleton.elim ..]
    · rw [show SpecializationEuler.grade 0 (.inl 0 : Symbol 1) = 1 by decide,Int.cast_one]; exact A.x a
    · rw [show SpecializationEuler.grade 0 (.inr 0 : Symbol 1) = -1 by decide,Int.cast_neg,Int.cast_one,
        ← sub_eq_add_neg]; exact A.d a
  nil a v hv := by
    obtain ⟨b,k,hb,he⟩ := A.nil a v hv
    refine ⟨b,k,hb,?_⟩
    change (SpecializationNearby.step (normal M g) a ^ k) v ∈ A.V b
    rwa [translates_power]

end rWeyl

/-!
## Functorial action on jets
-/

section rNaturality

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable {N : Type} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (g : R)

def jet : Jet M →ₗ[R] Jet N := Finsupp.mapRange.linearMap f

theorem apply_jet (v : Jet M) (j : ℕ) : jet f v j = f (v j) := rfl
theorem jet_single (j : ℕ) (v : M) : jet f (Finsupp.single j v) = Finsupp.single j (f v) :=
  Finsupp.mapRange_single (hf := f.map_zero)

theorem raise_jet (v : Jet M) : up R N (jet f v) = jet f (up R M v) := by
  have e : (up R N).comp (jet f) = (jet f).comp (up R M) := Finsupp.lhom_ext
    (fun _ _ => by simp only [LinearMap.comp_apply,jet_single,raise])
  exact DFunLike.congr_fun e v

theorem target_jet (v : Jet M) : target N g (jet f v) = jet f (target M g v) := by
  have e : (down R N).comp (jet f) = (jet f).comp (down R M) := Finsupp.lhom_ext
    (fun _ _ => by simp only [LinearMap.comp_apply,jet_single,lower,map_smul])
  rw [multiply,multiply,map_sub,map_smul]
  exact congrArg (g • jet f v - ·) (DFunLike.congr_fun e v)

theorem euler_jet (v : Jet M) : euler N g (jet f v) = jet f (euler M g v) := by
  simp only [euler,Module.End.mul_apply,target_jet,raise_jet]

variable [Algebra ℂ R]
theorem nil_jet (a : ℚ) (k : ℕ) (v : Jet M) : (step N g a ^ k) (jet f v) = jet f ((step M g a ^ k) v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih]
    simp only [step,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,euler_jet,map_sub,map_smul]

variable {F : FormalConnection.Flat R M} {G : FormalConnection.Flat R N}
def Horizontal (F : FormalConnection.Flat R M) (G : FormalConnection.Flat R N) (f : M →ₗ[R] N) :=
  ∀ d v, G.apply d (f v) = f (F.apply d v)

theorem along_jet (h : Horizontal F G f) (d : Derivation ℂ R R) (v : Jet M) :
    along G g d (jet f v) = jet f (along F g d v) := by
  ext j
  simp only [apply_jet,apply_along,raise_jet,map_sub,map_smul,h d]

end rNaturality

/-!
## The intrinsic filtration does not depend on the coordinates
-/

section rUnique

open scoped Classical
variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]

variable {F : FormalConnection.Flat R M} {g : R} (A B : KM F g)

theorem common (s : Finset (Jet M)) : ∃ a,∀ v ∈ s,v ∈ A.V a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert v s _ ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := A.exhaustive v
    refine ⟨min a b,fun w hw => ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact A.decreasing (min_le_right ..) hb
    exact A.decreasing (min_le_left ..) (ha _ hw)

theorem raised (a : ℚ) (k : ℕ) : MapsTo (target M g ^ k) (A.V a) (A.V (a+k)) := by
  induction k with
  | zero => simp only [Nat.cast_zero,add_zero];exact fun _ h => h
  | succ k ih => rw [pow_succ',Nat.cast_succ,← add_assoc];exact fun _ h => A.x _ (ih h)

theorem cofinal (a : ℚ) : ∃ b,A.V b ≤ B.V a := by
  obtain ⟨s,_,hs⟩ := A.coherent 1
  obtain ⟨c,hc⟩ := common B s
  have h := hs _ (B.stable c) hc
  obtain ⟨k,hk⟩ := exists_nat_gt (a-c)
  refine ⟨1+k,?_⟩
  rw [← powers A zero_lt_one k]
  rintro _ ⟨v,hv,rfl⟩
  exact B.decreasing (by linarith) (raised B c k (h hv))

theorem unique : A.V = B.V := by
  let _ := Module.compHom M (algebraMap ℂ R)
  let _ := IsScalarTower.of_compHom ℂ R M
  have he : (pre A).V = (pre B).V := (pre A).unique (cofinal A B) (cofinal B A)
  ext a v
  change v ∈ (pre A).V a ↔ v ∈ (pre B).V a
  rw [he]

end rUnique

end
end SharpPeriods.SpecializationRelative
