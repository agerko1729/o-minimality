module

public import PeriodBoundaryCompatibility.Theorem

@[expose] public section

/-!
# A differential submodule is determined by its localization and its exceptional grade
-/

noncomputable section

namespace SharpPeriods.SaitoDifferential

open Set Function Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryV BoundaryMinimal
open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryCyclic (meet)
set_option autoImplicit false

variable {r : ℕ} {A : Sq K r} (h : Specializable A) {W : Submodule K (Row K r)}
  {U R : Submodule O (Row K r)}


def Localizes (U : Submodule O (Row K r)) (W : Submodule K (Row K r)) :=
  ∀ x,x∈W ↔ ∃ n:ℕ,X^n • x∈U

theorem Localizes.le (p : Localizes U W) : U≤W.restrictScalars O :=
  fun x hx => (p x).mpr ⟨0,by rwa [pow_zero,one_smul]⟩

theorem divides {x : Row K r} (n : ℕ) (u : X^n • x∈W) : x∈W := by
  rw [← IsScalarTower.algebraMap_smul K, map_pow] at u
  exact (W.smul_mem_iff (pow_ne_zero n BoundaryPull.nz)).mp u

theorem horizontal (p : MapsTo (operator A) W W) : Stable A (W.restrictScalars O) :=
  fun _ u => W.smul_mem _ (p u)

include h in
theorem step (s : Stable A U) (t : Stable A R) {b : ℚ} (hb : b≠0)
    (e : U⊓higher A b≤R) : U⊓V A b≤R := by
  rintro x ⟨hx,hy⟩
  let z : complex (V A b) := ⟨x,hy⟩
  obtain ⟨_,⟨v,hv,rfl⟩,w⟩ := (derivative_iso h b s hb).ge (in_grade b (x:=z) hx)
  have a := e ⟨hv,nested h (lt_add_one b) v.prop⟩
  have d : x-derivation A v.val∈higher A b := (BoundaryV.represents z _).mp w.symm
  exact (sub_add_cancel x (derivation A v.val)) ▸ R.add_mem (e ⟨U.sub_mem hx (s hv),d⟩) (t a)

variable (p : MapsTo (operator A) W W) (s : Stable A U) (u : Localizes U W)
include h p s u
theorem positive : meet (higher A 0) W≤U := by
  rintro x ⟨hx,hy⟩
  obtain ⟨b,hb,hv⟩ := ((properties h).above 0 x).mp hx
  have g : (W.restrictScalars O⊓V A b).FG := ((properties h).window b).finite.of_le inf_le_right
  obtain ⟨d,hd⟩ := Nearby.uniform g (fun y t => (u y).mp t.1)
  have f : W.restrictScalars O⊓V A (b+d)≤U := by
    rw [period h]
    rintro _ ⟨t,y,q,rfl⟩
    exact hd ⟨y,⟨divides d t,q⟩,rfl⟩
  exact BoundaryMinimal.descend h (U:=fun J => W.restrictScalars O⊓J≤U)
    (le_add_of_nonneg_right (Nat.cast_nonneg d)) f
    (fun c hc _ => step h (horizontal p) s (hb.trans_le hc).ne') ⟨hy,hv⟩

theorem determines (t : Stable A R) (q : R≤W.restrictScalars O) (e : grade A 0 R≤grade A 0 U) : R≤U := by
  have b : R⊓V A 0≤U := by
    rintro x ⟨hx,hv⟩
    let y : complex (V A 0) := ⟨x,hv⟩
    obtain ⟨w,hw,he⟩ := e (in_grade 0 (x:=y) hx)
    have d := (BoundaryV.represents y w).mp he.symm
    exact (sub_add_cancel x w.val) ▸ U.add_mem (positive h p s u ⟨d,W.sub_mem (q hx) (u.le hw)⟩) hw
  intro x hx
  obtain ⟨a,ha⟩ := (properties h).exhaustive x
  rcases le_total 0 a with hl|hl
  · exact b ⟨hx,(properties h).decreasing hl ha⟩
  exact BoundaryMinimal.descend h (U:=fun J => R⊓J≤U) hl b (fun _ _ z => step h t s z.ne) ⟨hx,ha⟩


end SharpPeriods.SaitoDifferential
