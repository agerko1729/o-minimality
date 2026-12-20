module

public import PeriodPureCoordinates.Vanishing

@[expose] public section

/-! # Identifying the row cohomology with the complex line. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureCoordinates
open Cech AlgebraicPairs FormalComparison.Pair
variable {m : ℕ}

open AlgebraicBundleDiagram AlgebraicBundleCech PureGraded
variable {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering m K)
  [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)] (n : ℕ)
attribute [local instance] rowGroup rowModule kernelAdd kernelModule

variable {V : Face m → Type} [∀i,AddCommGroup (V i)] [∀i,Module ℂ (V i)]
  (P : PureBott.Diagram (Koszul.index (Fin m)) V)

local instance rowAdd : AddCommGroup (Row (system A) n) := rowGroup (system A) n
local instance rowMod : Module ℂ (Row (system A) n) := rowModule (system A) n
local instance kerGroup (k) : AddCommGroup (kernel (system A) k n) := kernelAdd (system A) k n
local instance kerMod (k) : Module ℂ (kernel (system A) k n) := kernelModule (system A) k n
namespace Model
variable {A n P} (X : Model A n P) (k : ℕ) {q : ℕ} {z : PureBott.Space V}
  (h : P.Generator q z)

theorem test (v : kernel (system A) k n) :
    (image (system A) k n).mkQ v=0 ↔ X.map v.val∈P.d.range := by
  rw [←X.exact_iff,←LinearMap.mem_ker,Submodule.ker_mkQ]
  rfl

include X h in
theorem line : Nonempty (ℂ ≃ₗ[ℂ] Horizontal (system A) (n+q) n) := by
  let k := n+q
  let B := (image (system A) k n).mkQ
  obtain ⟨w,hw⟩ := X.onto z
  have mem : w∈kernel (system A) k n := by
    refine ⟨(X.level _ _).mpr (fun i e => ?_),(X.closed_iff w).mpr ?_⟩
    · rw [hw,h.level i (by omega)]
    rw [hw,h.closed]
  let v : kernel (system A) k n := ⟨w,mem⟩
  let L : ℂ →ₗ[ℂ] Horizontal (system A) k n := LinearMap.toSpanSingleton ℂ _ (B v)
  have eq (c) : L c = B (c • v) := (B.map_smul c v).symm
  have r (c : ℂ) : X.map (c • v).val = c • z := by
    change X.map (c • w) = _
    rw [map_smul,hw]
  refine ⟨LinearEquiv.ofBijective L ⟨?_,?_⟩⟩
  · refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun c e => ?_)
    rw [eq] at e
    obtain ⟨t,ht⟩ := (X.test k _).mp e
    exact h.free c t ((r c).symm.trans ht.symm)
  intro b
  obtain ⟨u,rfl⟩ := (image (system A) k n).mkQ_surjective b
  obtain ⟨c,t,e⟩ := h.spans (X.map u.val) ((X.closed_iff u.val).mp u.prop.2)
  refine ⟨c,?_⟩
  change L c = B u
  rw [eq,eq_comm,←sub_eq_zero,←map_sub]
  refine (X.test k _).mpr ⟨t,?_⟩
  change P.d t = X.map (u.val - (c • v).val)
  rw [X.map.map_sub,r,e,add_sub_cancel_left]

include X h in
theorem rank : Module.finrank ℂ (Horizontal (system A) (n+q) n) = 1 := by
  obtain ⟨e⟩ := X.line h
  rw [←e.finrank_eq,Module.finrank_self]

end Model
end SharpPeriods.PureCoordinates
