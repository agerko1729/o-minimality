module

public import PeriodMarkedMotion.Class
public import PeriodMarkedMotion.Product
public import PeriodRelativeBettiMonodromy.Endpoint

@[expose] public section

/-!
# Logarithmic lifts over the parameter interval
-/

noncomputable section

namespace SharpPeriods.MarkedMotion

open Set Function CategoryTheory Filter MarkedLine RelativeBetti
open scoped Topology
set_option autoImplicit false

variable {S : Type} [TopologicalSpace S] {n m : ℕ}

namespace Family
variable (F : Family S n m)
open PathCocycles (Arc dlog Logs)
open RelativeBetti.Monodromy (entry)
open unitInterval
variable {x y : S} (γ : Path x y)
abbrev interval := F.bundle.pull γ
def clock : C((F.interval γ).right,I) := ⟨fun z => z.val.1,continuous_fst.comp continuous_subtype_val⟩

def total : Total F (F.interval γ) where
  base := γ.toContinuousMap.comp (F.clock γ)
  coord := ⟨fun z => z.val.2,continuous_snd.comp continuous_subtype_val⟩
  inside z := z.2
  boundary p := p.2

theorem includes (s : I) {z : S} (h : γ s=z) :
    (F.total γ).Includes (entry F.space γ s h) := ⟨fun _ => h,fun _ => rfl⟩

abbrev along (s : I) {z : S} (h : γ s=z) : F.V x ≃ₗ[ℂ] F.V z :=
  RationalHodge.along F.space 1 F.stable γ s h
abbrev move := F.along γ 1 γ.target

theorem route (s : I) {z : S} (h : γ s=z) (v : Cohomology (F.interval γ) 1) :
    F.along γ s h (pull 1 (entry F.space γ 0 γ.source) v)=pull 1 (entry F.space γ s h) v :=
  Monodromy.pathwise F.space 1 F.stable γ s h v

theorem constant (s : I) {z : S} (h : γ s=z) (j : Fin m) :
    F.along γ s h (eta (F.distinct x) j)=eta (F.distinct z) j := by
  have p := F.route γ s h ((F.total γ).eta j)
  have a := (F.total γ).constant_pull _ (F.includes γ 0 γ.source) j
  have b := (F.total γ).constant_pull _ (F.includes γ s h) j
  exact (congrArg (F.along γ s h) a.symm).trans (p.trans b)

def difference (i : Fin n) (j : Fin (m+1)) : C(S,ℂ) :=
  ⟨fun z => F.b z j - F.a z i,(F.marks j).sub (F.poles i)⟩

theorem difference_ne (i : Fin n) (j : Fin (m+1)) (z : S) : F.difference i j z≠0 :=
  sub_ne_zero.mpr ((F.distinct z).avoids j i)

def ratio (i : Fin n) (j : Fin m) : C(S,ℂ) :=
  ⟨fun z => F.difference i j.succ z/F.difference i 0 z,
    (F.difference i j.succ).continuous.div (F.difference i 0).continuous (F.difference_ne i 0)⟩

theorem ratio_ne (i : Fin n) (j : Fin m) (z : S) : F.ratio i j z≠0 :=
  div_ne_zero (F.difference_ne _ _ _) (F.difference_ne _ _ _)

def logs (i : Fin n) (j : Fin (m+1)) : Arc ℂ :=
  (PathCocycles.arc_logs ((F.difference i j).comp γ.toContinuousMap) (fun _ => F.difference_ne _ _ _)).choose

theorem exp (i : Fin n) (j : Fin (m+1)) :
    Logs ((F.difference i j).comp γ.toContinuousMap) (F.logs γ i j) :=
  (PathCocycles.arc_logs _ (fun _ => F.difference_ne _ _ _)).choose_spec

def lift (i : Fin n) : (F.total γ).Lift i :=
  ⟨fun j => (F.logs γ i j).comp (F.clock γ),fun j z => F.exp γ i j (F.clock γ z)⟩

end Family


end SharpPeriods.MarkedMotion
