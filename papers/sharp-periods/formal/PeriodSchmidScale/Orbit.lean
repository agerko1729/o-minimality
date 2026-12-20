module

public import PeriodSchmidScale.Closure

@[expose] public section

/-!
# The limiting pure Hodge decomposition carries the conjugated gradings
-/

noncomputable section

namespace SharpPeriods.SchmidScale

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}
open SchmidSplit (Grade Pieces)
open NormedSpace (exp)
open Filter
open scoped Topology
variable (d : Fin r → ℤ) (t : ℝ) (N Q : Mat r)


variable {n : ℕ}
abbrev Flag (r : ℕ) := ℤ → Submodule ℂ (Vec r)
open SchmidOrbit (Keeps)

theorem keeps_grade (X : Flag r) (Z : Mat r) (h : SchmidOrbit.Lowers (degree d) Z)
    (u : IsNilpotent Z) : Keeps (SchmidOrbit.grade (degree d) Z) (fun p => lift d Z (X p)) 0 := by
  rintro p v ⟨x,hx,rfl⟩
  rw [add_zero]
  refine ⟨degree d *ᵥ x,stable d _ hx,?_⟩
  change exp Z *ᵥ (degree d *ᵥ x)=SchmidOrbit.grade (degree d) Z *ᵥ (exp Z *ᵥ x)
  rw [mulVec_mulVec,mulVec_mulVec,SchmidOrbit.conjugate h u]

theorem keeps_generator (X : Flag r) (Z : Mat r) (s : ℤ) (a : drops d N) (h : Keeps N X s)
    (q : Commute (initial d N) Z) : Keeps (initial d N) (fun p => lift d Z (X p)) s := by
  rintro p v ⟨x,hx,rfl⟩
  refine ⟨initial d N *ᵥ x,transverse d N a (h p) hx,?_⟩
  change exp Z *ᵥ (initial d N *ᵥ x)=initial d N *ᵥ (exp Z *ᵥ x)
  rw [mulVec_mulVec,mulVec_mulVec,q.exp_right.eq]

structure Limit (U : Pieces r n) (X Y : Flag r) : Prop where
  orbit : SchmidOrbit.Orbit U (dualForm d Q) (degree d) (initial d N)
  top : ∀ p,lift d (initial d N) (X p)=U.top p
  bottom : ∀ p,lift d (-initial d N) (Y p)=U.bottom p

structure Input (P : ℝ → Pieces r n) (X Y : Flag r) : Prop where
  lowering : drops d N
  nilp : IsNilpotent N
  adj : Adjoint Q N N
  down : Keeps N X (-1)
  up : Keeps N Y 1
  dims : ∀ p,rank (X p)+rank (Y p)=r
  first : ∀ p,∃ b,Approaches N b (fun t => (P t).top p) (X p)
  second : ∀ p,∃ b,Approaches (-N) b (fun t => (P t).bottom p) (Y p)

variable {d N Q} {P : ℝ → Pieces r n} {U : Pieces r n} {X Y : Flag r}

theorem Input.limit (h : Input d N Q P X Y) {l : Filter ℝ} [l.NeBot] (e : l≤atTop)
    (g : Projects (l := l) d P U) (f : Tendsto (fun t => form d t Q) l (𝓝 (dualForm d Q)))
    (v : (dualForm d Q * U.J).PosDef) (w : Adjoint (dualForm d Q) U.G U.G) : Limit d N Q U X Y := by
  let Z := initial d N
  have pair (p) : lift d Z (X p)=U.top p ∧ lift d (-Z) (Y p)=U.bottom p := by
    obtain ⟨b,hb⟩ := h.first p
    obtain ⟨c,hc⟩ := h.second p
    have s := within d N P U e g h.lowering _ _ hb
    have t := within d (-N) P U e g (drops_neg d N h.lowering) _ _ hc
    rw [initial_neg] at t
    exact equal_flags d U Z p _ _ s t (h.dims p)
  have x := funext fun p => (pair p).1
  have y := funext fun p => (pair p).2
  have j := bracket_initial d N
  have k := nilpotent d N h.lowering h.nilp
  refine ⟨⟨v,w,skew_degree d Q,adjoint_initial d N Q e h.lowering h.adj f,j,k,?_,?_,?_,?_⟩,
    fun p => (pair p).1,fun p => (pair p).2⟩
  · rw [← x];exact keeps_grade d X Z j k
  · rw [← y];exact keeps_grade d Y (-Z) j.neg k.neg
  · rw [← x];exact keeps_generator d N X Z _ h.lowering h.down (Commute.refl _)
  · rw [← y];exact keeps_generator d N Y (-Z) _ h.lowering h.up (Commute.refl _).neg_right


end SharpPeriods.SchmidScale
