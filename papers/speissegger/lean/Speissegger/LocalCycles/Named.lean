module

public import Speissegger.LocalCycles.Fixed

@[expose] public section

/-! # Definability with a connected gate and arbitrary allowed set -/

noncomputable section
open Set DulacOmin DulacOmin.Returns
namespace Speissegger.LocalCycles
open Question
open FamilyQuestion (fibre)

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {W R : Set (A × Plane)}

theorem section_named (h : Cycles.Global V) (hw : Definable sourceAtoms W) (hr : Definable sourceAtoms R)
    (hc : ∀ a, IsPreconnected (fibre W a)) :
    Definable sourceAtoms
      {w : A × ℝ × ℝ | atSection (fun z => V (w.1,z)) (fibre W w.1) (fibre R w.1) w.2.1 w.2.2} := by
  have hh : Definable sourceAtoms (returns V W (R \ W)) :=
    returns_definable_of_marks ((h.access .full .full).marks hw (hr.inter hw.compl)
      (fun _ _ => ⟨mem_univ _,mem_univ _⟩) (fun _ _ => subset_univ _) (fun a _ => hc a)
      (fun _ _ => Set.disjoint_left.mpr fun _ hz => hz.2))
  let p := DefMap.var (T := sourceAtoms) (X := ((A × ℝ × ℝ) × Plane) × Plane)
  let a := p.fst.fst.fst
  let x := p.fst.snd
  let y := p.snd
  have hm := (a.pair (x.pair y)).test hh
  have hx := (a.pair x).test hr
  have hy := (a.pair y).test hr
  have hu := Frechet.def_eq x.fst p.fst.fst.snd.fst
  have hv := Frechet.def_eq y.fst p.fst.fst.snd.snd
  convert (hm.inter (hx.inter (hy.inter (hu.inter hv)))).ex.ex using 1
  apply Set.ext
  rintro ⟨c,u,v⟩
  constructor
  · rintro ⟨x,hx,y,hy,hu,hv,h₀,h₁,ht⟩
    exact ⟨x,y,⟨hx,hy,ht⟩,h₀,h₁,hu,hv⟩
  rintro ⟨x,y,⟨hx,hy,ht⟩,h₀,h₁,hu,hv⟩
  exact ⟨x,hx,y,hy,hu,hv,h₀,h₁,ht⟩

theorem polynomial_global (k : ℕ) : Cycles.Global (CycleQuestion.plane k) := by
  have hp := CycleQuestion.polynomial_family k
  have hv := CycleQuestion.polynomial_map k
  refine ⟨hp.analytic,hv,?_⟩
  intro Q _ _ _ p D hq hd i
  have hf : PolynomialFamily k (Recovery.liftField p (CycleQuestion.plane k)) := fun a => hp (p a)
  let x := DefMap.var (T := sourceAtoms) (X := Q × Plane)
  have hm : DefMap sourceAtoms univ (Recovery.liftField p (CycleQuestion.plane k)) :=
    ((x.fst.map hq).pair x.snd).map hv
  have hs : SquarePassage sourceAtoms := squarePassage source_tests source_supply
  cases i
  · exact hs.monoY hf hm hd
  exact hs.monoX hf hm hd

end Speissegger.LocalCycles
