module

public import PeriodDeligneProportional
public import PeriodDeligneRelativeCup

@[expose] public section

/-! # Polarizations given by contraction of the relative cup product -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCupLine
open CategoryTheory DeligneGeometry DeligneLayers DeligneRelativeCup RationalHodge
open Cycles.Transport (pair singular)
variable {X Y:TopCat.{0}} {U:Set X} {T:Set Y} {k:ℕ}

variable {L:Set (V U 1)} {K:Set (V T 1)} {A B:Submodule ℂ (V U 1)} {C D:Submodule ℂ (V T 1)}
    {F:ℤ→Submodule ℂ (V U 1)} {G:ℤ→Submodule ℂ (V T 1)}
    (P:Layer L A B F k) (Q:Layer K C D G k)
def Contracted := ∃w:Module.Dual ℂ (V U 2),∀ x y:B, ∀v:V U 2,
  Lifts x.val y.val v → P.H.B (projection A B x) (projection A B y)=w v
variable (e:V U 1≃ₗ[ℂ]V T 1) (t:V U 2≃ₗ[ℂ]V T 2) (u:Agrees e A C) (v:Agrees e B D)
theorem compatible [FiniteDimensional ℂ (V U 2)] (n:Module.finrank ℂ (V U 2)≤1)
    (s:Contracted P) (r:Contracted Q) (h:Joint e t) :
    DeligneMinimal.Proportional P.H.B Q.H.B (RationalHodge.map e u v) := by
  obtain ⟨a,ha⟩ := s
  obtain ⟨b,hb⟩ := r
  choose z hz using (low A B).mkQ_surjective
  choose f hf hf' using fun i j:grade A B => h (z i).val (z j).val
  apply DeligneProportional.factors P.H Q.H _ n f a (b.comp t.toLinearMap)
  · intro i j
    have p := ha _ _ _ (hf i j)
    simpa only [projection,hz] using p
  intro i j
  let g := RationalHodge.restrict e v
  have q (w:grade A B) : projection C D (g (z w))=RationalHodge.map e u v w :=
    (map_eq e u v _).symm.trans (congrArg _ (hz w))
  rw [←q,←q]
  exact hb _ _ _ (hf' i j)

theorem push (m:∀p,Agrees e (F p) (G p)) (z:Agrees e L K)
    (s:Contracted P) (h:∀x y w,Lifts (e x) (e y) (t w) → Lifts x y w) :
    Contracted (P.push e u v m z) := by
  obtain ⟨a,ha⟩ := s
  refine ⟨a.comp t.symm.toLinearMap,?_⟩
  intro x y w r
  obtain ⟨x,rfl⟩ := (RationalHodge.restrict e v).surjective x
  obtain ⟨y,rfl⟩ := (RationalHodge.restrict e v).surjective y
  obtain ⟨w,rfl⟩ := t.surjective w
  change (P.push e u v m z).H.B (RationalHodge.map e u v (projection A B x)) (RationalHodge.map e u v (projection A B y))=a (t.symm (t w))
  rw [t.symm_apply_apply,P.push_eq]
  exact ha x y w (h _ _ _ r)

end SharpPeriods.DeligneCupLine


end

/-! ## Weight-one contraction descends from an absolute polarization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCupLine
open CategoryTheory DeligneGeometry DeligneLayers DeligneRelativeCup RationalHodge
open Cycles.Transport (pair singular)
variable {X Y:TopCat.{0}} {U:Set X} {T:Set Y} {k:ℕ}

abbrev MixedAt (U:Set X) := Mixed (RelativeBetti.lattice (pair U) 1)
abbrev One (M:MixedAt U) := Layer (RelativeBetti.lattice (pair U) 1) (M.W 0) (M.W 1) M.F 1
def Polar (M:MixedAt U) := ∃C:One M,Contracted C
def Absolute (N:MixedAt (∅:Set X)) := ∃ (C:PureDegeneration.Polarized N.full 1 N.F)
    (w:Module.Dual ℂ (PureCup.V X 2)),∀x y,C.H.B x y=w (PureCup.cup X x y)
theorem inherits (M:MixedAt U) (N:MixedAt (∅:Set X)) (e:DeligneEffective.Effective M)
    (p:M.Maps N (strip U 1)) (d:M.W 0=(strip U 1).ker) (q:Absolute N) : Polar M := by
  obtain ⟨C,w,hw⟩ := q
  have a : M.prev 1=(strip U 1).ker := d
  obtain ⟨B,t,_,b⟩ := DeligneGradedPolarization.inherits M C (strip U 1) a.le (inf_le_right.trans a.ge) p.rational
    (fun n => inf_le_left.trans (p.hodge n))
  let D : One M := layer B (vanishes M e 1)
  refine ⟨D,(t:ℂ) • w.comp (strip U 2),fun x y v hv => ?_⟩
  change B.H.B (M.pr 1 x) (M.pr 1 y)=(t:ℂ)*w (strip U 2 v)
  erw [b,hw,hv.reads,nsmul_eq_mul]
variable (g:pair T≅pair U)
abbrev pull (n:ℕ) := (DeligneStrata.induced g n).dualMap
theorem back {x y:V U 1} {w:V U 2} (r:Lifts (pull g 1 x) (pull g 1 y) (pull g 2 w)) : Lifts x y w := by
  have t := r.natural g.inv
  change Lifts ((pull g 1).symm (pull g 1 x)) ((pull g 1).symm (pull g 1 y)) ((pull g 2).symm (pull g 2 w)) at t
  rwa [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply] at t

theorem identifies (M:MixedAt U) (N:MixedAt T) (t:M.Maps N (pull g 1).toLinearMap) (p:Polar M) : Polar N := by
  obtain ⟨C,r⟩ := p
  let f := pull g 1
  have a (i) := DeligneTransport.reflects f.toLinearMap f.injective t i
  have u (i) : Agrees f (M.W i) (N.W i) := fun x => SetLike.ext_iff.mp (a i).1 x
  have v (i) : Agrees f (M.F i) (N.F i) := fun x => SetLike.ext_iff.mp (a i).2 x
  let z := DeligneStrata.agrees g 1
  exact ⟨C.push f (u 0) (u 1) v z,push C f (pull g 2) _ _ _ _ r (fun _ _ _ => back g)⟩

end SharpPeriods.DeligneCupLine


end

/-! ## An invariant line in the upper grade of relative degree one -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCupLine
open CategoryTheory DeligneGeometry DeligneLayers DeligneRelativeCup RationalHodge
open Cycles.Transport (pair singular)
variable {X Y:TopCat.{0}} {U:Set X} {T:Set Y} {k:ℕ}

open AlgebraicGeometry
open DeligneStrata (Structure Variation)
open DeligneSystems (act At)
open scoped Schemes
variable {S:Schemes.Space} [Smooth S.hom] (P:GeometricPeriods.Pair S)
abbrev one := {P with degree:=1}
def Upper (M:Structure (one P)) :=
  ∀x,Polar (U:=marks P x) (M x) ∧ Module.finrank ℂ (V (marks P x) 2)≤1

def Line {M:Structure (one P)} (h:Variation M) (j:Fin 2) :=
  ∃C:∀x,At M 0 2 x j,∀x y (γ:Path x y),
    DeligneMinimal.Proportional (C x).H.B (C y).H.B (act h γ j)
variable {M:Structure (one P)} (h:Variation M)
theorem line (s:Upper P M) : Line P h 1 := by
  choose C hC using fun x => (s x).1
  refine ⟨C,fun x y γ => ?_⟩
  have : FiniteDimensional ℂ (V (marks P x) 2) := MixedFlags.finite {P with degree:=2} x
  exact compatible (C x) (C y) (path P γ 1) (path P γ 2)
    (DeligneSystems.moves (d:=0) h γ (1:Fin 3)) (DeligneSystems.moves (d:=0) h γ (2:Fin 3))
    (s x).2 (hC x) (hC y) (DeligneRelativeCup.transport P γ)

theorem realize (a:Line P h 0) (b:Line P h 1) : DeligneSystems.Realized M 0 2 := by
  have s (j:Fin 2) : Line P h j := by
    fin_cases j
    · exact a
    exact b
  choose C t using s
  exact DeligneProportional.realizes h (fun x j => C j x) (DeligneSystems.all _ h) t

structure Claims : Prop where
  inherits : ∀{X:TopCat.{0}} {U:Set X} (M:MixedAt U) (N:MixedAt (∅:Set X)),
    DeligneEffective.Effective M → M.Maps N (strip U 1) → M.W 0=(strip U 1).ker → Absolute N → Polar M
  travel : ∀{S:Schemes.Space} [Smooth S.hom] (P:GeometricPeriods.Pair S)
    {M:Structure (one P)} (h:Variation M),Upper P M →
      Line P h 1 ∧ (Line P h 0 → DeligneSystems.Realized M 0 2)
theorem verified : Claims where
  inherits := @inherits
  travel P _ h t := ⟨line P h t,fun a => realize P h a (line P h t)⟩

end SharpPeriods.DeligneCupLine
