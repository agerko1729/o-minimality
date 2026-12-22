module

public import Speissegger.SphereCycles.Orbits
public import Speissegger.Cycles
public import Speissegger.Recovery.Poincare

@[expose] public section

/-!
# A common analytic planar family in all spherical charts

The cutoff in the parameter and reflection normal does not affect
the phase fibre. For positively homogeneous fields one normalizes
the parameters and restores the original physical speed.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.SphereCycles
open Sphere

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space} {B : Set A}

abbrev field (V : A × Space → Space) (a : A) := fun z => V (a,z)

structure System (V : A × Space → Space) (B : Set A) : Prop where
  base : Definable sourceAtoms B
  tangent : ∀ a ∈ B, Tangent (field V a)
  charts : Cycles.Global (projected B V)

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem System.eq {a : A} {n : Space} (ha : a ∈ B) (hn : n ∈ globe) :
    Frechet.field (projected B V) (a,n) = chartField n (field V a) := projected_eq ha hn

theorem System.regular (h : System V B) {a : A} (ha : a ∈ B) (n : Space) (hn : n ∈ globe) :
    LocallyLipschitz (chartField n (field V a)) := by
  rw [← System.eq ha hn]
  exact (h.charts.regular _).locallyLipschitz

theorem intrinsic_system (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : Intrinsic B V) (ht : ∀ a ∈ B, Tangent (field V a)) : System V B := by
  have he : projected B V = projected B (extend V) := by
    funext ⟨⟨a,n⟩,z⟩
    by_cases h : (a,n) ∈ B ×ˢ globe
    · have he : EqOn (field V a) (field (extend V) a) globe := fun _ hz => (extend_eq V a hz).symm
      exact congrFun ((projected_eq h.1 h.2).trans ((Sphere.Itinerary.chart_agree he h.2).trans
        (projected_eq h.1 h.2).symm)) z
    exact ((fixed_describes _ (moving V)).2 _ h z).trans ((fixed_describes _ (moving (extend V))).2 _ h z).symm
  refine ⟨hb,ht,?_⟩
  rw [he]
  exact ⟨projected_analytic ha.extended,projected_definable hB hb ha.extended,
    projected_passage (Analytic.compact_coverage (hB.prod globe_compact)) hB hb ha.extended⟩

theorem rescale {X : A × Plane → Plane} (h : Cycles.Global X)
    {f : A → ℝ} (hf : DefMap sourceAtoms univ f) (hp : ∀ a, 0 < f a) :
    Cycles.Global (fun w : A × Plane => f w.1 • X w) := by
  let Y := fun w : A × Plane => f w.1 • X w
  let q := DefMap.var (T := sourceAtoms) (X := A × Plane)
  refine ⟨fun a z hz => ?_,(q.fst.map hf).smul h.named,?_⟩
  · exact (show AnalyticAt ℝ (fun _ : Plane => f a) z from analyticAt_const).smul (h.analytic a z hz)
  intro Q _ _ _ p D hq hd i
  have he : Cone.mono (Recovery.liftField p X) D (Geometry.axis i) =
      Cone.mono (Recovery.liftField p Y) D (Geometry.axis i) := by
    ext ⟨m,x,y⟩
    let U := {z | (m,z) ∈ D ∧ Geometry.axis i (X (p m,z)) ≠ 0}
    have he : {z | (m,z) ∈ D ∧ Geometry.axis i (Y (p m,z)) ≠ 0} = U := by
      ext z
      simp only [U,Y,mem_ofPred_eq,map_smul,smul_eq_mul,mul_ne_zero_iff_left (hp _).ne']
    change Surface.Runs (fun z => X (p m,z)) U x y ↔
      Surface.Runs (fun z => Y (p m,z)) {z | (m,z) ∈ D ∧ Geometry.axis i (Y (p m,z)) ≠ 0} x y
    rw [he]
    exact Recovery.runs_speed_iff continuousOn_const (fun _ _ => hp (p m)) (fun _ _ => rfl)
  exact he ▸ h.mono hq hd i

theorem homogeneous_system (ha : AnalyticOnNhd ℝ V (univ ×ˢ globe))
    (ht : ∀ m, Tangent (field V m))
    (he : ∀ (m : A) (r : ℝ), 0 < r → ∀ z ∈ globe, V (r • m,z) = r • V (m,z)) :
    System V univ := by
  have e := homogeneous_embeds ha ht he
  have h := intrinsic_system e.compact e.known e.analytic e.tangent
  let p := DefMap.var (T := sourceAtoms) (X := A × Space)
  have hh := h.charts.pullback ((p.fst.map normalize_definable).pair p.snd)
  let f := fun a : A × Space => (Compactify.scale a.1)⁻¹
  have hf : DefMap sourceAtoms univ f := by
    have h' := Recovery.totalQuotient_definable (DefMap.const (1:ℝ)) ((p.fst.map normalize_definable).fst)
    exact h'.congr (fun _ _ => by simp [f,Sphere.normalize])
  have hp (a) : 0 < f a := inv_pos.mpr (Compactify.scale_pos _)
  refine ⟨.full,fun a _ => ht a,?_⟩
  convert rescale hh hf hp using 1
  funext ⟨⟨a,n⟩,z⟩
  change projected univ V ((a,n),z) = f (a,n) • projected (coeffDomain A) (normalized V) ((normalize a,n),z)
  by_cases hn : n ∈ globe
  · have hr := Compactify.scale_pos a
    have hs : speeds (field V a) (field (normalized V) (normalize a)) (Compactify.scale a) := he a _ hr
    have h₁ := congrFun (projected_eq (V := V) (mem_univ a) hn) z
    have h₂ := congrFun (projected_eq (V := normalized V) (normalize_mem a) hn) z
    rw [h₁,h₂]
    exact (hs.symm hr).chart hn z
  have h₁ : projected univ V ((a,n),z) = 0 :=
    (fixed_describes _ _).2 _ (fun hh => hn hh.2) z
  have h₂ : projected (coeffDomain A) (normalized V) ((normalize a,n),z) = 0 :=
    (fixed_describes _ _).2 _ (fun hh => hn hh.2) z
  rw [h₁,h₂,smul_zero]

theorem poincare_system (d : ℕ) : System (Poincare.field d) univ :=
  homogeneous_system (fun w _ => Poincare.analytic_field d w) Poincare.tangent
    (fun q r _ z _ => Poincare.field_scale q r z)

end Speissegger.SphereCycles
