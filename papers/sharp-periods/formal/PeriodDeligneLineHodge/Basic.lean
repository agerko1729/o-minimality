module

public import PeriodDeligneTate
public import PeriodDeligneLineBase
public import PeriodDeligneLineLog
public import PeriodMarkedLine.Theorem
public import PeriodPureDegeneration.Polarization

@[expose] public section

/-! # Mixed Hodge structure on the ordinary Betti cohomology of a marked line -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineHodge
open DeligneKummer MarkedLine DeligneTate
variable {n m : ℕ} {a : Fin n → ℂ} {b : Fin (m+1) → ℂ} (h : Distinct a b)

abbrev poles : Poles ℂ n := ⟨a,fun _ _ e => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (h.poles.ne e))⟩
abbrev marks : Marks (poles h) m :=
  ⟨b,fun _ _ e => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (h.marks.ne e)),
    fun i j => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (h.avoids j i))⟩

def W₀ := Submodule.span ℂ (range (eta h))
def F₁ := Submodule.span ℂ (range (omega h))
abbrev L (a : Fin n → ℂ) (b : Fin (m+1) → ℂ) := RelativeBetti.lattice (pair a b) 1

theorem splitting : IsCompl (W₀ h) (F₁ h) := by
  have l : range (eta h)=(basis h) '' range Sum.inl := by rw [← range_comp];congr 1;funext j;exact (basis_apply h (.inl j)).symm
  have r : range (omega h)=(basis h) '' range Sum.inr := by rw [← range_comp];congr 1;funext j;exact (basis_apply h (.inr j)).symm
  unfold W₀ F₁;rw [l,r]
  constructor
  · apply (basis h).linearIndependent.disjoint_span_image
    exact Set.disjoint_left.mpr (by rintro _ ⟨i,rfl⟩ ⟨j,hj⟩;cases hj)
  apply codisjoint_iff.mpr
  rw [← Submodule.span_union,← image_union,
    show range (Sum.inl : Fin m → Index n m) ∪ range Sum.inr=univ by
      ext x;cases x <;> simp,image_univ,(basis h).span_eq]

theorem integral (j : Fin m) : eta h j∈L a b := (cuts h).dual_integral (.inl j)

theorem rational : RationalHodge.Rational (L a b) (W₀ h) := by
  apply generated
  rintro _ ⟨j,rfl⟩
  exact integral h j

include h in
theorem full : Hodge.Full (L a b) := DeligneLineBetti.full (marks h) 1

theorem tate : Tate (weight (W₀ h)) (flag (F₁ h)) (L a b) :=
  extension _ _ (full h) (rational h) (splitting h)

def mixed : DeligneGeometry.Mixed (L a b) := (tate h).mixed
theorem graded : DeligneTate.graded (mixed h) := ⟨(tate h).even,(tate h).grade⟩

theorem polarized (k : ℕ) :
    Nonempty (PureDegeneration.Polarized ((mixed h).gr_full (2*(k:ℤ))) (2*k)
      ((mixed h).grF (2*(k:ℤ)))) :=
  PureDegeneration.diagonal_polarized _ _ k ((graded h).2 k)

end SharpPeriods.DeligneLineHodge


end

/-! ## Weight zero as the annihilator of absolute loops -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineHodge
open DeligneKummer MarkedLine DeligneTate
variable {n m : ℕ} {a : Fin n → ℂ} {b : Fin (m+1) → ℂ} (h : Distinct a b)

open PathCocycles (Arc)
abbrev cycle (p : Arc (Line a)) (hp : p 1=p 0) := PathHomology.path (pair a b) ℂ p (Or.inl hp)

theorem kills (x : V a b) (hx : x∈W₀ h) (p : Arc (Line a)) (hp : p 1=p 0) :
    x (cycle (b:=b) p hp)=0 := by
  let f : V a b →ₗ[ℂ] ℂ := LinearMap.applyₗ (cycle (b:=b) p hp)
  have e : W₀ h≤f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change eta h i (PathHomology.path _ _ p _)=0
    refine (eta_value h i p (Or.inl hp)).trans ?_
    rw [delta,hp,sub_self]
  exact e hx

theorem circles (s : Cuts h) (x : V a b) :
    x∈W₀ h ↔ ∀i,x (s.cycle ℂ (.inr i))=0 := by
  constructor
  · exact fun g i => kills h x g _ (s.radius i).returns
  intro e
  have v : x=∑j,x (s.cycle ℂ (.inl j)) • eta h j := by
    apply s.betti.ext
    intro i
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    rw [s.betti_apply]
    rcases i with j|i
    · simp [s.eta_ray,mul_ite]
    simp only [e,s.eta_loop,smul_zero,Finset.sum_const_zero]
  rw [v]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))

theorem loops (x : V a b) :
    x∈W₀ h ↔ ∀p : Arc (Line a), ∀hp:p 1=p 0,x (cycle (b:=b) p hp)=0 :=
  ⟨kills h x,fun g => (circles h (cuts h) x).mpr (fun i => g _ ((cuts h).radius i).returns)⟩

end SharpPeriods.DeligneLineHodge


end

/-! ## The weight and Hodge steps by relative algebraic integration -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineHodge
open DeligneKummer DeligneLine DeligneLineBetti
variable {n m : ℕ} {P : Poles ℂ n} (M : Marks P m) (A : (D M).Presentation)

def integrate : Q P m →ₗ[ℂ] H M 1 := (perfect M A 1).toLinearMap.comp (classOf M)

def marked : Marks.Ring ℂ m →ₗ[ℂ] H M 1 :=
  (integrate M A).comp (LinearMap.inr ℂ P.Ring (Marks.Ring ℂ m))

def differential : DeRham.Omega ℂ P.Ring 1 →ₗ[ℂ] H M 1 :=
  ((integrate M A).comp (LinearMap.inl ℂ P.Ring (Marks.Ring ℂ m))).comp
    ((contract ℂ P.Ring P.dx).restrictScalars ℂ)

theorem differential_line (v : P.Ring) : differential M A (line ℂ P.Ring P.t v)=
    perfect M A 1 (classOf M (v,0)) := by
  change integrate M A (contract ℂ P.Ring P.dx (line ℂ P.Ring P.t v),0) = _
  rw [contract_line];rfl

theorem differential_log (i : Fin n) :
    differential M A (dlog ℂ P.Ring (P.unit i).unit)=MarkedLine.omega (distinct M) i := by
  rw [DeligneLineLog.log_unit,differential_line,DeligneLinePeriods.pole]

theorem weight_eq : W₀ (distinct M)=(marked M A).range := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨indicator ℂ j,DeligneLinePeriods.mark M A j⟩
  rintro _ ⟨y,rfl⟩
  change perfect M A 1 (classOf M (0,y))∈_
  rw [endpoint]
  change comparison M A (edgeCoord y)∈W₀ (distinct M)
  rw [DeligneLinePeriods.expands]
  apply Submodule.sum_mem
  rintro (j|i) _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))
  rw [show edgeCoord (n:=n) y (.inr i)=0 from rfl,zero_smul]
  exact Submodule.zero_mem _

theorem hodge_eq : F₁ (distinct M)=(DeligneLineLog.logs P).map (differential M A) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,DeligneLineLog.every P _,differential_log M A i⟩
  rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
  rw [← (Pi.basisFun ℂ (Fin n)).sum_repr v,map_sum,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul,map_smul,Pi.basisFun_apply,DeligneLineLog.basic,differential_log]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

theorem intrinsic : F₁ (distinct M)=
    Submodule.span ℂ (range (differential M A ∘ dlog ℂ P.Ring)) := by
  rw [hodge_eq M A,DeligneLineLog.intrinsic,Submodule.map_span,range_comp]

theorem simple (v : H M 1) : v∈F₁ (distinct M) ↔ ∃z, DeligneLineLog.logarithmic P z ∧
    perfect M A 1 (classOf M (z,0))=v := by
  rw [hodge_eq M A]
  constructor
  · rintro ⟨w,hw,e⟩
    use contract ℂ P.Ring P.dx w
    exact ⟨(DeligneLineLog.simple _ _).mp hw,e⟩
  rintro ⟨w,hw,e⟩
  refine ⟨line ℂ P.Ring P.t w,?_,(differential_line M A w).trans e⟩
  apply (DeligneLineLog.simple _ _).mpr
  rw [contract_line];exact hw

end SharpPeriods.DeligneLineHodge
