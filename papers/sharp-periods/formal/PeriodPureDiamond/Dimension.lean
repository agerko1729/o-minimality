module

public import PeriodPureRank
public import PeriodPurePolar

@[expose] public section

/-! # Degeneration by cohomological dimensions and detection of holomorphic forms -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureDiamond
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration PureGraded

open PureForms
attribute [local instance] stepsAdd stepsModule AlgebraicBundleRelative.scalar
attribute [local instance] rowGroup rowModule kernelAdd kernelModule

open PureRank
variable {G:Diagram.Shape} (S:Rings ℂ G)

def Off := ∀(k n:ℕ), k≠1 → 2*n≠k → RowExact S k n
def Detect := ∀z:S.rel.Z,S.grade.part 1 z.val=z.val → z.val∈forms S 1 → S.rel.cls z=0 → z=0
def Double := 2*Module.finrank ℂ (F S 1 1) ≤ Module.finrank ℂ (S.H 1)

theorem exact_off (h:Off S) (k:ℕ) (p:ℤ) (hk:k≠1) (hp:2*p≠k) : Exact (filtration S) k p := by
  by_cases g:0≤p
  · obtain ⟨n,rfl⟩:=Int.eq_ofNat_of_zero_le g
    exact (row_exact S k n).mpr (h k n hk (by omega))
  exact fun _ _=>⟨0,Submodule.zero_mem _,show _ ∈ forms S (p+1) by rw [full S (by omega)];trivial⟩

theorem all_but_one (h:Off S) (d:Detect S) (k:ℕ) (p:ℤ) (e:k≠1 ∨ p>0) :
    LiftAt (filtration S) k p := by
  intro x hx
  by_cases h0:k=0
  · subst k
    by_cases t:p=0
    · subst p
      let z:S.rel.Z:=⟨S.rel.d x,S.rel.square _⟩
      have b:S.grade.part 1 z.val=z.val:= (S.grade.succ 0 x).symm.trans (congrArg _ hx.degree)
      have he:=d z b hx.next ((S.rel.exact _).mpr ⟨x,rfl⟩)
      exact ⟨⟨x,congrArg Subtype.val he⟩,hx.degree,by rw [sub_self];exact Submodule.zero_mem _⟩
    exact lift_exact _ hx (exact_off S h _ _ (by omega) (by omega))
  by_cases hi:k=1 ∨ 2*p=k
  · exact lift_out _ hx ⟨k+2,fun _ hv=>vanishes S _ (by omega) hv⟩
      (fun j hj=>exact_off S h _ _ (by omega) (by omega))
  exact lift_exact _ hx (exact_off S h _ _ (by omega) (by omega))

theorem injective' {C:System} {P:Grade C} (A:Filtration P) (e:A.on 1 2=⊥)
    (d:∀z:C.Z,P.part 1 z.val=z.val → z.val∈A.sub 1 → C.cls z=0 → z=0) :
    Injective (leading A 1 1) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  change (next A 1 1).mkQ (cls A 1 1 x) = 0 at hx
  rw [←LinearMap.mem_ker,Submodule.ker_mkQ] at hx
  change (cls A 1 1 x).val∈A.on 1 2 at hx
  rw [e] at hx
  have t : C.cls x.val=0 :=
    (cls_eq A 1 1 x).symm.trans (congrArg Subtype.val (show (cls A 1 1 x).val=0 from hx))
  exact Subtype.ext (d x.val x.prop.1 x.prop.2 t)

theorem injective (d:Detect S) : Injective (leading (filtration S) 1 1) :=
  injective' (filtration S) (separated S 1 (p:=2) (by omega)) d

theorem iso' {C:System} {P:Grade C} (A:Filtration P) (h:LiftAt A 1 1)
    (g:Injective (leading A 1 1)) : Nonempty (Piece A 1 1 ≃ₗ[ℂ] Page A 1 1) := by
  let a:=leading A 1 1
  let b:=edge A 1 1
  have ha:a.ker=⊥:=LinearMap.ker_eq_bot.mpr g
  have hb:b.ker=⊥:=bot_unique ((factors A 1 1).trans_eq ha)
  exact ⟨identify a b (all_leading A 1 1) ((lifting ..).mp h) (ha.trans hb.symm)⟩

theorem forms_rank (h:Off S) (d:Detect S) [FiniteDimensional ℂ (S.H 1)] :
    Module.finrank ℂ (F S 1 1) = horizontal S 1 1 := by
  obtain ⟨c⟩:=iso' (filtration S) (all_but_one S h d 1 1 (by omega)) (injective S d)
  have e:=dimension (filtration S) 1 1
  change Module.finrank ℂ (F S 1 1) = _ + Module.finrank ℂ (F S 1 2) at e
  rw [separated S 1 (p:=2) (by omega),finrank_bot,add_zero] at e
  exact e.trans (c.finrank_eq.trans (pageIso S 1 1).finrank_eq)

theorem strict (h:Off S) (d:Detect S) (a:Double S)
    (f:∀n,FiniteDimensional ℂ (Horizontal S 1 n)) (b:horizontal S 1 0 ≤ horizontal S 1 1) :
    (filtration S).Strict ∧ Module.finrank ℂ (S.H 1) = 2*Module.finrank ℂ (F S 1 1) := by
  have:=rows S 1 f
  have c:hodgeSum S 1≤2*Module.finrank ℂ (F S 1 1):=by
    rw [forms_rank S h d]
    simp only [hodgeSum,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add]
    omega
  refine ⟨(strict_iff S).mpr (fun k p=>?_),((estimate S 1 f).trans c).antisymm a⟩
  by_cases e:k=1
  · subst k;exact degree S 1 f (c.trans a) p
  exact all_but_one S h d k p (Or.inl e)

end SharpPeriods.PureDiamond
