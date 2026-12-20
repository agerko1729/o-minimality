module

public import PeriodPuncturePeriods.Slit

@[expose] public section

/-!
# Separating poles by an open strip free of poles
-/

noncomputable section

namespace SharpPeriods.PuncturePeriods

open Set Function unitInterval PathCocycles MarkedLine
open scoped Topology
set_option autoImplicit false

variable {n : ℕ} {a : Fin n → ℂ} {G : Type} [AddCommGroup G]


theorem separate {x y : ℂ} (p : x≠y) : ∃ f : Coord,f x<f y := by
  have h (f : Coord) (e : f x≠f y) : ∃ g : Coord,g x<g y := by
    rcases lt_or_gt_of_ne e with b | b
    · exact ⟨f,b⟩
    exact ⟨-f,neg_lt_neg b⟩
  by_cases a : x.re=y.re
  · exact h Complex.imCLM (fun b => p (Complex.ext a b))
  exact h Complex.reCLM a

theorem gap (a : Fin n → ℂ) {x y : ℂ} (p : x≠y) :
    ∃ (f : Coord) (l r : ℝ),f x<l ∧ l<r ∧ r<f y ∧ ∀ i,¬ (l<f (a i) ∧ f (a i)<r) := by
  classical
  obtain ⟨f,h⟩ := separate p
  have b := finite_range (fun i => f (a i))
  obtain ⟨z,hz,ha⟩ := (Ioo_infinite h).exists_notMem_finset b.toFinset
  have s : Ioo (f x) (f y) ∩ (range fun i => f (a i))ᶜ ∈ 𝓝 z :=
    (isOpen_Ioo.inter b.isClosed.isOpen_compl).mem_nhds ⟨hz,by simpa using ha⟩
  obtain ⟨v,w,⟨hv,hw⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp s
  obtain ⟨l,hl,hz'⟩ := exists_between hv
  obtain ⟨r,hz'',hr⟩ := exists_between hw
  exact ⟨f,l,r,(hs ⟨hl,hz'.trans hw⟩).1.1,hz'.trans hz'',(hs ⟨hv.trans hz'',hr⟩).1.2,
    fun i hi => (hs ⟨hl.trans hi.1,hi.2.trans hr⟩).2 (mem_range_self i)⟩

def Split (D U V : Set ℂ) (a : Fin n → ℂ) (i j : Fin n) :=
  D=U∪V ∧ IsOpen U ∧ IsOpen V ∧ Convex ℝ U ∧ Convex ℝ V ∧ U∩V⊆domain a ∧ a i∉V ∧ a j∉U

theorem split {D : Set ℂ} (p : IsOpen D) (q : Convex ℝ D) {i j : Fin n} (e : a i≠a j) :
    ∃ U V,Split D U V a i j := by
  obtain ⟨f,l,r,x,b,y,z⟩ := gap a e
  let U := D∩{w | f w<r}
  let V := D∩{w | l<f w}
  refine ⟨U,V,?_,p.inter (isOpen_lt f.continuous continuous_const),
    p.inter (isOpen_lt continuous_const f.continuous),
    q.inter (convex_halfSpace_lt f.toLinearMap.isLinear r),q.inter (convex_halfSpace_gt f.toLinearMap.isLinear l),
    ?_,fun h => x.not_gt h.2,fun h => y.not_gt h.2⟩
  · ext w
    refine ⟨fun hw => ?_,fun a => a.elim And.left And.left⟩
    rcases lt_or_ge (f w) r with h | h
    · exact .inl ⟨hw,h⟩
    exact .inr ⟨hw,b.trans_le h⟩
  rintro _ ⟨u,v⟩ k rfl
  exact z k ⟨v.2,u.2⟩


end SharpPeriods.PuncturePeriods
