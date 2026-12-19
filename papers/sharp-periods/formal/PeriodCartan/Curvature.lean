module

public import PeriodCartan.Diagram
public import PeriodCartan.Separated

@[expose] public section

/-!
# Connection and curvature from the base-degree filtration
-/

namespace SharpPeriods.Cartan

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Projection by base degree on a finite diagram
-/

section Project

variable {H J : Type*} {I R : J → Type*} [∀ j, CommRing (R j)]

abbrev total (H : Type*) (I : J → Type*) := fun j => H⊕I j

def combine {A B : J → Type*} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    (f : ∀ j, A j →+ B j) : (∀ j, A j) →+ (∀ j, B j) where
  toFun x j := f j (x j)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

def base : Cochains (total H I) R →+ Cochains I R :=
  combine fun _ => vertical.toAddMonoidHom

def one (i : H) : Cochains (total H I) R →+ Cochains I R :=
  combine fun _ => (first i).toAddMonoidHom

def two (i j : H) : Cochains (total H I) R →+ Cochains I R :=
  combine fun _ => (second i j).toAddMonoidHom

def up : Cochains I R →+ Cochains (total H I) R :=
  combine fun _ => embed.toAddMonoidHom

theorem base_up (x : Cochains I R) : base (up (H := H) x) = x := funext fun _ => vertical_embed _

theorem one_up (i : H) (x : Cochains I R) : one i (up x) = 0 := funext fun k => first_embed i (x k)

theorem two_up (i j : H) (x : Cochains I R) : two i j (up x) = 0 := funext fun k => second_embed i j (x k)

theorem Alternates.base {x : Cochains (total H I) R} (h : Alternates x) : Alternates (base x) :=
  fun i => (h i).vertical

theorem Alternates.one {x : Cochains (total H I) R} (h : Alternates x) (b : H) : Alternates (one b x) :=
  fun i => (h i).first b

theorem Alternates.two {x : Cochains (total H I) R} (h : Alternates x) (b c : H) : Alternates (two b c x) :=
  fun i => (h i).second b c

theorem Alternates.up {x : Cochains I R} (h : Alternates x) : Alternates (up (H := H) x) :=
  fun i => (h i).embed

theorem base_signs (x : Cochains (total H I) R) : base (signs _ _ x) = signs _ _ (base x) :=
  funext fun _ => vertical_switch _

theorem one_signs (b : H) (x : Cochains (total H I) R) : one b (signs _ _ x) = -signs _ _ (one b x) :=
  funext fun _ => first_switch _ _

theorem two_signs (b c : H) (x : Cochains (total H I) R) : two b c (signs _ _ x) = signs _ _ (two b c x) :=
  funext fun _ => second_switch _ _ _

namespace Data

variable [Fintype H] [Fintype J] [∀ j, Fintype (I j)] {B : Index J}
  (T : Data B (total H I) R)

def Adapted := ∀ i j (g : B.below i j), (T.map g).Adapted

def diagonal (b : H) : Cochains I R →+ Cochains I R := combine fun i => act (T.frame i (.inl b))

def link (b : H) := (one b).comp (T.boundary.comp up)

def links (b c : H) := (two b c).comp (T.boundary.comp up)

def action (b : H) := (one b).comp (T.differential.comp up)

def homotopy (b c : H) := (two b c).comp (T.differential.comp up)

variable {T} (h : T.Adapted)

def Adapted.rel : Data B I R where
  frame j := Cartan.rel (T.frame j)
  commute k i j := T.commute k (.inr i) (.inr j)
  map g := (T.map g).rel
  closed g := (h _ _ g).closed (T.closed g)
  comp g f := by rw [← Map.rel_compose _ _ (h _ _ f),T.comp]

theorem Adapted.base_internal (x : Cochains (total H I) R) : base (T.internal x) = h.rel.internal (base x) :=
  funext fun _ => vertical_exterior _ _

theorem Adapted.one_internal (b : H) (x : Cochains (total H I) R) :
    one b (T.internal x) = T.diagonal b (base x) - h.rel.internal (one b x) :=
  funext fun _ => first_exterior _ _ _

theorem Adapted.two_internal (b c : H) (x : Cochains (total H I) R) :
    two b c (T.internal x) = T.diagonal b (one c x) - T.diagonal c (one b x) + h.rel.internal (two b c x) :=
  funext fun _ => second_exterior _ _ _ _

end Data

end Project

/-!
## Components of the alternating Čech differential
-/

section Send

open scoped Classical

namespace Data.Adapted

variable {H J : Type*} {I R : J → Type*} [∀ j, CommRing (R j)] [Fintype H] [Fintype J]
  [∀ j, Fintype (I j)] {B : Index J} {T : Data B (total H I) R} (h : T.Adapted)

theorem send_base (i j : J) (w : Form (H⊕I i) (R i)) :
    vertical (T.diagram.send j i w) = h.rel.diagram.send j i (vertical w) := by
  by_cases g : B.below i j
  · simp only [Diagram.send,dite_eq_left g]; exact (h i j g).vertical w
  · simp [Diagram.send,g]

theorem send_one (i j : J) (b : H) (w : Form (H⊕I i) (R i)) :
    first b (T.diagram.send j i w) = h.rel.diagram.send j i (first b w) +
      first b (T.diagram.send j i (embed (vertical w))) := by
  by_cases g : B.below i j
  · simp only [Diagram.send,dite_eq_left g]
    change first b ((T.map g).pull w) = (T.map g).rel.pull (first b w) +
      first b ((T.map g).pull (embed (vertical w)))
    rw [(h i j g).overlap,(h i j g).first]
  · simp [Diagram.send,g]

theorem send_two (i j : J) (b c : H) {w : Form (H⊕I i) (R i)} (hw : Skew w) :
    second b c (T.diagram.send j i w) = h.rel.diagram.send j i (second b c w) +
      first c (T.diagram.send j i (embed (first b w))) -
      first b (T.diagram.send j i (embed (first c w))) +
      second b c (T.diagram.send j i (embed (vertical w))) := by
  by_cases g : B.below i j
  · simp only [Diagram.send,dite_eq_left g]
    change second b c ((T.map g).pull w) = (T.map g).rel.pull (second b c w) +
      first c ((T.map g).pull (embed (first b w))) -
      first b ((T.map g).pull (embed (first c w))) +
      second b c ((T.map g).pull (embed (vertical w)))
    rw [(h i j g).overlap,(h i j g).overlap,(h i j g).overlaps _ _ hw.vertical,(h i j g).second _ _ hw]
  · simp [Diagram.send,g]

theorem base_boundary (x : Cochains (total H I) R) : base (T.boundary x) = h.rel.boundary (base x) := by
  funext j
  change vertical (∑ i, B.sign j i • T.diagram.send j i (x i)) =
    ∑ i, B.sign j i • h.rel.diagram.send j i (vertical (x i))
  simp only [map_sum,map_zsmul,h.send_base]

theorem one_boundary (b : H) (x : Cochains (total H I) R) :
    one b (T.boundary x) = h.rel.boundary (one b x) + T.link b (base x) := by
  funext j
  change first b (∑ i, B.sign j i • T.diagram.send j i (x i)) =
    (∑ i, B.sign j i • h.rel.diagram.send j i (first b (x i))) +
    first b (∑ i, B.sign j i • T.diagram.send j i (embed (vertical (x i))))
  simp only [map_sum,map_zsmul,← Finset.sum_add_distrib,← smul_add]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (h.send_one i j b (x i))

theorem two_boundary (b c : H) {x : Cochains (total H I) R} (hx : Alternates x) :
    two b c (T.boundary x) = h.rel.boundary (two b c x) +
      T.link c (one b x) - T.link b (one c x) + T.links b c (base x) := by
  funext j
  change second b c (∑ i, B.sign j i • T.diagram.send j i (x i)) =
    (∑ i, B.sign j i • h.rel.diagram.send j i (second b c (x i))) +
    first c (∑ i, B.sign j i • T.diagram.send j i (embed (first b (x i)))) -
    first b (∑ i, B.sign j i • T.diagram.send j i (embed (first c (x i)))) +
    second b c (∑ i, B.sign j i • T.diagram.send j i (embed (vertical (x i))))
  simp only [map_sum,map_zsmul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← smul_add,← smul_sub]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (h.send_two i j b c (hx i))

end Data.Adapted

end Send

/-!
## Connection and curvature from the base-degree filtration
-/

section Compute

namespace Data

variable {H J : Type*} {I R : J → Type*} [∀ j, CommRing (R j)] [Fintype H] [Fintype J]
  [∀ j, Fintype (I j)] {B : Index J} (T : Data B (total H I) R)

theorem skew_action (i : H) {x : Cochains I R} (hx : Alternates x) : Alternates (T.action i x) :=
  (T.skew hx.up).one i

theorem skew_homotopy (i j : H) {x : Cochains I R} (hx : Alternates x) : Alternates (T.homotopy i j x) :=
  (T.skew hx.up).two i j

namespace Adapted

variable {T} (h : T.Adapted)

theorem base_diff (x : Cochains (total H I) R) : base (T.differential x) = h.rel.differential (base x) := by
  rw [differential_apply,map_add,h.base_internal,base_signs,h.base_boundary,differential_apply]

include h in
theorem action_eq (i : H) (x : Cochains I R) :
    T.action i x = T.diagonal i x - signs _ _ (T.link i x) := by
  change one i (T.differential (up x)) = _
  rw [differential_apply,map_add,h.one_internal,base_up,one_up,map_zero,sub_zero,one_signs,sub_eq_add_neg]
  rfl

include h in
theorem homotopy_eq (i j : H) (x : Cochains I R) :
    T.homotopy i j x = signs _ _ (T.links i j x) := by
  change two i j (T.differential (up x)) = _
  simp only [differential_apply,map_add,h.two_internal,one_up,two_up,map_zero,sub_self,zero_add,two_signs]
  rfl

theorem one_diff (i : H) (x : Cochains (total H I) R) :
    one i (T.differential x) = T.action i (base x) - h.rel.differential (one i x) := by
  rw [h.action_eq,differential_apply,map_add,h.one_internal,one_signs,h.one_boundary,map_add,differential_apply]
  abel

theorem two_diff (i j : H) {x : Cochains (total H I) R} (hx : Alternates x) :
    two i j (T.differential x) = T.homotopy i j (base x) + T.action i (one j x) - T.action j (one i x) +
      h.rel.differential (two i j x) := by
  simp only [h.action_eq,h.homotopy_eq,differential_apply,map_add,map_sub,h.two_internal,two_signs,h.two_boundary _ _ hx]
  abel

theorem commutes (i : H) {x : Cochains I R} (hx : Alternates x) :
    T.action i (h.rel.differential x) = h.rel.differential (T.action i x) := by
  have hh := h.one_diff i (T.differential (up x))
  rw [T.square hx.up,map_zero,h.base_diff,base_up] at hh
  exact sub_eq_zero.mp hh.symm

theorem curvature (i j : H) {x : Cochains I R} (hx : Alternates x) :
    T.action i (T.action j x) - T.action j (T.action i x) =
      -h.rel.differential (T.homotopy i j x) - T.homotopy i j (h.rel.differential x) := by
  have hh := h.two_diff i j (T.skew (x := up x) hx.up)
  rw [T.square hx.up,map_zero,h.base_diff,base_up] at hh
  change 0 = T.homotopy i j (h.rel.differential x) + T.action i (T.action j x) - T.action j (T.action i x) +
    h.rel.differential (T.homotopy i j x) at hh
  rw [eq_sub_iff_add_eq,eq_neg_iff_add_eq_zero]
  convert hh.symm using 1
  abel

include h in
theorem lower (i : H) (k : J) {x : Cochains I R} (hx : ∀ j, (B.degree j).val < (B.degree k).val → x j = 0) :
    T.action i x k = act (T.frame k (.inl i)) (x k) := by
  have hu : T.boundary (up x) k = 0 := T.diagram.lower (fun j hj => by
    change embed (x j) = 0
    rw [hx j hj,map_zero])
  rw [h.action_eq]
  change _ - signMap _ _ (first i (T.boundary (up x) k)) = _
  rw [hu,map_zero,map_zero,sub_zero]
  rfl

end Adapted
end Data

end Compute

end
end SharpPeriods.Cartan
