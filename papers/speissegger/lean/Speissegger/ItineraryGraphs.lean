module

public import Speissegger.ItineraryBounds

@[expose] public section

/-!
# Definability of passage graphs and stopped passage graphs

The first-hit convention applies to the whole segment, including the joints
of the itinerary. The initial endpoint may already belong to the outlet.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns

namespace Speissegger.Itinerary

set_option autoImplicit false

variable {A : Type} {bs : List (Block A)} {a : A} {γ : ℝ → Plane} {s t : ℝ}

def graph (V : A × Plane → Plane) (E : Set (A × Ends)) (bs : List (Block A)) : Set (A × Ends) :=
  {w | w ∈ E ∧ Realizes (fun p => V (w.1,p)) w.1 bs w.2.1 w.2.2}

def firstGraph (V : A × Plane → Plane) (E : Set (A × Ends)) (bs : List (Block A))
    (S : Set (A × Plane)) : Set (A × Ends) :=
  {w | w ∈ E ∧ (w.1,w.2.2) ∈ S ∧ ∃ t γ,
    Segment (fun p => V (w.1,p)) univ γ 0 t ∧ γ 0 = w.2.1 ∧ γ t = w.2.2 ∧
    Tracks w.1 γ bs 0 t ∧ ∀ q ∈ Ioo 0 t, (w.1,γ q) ∉ S}

def certificates (V : A × Plane → Plane) (n : ℕ) (bs : List (Block A)) : Set (A × Ends) :=
  {w | Certificate (fun p => V (w.1,p)) w.1 n bs w.2.1 w.2.2}

def stopBlock (S : Set (A × Plane)) (b : Block A) (next : Prop) : Block A :=
  { b with inside := b.inside \ S, outlet := {z | z ∈ b.outlet ∧ (next → z ∉ S)} }

def stop (S : Set (A × Plane)) : List (Block A) → List (Block A)
  | [] => []
  | b::bs => stopBlock S b (bs ≠ []) :: stop S bs

theorem stop_ne_nil (S : Set (A × Plane)) (h : bs ≠ []) : stop S bs ≠ [] := by
  cases bs with
  | nil => exact (h rfl).elim
  | cons b bs => simp [stop]

theorem tracks_stop_iff (S : Set (A × Plane)) :
    Tracks a γ (stop S bs) s t ↔ Tracks a γ bs s t ∧ ∀ q ∈ Ioo s t, (a,γ q) ∉ S := by
  induction bs generalizing s with
  | nil =>
    change s = t ↔ s = t ∧ _
    exact ⟨fun he => ⟨he,by simp [he]⟩,And.left⟩
  | cons b bs ih =>
    constructor
    · rintro ⟨r,hr,hx,hi,⟨hy,hj⟩,ht⟩
      obtain ⟨htrack,ha⟩ := ih.mp ht
      refine ⟨⟨r,hr,hx,fun q hq => (hi q hq).1,hy,htrack⟩,?_⟩
      intro q hq
      rcases lt_trichotomy q r with hl | he | hu
      · exact (hi q ⟨hq.1,hl⟩).2
      · subst q
        apply hj
        rintro rfl
        exact hq.2.ne htrack
      exact ha q ⟨hu,hq.2⟩
    rintro ⟨⟨r,hr,hx,hi,hy,ht⟩,ha⟩
    exact ⟨r,hr,hx,fun q hq => ⟨hi q hq,ha q ⟨hq.1,hq.2.trans_le ht.le⟩⟩,
      ⟨hy,fun hn => ha r ⟨hr,ht.lt hn⟩⟩,
      ih.mpr ⟨ht,fun q hq => ha q ⟨hr.trans hq.1,hq.2⟩⟩⟩

variable {V : A × Plane → Plane} {E : Set (A × Ends)} {S : Set (A × Plane)}

theorem firstGraph_eq :
    firstGraph V E bs S = graph V E (stop S bs) ∩ {w | (w.1,w.2.2) ∈ S} := by
  ext ⟨a,x,y⟩
  constructor
  · rintro ⟨he,hy,t,γ,hγ,h₀,h₁,htr,ha⟩
    exact ⟨⟨he,t,γ,hγ,h₀,h₁,(tracks_stop_iff S).mpr ⟨htr,ha⟩⟩,hy⟩
  rintro ⟨⟨he,t,γ,hγ,h₀,h₁,htr⟩,hy⟩
  exact ⟨he,hy,t,γ,hγ,h₀,h₁,(tracks_stop_iff S).mp htr⟩

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {L : Set Atom} {d : ℕ} {b : Block A}

theorem certificates_definable (hm : SquarePassage L)
    (hp : PolynomialFamily d V) (hv : DefMap L univ V)
    (hbs : ∀ b ∈ bs, b.Named L) (n : ℕ) : Definable L (certificates V n bs) := by
  induction bs with
  | nil =>
    let p := DefMap.var (T := L) (X := A × Ends)
    exact plane_eq p.snd.fst p.snd.snd
  | cons b bs ih =>
    have h := hbs b (by simp)
    have hrest := ih (fun k hk => hbs k (List.mem_cons_of_mem _ hk))
    have hc := chains_definable hm hp hv h.inside n
    let p := DefMap.var (T := L) (X := (A × Ends) × Plane)
    exact (((p.fst.fst.pair p.fst.snd.fst).test h.inlet).inter
      (((p.fst.fst.pair (p.fst.snd.fst.pair p.snd)).test hc).inter
      (((p.fst.fst.pair p.snd).test h.outlet).inter
        ((p.fst.fst.pair (p.snd.pair p.fst.snd.snd)).test hrest)))).ex

theorem graph_definable (hm : SquarePassage L) (hb : PlanarBound L)
    (hp : PolynomialFamily d V) (hv : DefMap L univ V) (hE : Definable L E)
    (hbs : ∀ b ∈ bs, b.Named L) (hs : ∀ b ∈ bs, Suitable V E b)
    (hne : bs ≠ []) : Definable L (graph V E bs) := by
  obtain ⟨n,hn⟩ := bounded_iff hb hp hv (fun b hk => (hbs b hk).ambient) hs hne
  have he : graph V E bs = E ∩ certificates V n bs := by
    exact Set.ext fun ⟨a,x,y⟩ => and_congr_right fun he => hn a x y he
  rw [he]
  exact hE.inter (certificates_definable hm hp hv hbs n)

theorem stopBlock_named (h : b.Named L) (hS : Definable L S) (next : Prop) :
    (stopBlock S b next).Named L := by
  refine ⟨h.inlet,h.inside.inter hS.compl,?_,h.ambient⟩
  by_cases hn : next
  · have he : (stopBlock S b next).outlet = b.outlet \ S := by ext z; simp [stopBlock,hn]
    rw [he]
    exact h.outlet.inter hS.compl
  have he : (stopBlock S b next).outlet = b.outlet := by ext z; simp [stopBlock,hn]
  rw [he]
  exact h.outlet

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem stopBlock_suitable (hs : Suitable V E b) (next : Prop) :
    Suitable V E (stopBlock S b next) := by
  intro a x y he
  rcases hs a x y he with ⟨i,hi⟩ | ⟨ho,hc,hx,hy,hsub⟩
  · refine .inl ⟨i,fun z hz => hi z ?_⟩
    rcases hz with (h | h) | h
    · exact .inl (.inl h)
    · exact .inl (.inr h.1)
    exact .inr h.1
  exact .inr ⟨ho,hc,hx,hy,fun _ hz => hsub hz.1⟩

theorem stop_blocks (hbs : ∀ b ∈ bs, b.Named L) (hs : ∀ b ∈ bs, Suitable V E b)
    (hS : Definable L S) : ∀ b ∈ stop S bs, b.Named L ∧ Suitable V E b := by
  induction bs with
  | nil => simp [stop]
  | cons b bs ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨stopBlock_named (hbs b (by simp)) hS _,stopBlock_suitable (hs b (by simp)) _⟩
    exact ih (fun l hl => hbs l (List.mem_cons_of_mem _ hl))
      (fun l hl => hs l (List.mem_cons_of_mem _ hl)) k hk

theorem firstGraph_definable (hm : SquarePassage L) (hb : PlanarBound L)
    (hp : PolynomialFamily d V) (hv : DefMap L univ V) (hE : Definable L E)
    (hbs : ∀ b ∈ bs, b.Named L) (hs : ∀ b ∈ bs, Suitable V E b)
    (hne : bs ≠ []) (hS : Definable L S) : Definable L (firstGraph V E bs S) := by
  have h := stop_blocks hbs hs hS
  let p := DefMap.var (T := L) (X := A × Ends)
  rw [firstGraph_eq]
  exact (graph_definable hm hb hp hv hE (fun b hk => (h b hk).1) (fun b hk => (h b hk).2)
    (stop_ne_nil S hne)).inter ((p.fst.pair p.snd.snd).test hS)

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
/-- Even two different admissibility conventions give the same endpoint
whenever they report a first hit from the same origin to the same outlet. -/
theorem firstGraph_unique (hp : PolynomialFamily d V) {F : Set (A × Ends)}
    {cs : List (Block A)} {x y z : Plane}
    (h : (a,x,y) ∈ firstGraph V E bs S) (k : (a,x,z) ∈ firstGraph V F cs S) : y = z := by
  obtain ⟨_,hy,T,u,hu,h₀,h₁,_,ha⟩ := h
  obtain ⟨_,hz,U,v,hv,k₀,k₁,_,ka⟩ := k
  let X := fun w : ℝ × Plane => V (a,w.2)
  have hX (w) : AnalyticAt ℝ X w :=
    (hp.analytic a _ (mem_univ _)).comp_of_eq analyticAt_snd rfl
  have H (t) (ht : t ∈ Icc 0 (min T U)) : GermFlow.Solution X 0 u t :=
    ⟨hu.deriv _ ⟨ht.1,ht.2.trans (min_le_left ..)⟩,hX _⟩
  have G (t) (ht : t ∈ Icc 0 (min T U)) : GermFlow.Solution X 0 v t :=
    ⟨hv.deriv _ ⟨ht.1,ht.2.trans (min_le_right ..)⟩,hX _⟩
  have he := GermFlow.Solution.unique H G (h₀.trans k₀.symm)
    (right_mem_Icc.mpr (le_min hu.lt.le hv.lt.le))
  rcases lt_trichotomy T U with hl | rfl | hr
  · rw [min_eq_left hl.le,h₁] at he
    exact (ka _ ⟨hu.lt,hl⟩ (he ▸ hy)).elim
  · simpa only [min_self,h₁,k₁] using he
  rw [min_eq_right hr.le,k₁] at he
  exact (ha _ ⟨hv.lt,hr⟩ (he.symm ▸ hz)).elim

end Speissegger.Itinerary
