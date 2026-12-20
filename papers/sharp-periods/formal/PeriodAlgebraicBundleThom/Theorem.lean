module

public import PeriodAlgebraicBundleThom.Slit

@[expose] public section

/-! # The two logarithmic determinations and their jump -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleThom

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleForms Filter
open scoped Topology AffineRings Matrix
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
open AlgebraicBundleLog
variable (X : Sheet ℂ R (Option I)) (a : ℂ) (E : Emb R)
variable {X a} (T : Tube.Chart (tubeMap X a))

variable (c b : Form I R)
abbrev lOpen := (context E T).open_sector Tube.plus
abbrev rOpen := (context E T).open_sector Tube.minus
abbrev sub (s : Set ℂ) : T.sector s ⊆ T.U := fun _ hx => hx.1
def branchPlus := branch T (lOpen E T) (sub T _) (-1) (plus T) c
def branchMinus := branch T (rOpen E T) (sub T _) 1 (minus T) c
def branches : (context E T).slits.E :=
  ((hol E X (lOpen E T)).pairing (branchPlus E T c),(hol E X (rOpen E T)).pairing (branchMinus E T c))

theorem equations (hb : X.param a • b = Forms.d X.frame c) :
    (context E T).slits.d (branches E T c) = (context E T).both.f
      ((context E T).onPuncture.f ((outsideMap X a E).f ((P X a).log c)) -
        (context E T).p.f (corrected E T c)) := by
  rw [map_sub]
  exact Prod.ext (equation E T _ _ (fun _ hx => ((context E T).leftIn hx).2) (-1) (plus T) c b hb)
    (equation E T _ _ (fun _ hx => ((context E T).rightIn hx).2) 1 (minus T) c b hb)

theorem jump {s : Set ℂ} (v : Tube.Sector s) (hs : T.sector s ⊆ (context E T).I)
    (d : ℂ) (hd : ∀ z ∈ s, Complex.log (-1*z) - Complex.log (1*z) = d) :
    (cut E hs).f ((context E T).delta.f (branches E T c)) =
      ((context E T).slice s).f (d • zeroSection E T c) := by
  let ho := (context E T).open_sector v
  let h₁ := hs.trans inter_subset_left
  let h₂ := hs.trans inter_subset_right
  change (cut E h₁).f ((hol E X (lOpen E T)).pairing (branchPlus E T c)) -
    (cut E h₂).f ((hol E X (rOpen E T)).pairing (branchMinus E T c)) =
    (cut E (sub T s)).f (d • (tube E T).pairing (back T c,0))
  have he : t₂ X (lOpen E T) ho h₁ (branchPlus E T c) - t₂ X (rOpen E T) ho h₂ (branchMinus E T c) =
      d • t₂ X T.isOpen ho (sub T s) (back T c,0) := by
    apply Prod.ext
    · apply Subtype.ext;funext i;apply Subtype.ext;funext z
      let w := (tubeMap X a z.val).1
      let b := (retract T (c.val i)).val (incl (sub T s) z)
      change Complex.log (-1*w)*b - Complex.log (1*w)*b = d * b
      rw [← sub_mul,hd w z.property.2]
    change (t X _ _ h₁) 0 - (t X _ _ h₂) 0 = d • t X _ _ (sub T s) 0
    simp only [map_zero,smul_zero]
    exact sub_self (0 : Form I (Coeff X ho))
  have p := trim_pair X E (lOpen E T) ho h₁ (branchPlus E T c)
  have q := trim_pair X E (rOpen E T) ho h₂ (branchMinus E T c)
  have r := trim_pair X E T.isOpen ho (sub T s) (back T c,0)
  rw [map_smul]
  refine (congrArg₂ (fun a b : (cochains E (T.sector s)).E => a-b) p q).trans ?_
  refine Eq.trans ?_ (congrArg (fun a : (cochains E (T.sector s)).E => d • a) r.symm)
  have eq := congrArg (hol E X ho).pairing he
  exact (map_sub (hol E X ho).pairing _ _).symm.trans (eq.trans (map_smul (hol E X ho).pairing d _))

end SharpPeriods.AlgebraicBundleThom


end

/-! ## Algebraic residues and topological Thom classes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleThom

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleForms Filter
open scoped Topology AffineRings Matrix
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
open AlgebraicBundleLog
variable (X : Sheet ℂ R (Option I)) (a : ℂ) (E : Emb R)
variable {X a} (T : Tube.Chart (tubeMap X a))

abbrev residue : ℂ := -πi - πi
theorem residue_ne : residue ≠ 0 := by
  have h : πi ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  rw [show residue = (-2)*πi by unfold residue;ring]
  exact mul_ne_zero (by norm_num) h
abbrev push := (square X a E).cone
abbrev atCenter := integrate (embedFiber X a) (X.fiber a) univ

theorem computes (v : (fiber X a).H) :
    (center X E a).h ((context E T).thom.symm ((push (X := X) (a := a) E).h ((P X a).gysin v))) =
      residue • (atCenter (X := X) (a := a)).h v := by
  let C := context E T
  let p := P X a
  obtain ⟨c,x,z,he,hz,hv,hw⟩ := p.match_gysin v
  obtain ⟨b,hb,eb⟩ := normal c z hz
  let y := (push (X := X) (a := a) E).z z
  let u := branches E T c
  let k := corrected E T c
  have hk : (cochains E T.U).d k = C.onTube.f y.val.1 := by
    change _ = C.onTube.f ((joined E X univ).f z.val.1)
    rw [eb]
    exact correction E T c b hb
  have hu : C.slits.d u = C.both.f (C.onPuncture.f y.val.2 - C.p.f k) := by
    change _ = C.both.f (C.onPuncture.f ((outsideMap X a E).f z.val.2) - C.p.f k)
    rw [← hz]; exact equations E T c b hb
  let w : (cochains E T.U).Z := ⟨zeroSection E T c,closed E T c b hb⟩
  let j : (cochains E C.I).Z := ⟨C.delta.f u, C.closed y k u hu⟩
  let l := (cochains E T.U).cls w
  have hd (s) (t : Tube.Sector s) (ht : T.sector s ⊆ C.I) (d : ℂ)
      (h : ∀ z ∈ s, Complex.log (-1*z) - Complex.log (1*z) = d) :
      (cut E ht).h ((cochains E C.I).cls j) = (C.slice s).h (d • l) := by
    rw [show d • l = (cochains E T.U).cls (d • w) from (map_smul _ _ _).symm]
    exact congrArg _ (Subtype.ext (jump E T c t ht d h))
  have ev : C.read ((cochains E C.I).cls j) = residue • C.centerMap.h l := by
    rw [C.read_tube _ _ _ (hd _ Tube.above C.upperIn _ (fun _ h => upper h))
      (hd _ Tube.below C.lowerIn _ (fun _ h => lower h))]
    exact (congrArg C.centerMap.h (sub_smul (-πi) πi l).symm).trans (map_smul _ _ _)
  have el : (center X E a).h (C.centerMap.h l) = (atCenter (X := X) (a := a)).h v := by
    rw [← hv]
    have q := (central_value E T c).trans (congrArg (atCenter (X := X) (a := a)).f he)
    exact congrArg _ (Subtype.ext q)
  have ex := C.compute y k u hk hu
  rw [← hw,Map.cls]
  change (center X E a).h (C.thom.symm ((top X a E).cone.cls y)) = _
  rw [← ex,LinearEquiv.symm_apply_apply,ev,map_smul,el]

theorem relative (h : Compared (embedFiber X a) (X.fiber a)) :
    Bijective (push (X := X) (a := a) E).h := by
  obtain ⟨t⟩ := AlgebraicBundleSheet.tube X a
  let f := (push (X := X) (a := a) E).h
  let g := (P X a).gysin
  let k := (center X E a).h ∘ (context E t).thom.symm
  have h₁ : Bijective k := (center_bijective X E a).comp (context E t).thom.symm.bijective
  have h₂ : Bijective (k ∘ f ∘ g) := by
    change Bijective (fun v => (center X E a).h ((context E t).thom.symm (f (g v))))
    simp only [f,g,computes]
    exact (LinearEquiv.smulOfNeZero ℂ _ residue residue_ne).bijective.comp h
  exact ⟨h₂.1.of_comp.of_comp_right (P X a).bijective.2,
    fun x => let ⟨y,hy⟩ := h₂.2 (k x); ⟨g y,h₁.1 hy⟩⟩

theorem reinsert (hf : Compared (embedFiber X a) (X.fiber a)) (ho : Compared (punctured X a) (Y X a)) :
    Compared E X := (joined_iff _ _).mp ((square X a E).source (bijective X a E ho) (relative E hf))

end SharpPeriods.AlgebraicBundleThom
