import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-!
# Counting zeros of an entire function in a disc

The argument principle and a form of Rouché's theorem, in the form needed for Erdős Problem 1116.
-/

open Metric Set Complex Filter
open scoped Topology

namespace Hayman

/-- Number of zeros of `f` in the open disc of radius `r`, counted with multiplicity. -/
noncomputable def zeroCount (f : ℂ → ℂ) (r : ℝ) : ℕ :=
  ∑ᶠ z : ℂ, Int.toNat (MeromorphicOn.divisor f (ball (0 : ℂ) r) z)

lemma analyticAt_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) : AnalyticAt ℂ f z :=
  hf.analyticAt z

lemma analyticOnNhd_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (s : Set ℂ) :
    AnalyticOnNhd ℂ f s := fun z _ ↦ hf.analyticAt z

lemma order_ne_top {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∃ w, f w ≠ 0) (z : ℂ) :
    analyticOrderAt f z ≠ ⊤ := by
  obtain ⟨w, hw⟩ := h0
  have hw' : analyticOrderAt f w ≠ ⊤ := by
    rw [(analyticOrderAt_eq_zero).2 (Or.inr hw)]
    simp
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
    (analyticOnNhd_of_entire hf univ) isPreconnected_univ (mem_univ w) (mem_univ z) hw'

lemma toNat_divisor {f : ℂ → ℂ} (hf : Differentiable ℂ f) (r : ℝ) (z : ℂ) :
    Int.toNat (MeromorphicOn.divisor f (ball (0 : ℂ) r) z)
      = (ball (0 : ℂ) r).indicator (analyticOrderNatAt f) z := by
  have hm : MeromorphicOn f (ball (0 : ℂ) r) :=
    (analyticOnNhd_of_entire hf _).meromorphicOn
  by_cases hz : z ∈ ball (0 : ℂ) r
  · rw [MeromorphicOn.divisor_apply hm hz, indicator_of_mem hz,
      (hf.analyticAt z).meromorphicOrderAt_eq]
    unfold analyticOrderNatAt
    cases analyticOrderAt f z <;> simp [ENat.map_natCast]
  · rw [indicator_of_notMem hz, MeromorphicOn.divisor_def, if_neg (fun h ↦ hz h.2)]
    rfl

lemma zeroCount_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) (r : ℝ) :
    zeroCount f r = ∑ᶠ z, (ball (0 : ℂ) r).indicator (analyticOrderNatAt f) z :=
  finsum_congr fun z ↦ toNat_divisor hf r z

lemma finite_support_order {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∃ w, f w ≠ 0) (r : ℝ) :
    (Function.support ((ball (0 : ℂ) r).indicator (analyticOrderNatAt f))).Finite := by
  have hsub : Function.support ((ball (0 : ℂ) r).indicator (analyticOrderNatAt f))
      ⊆ closedBall (0 : ℂ) r ∩ {z | f z = 0} := by
    intro z hz
    rw [Function.mem_support] at hz
    have hzb : z ∈ ball (0 : ℂ) r := by
      by_contra h
      exact hz (indicator_of_notMem h _)
    rw [indicator_of_mem hzb] at hz
    exact ⟨ball_subset_closedBall hzb, apply_eq_zero_of_analyticOrderNatAt_ne_zero hz⟩
  refine Set.Finite.subset ?_ hsub
  by_contra hinf
  obtain ⟨x, _, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_closedBall (0 : ℂ) r) inter_subset_left
  have hfreq : ∃ᶠ z in 𝓝[≠] x, f z = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hx
    exact hx.mono fun z hz ↦ hz.2
  have := (analyticOnNhd_of_entire hf univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ x) hfreq
  obtain ⟨w, hw⟩ := h0
  exact hw (this (mem_univ w))

/-- A zero in the disc is counted. -/
lemma card_le_zeroCount {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∃ w, f w ≠ 0) {r : ℝ}
    (s : Finset ℂ) (hs : ∀ z ∈ s, ‖z‖ < r ∧ f z = 0) : s.card ≤ zeroCount f r := by
  rw [zeroCount_eq hf, finsum_eq_sum_of_support_subset
    (s := (finite_support_order hf h0 r).toFinset ∪ s)]
  · calc s.card = ∑ z ∈ s, 1 := by simp
      _ ≤ ∑ z ∈ s, (ball (0 : ℂ) r).indicator (analyticOrderNatAt f) z := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have hzb : z ∈ ball (0 : ℂ) r := by simpa using (hs z hz).1
          rw [indicator_of_mem hzb, Nat.one_le_iff_ne_zero]
          have h1 : analyticOrderAt f z ≠ 0 :=
            analyticOrderAt_ne_zero.2 ⟨hf.analyticAt z, (hs z hz).2⟩
          have h2 := order_ne_top hf h0 z
          unfold analyticOrderNatAt
          rw [Ne, ENat.toNat_eq_zero]
          tauto
      _ ≤ _ := Finset.sum_le_sum_of_subset Finset.subset_union_right
  · simp

/-- Splitting off one linear factor. -/
lemma zeroCount_linear_mul {g : ℂ → ℂ} (hg : Differentiable ℂ g) (h0 : ∃ w, g w ≠ 0) {r : ℝ}
    {a : ℂ} (ha : ‖a‖ < r) : zeroCount (fun z ↦ (z - a) * g z) r = 1 + zeroCount g r := by
  have hlin : Differentiable ℂ (fun z : ℂ ↦ z - a) := by fun_prop
  have hlin0 : ∃ w : ℂ, w - a ≠ 0 := ⟨a + 1, by simp⟩
  have hprod : Differentiable ℂ (fun z ↦ (z - a) * g z) := hlin.mul hg
  have hab : a ∈ ball (0 : ℂ) r := by simpa using ha
  have key : ∀ z, (ball (0 : ℂ) r).indicator (analyticOrderNatAt (fun z ↦ (z - a) * g z)) z
      = (if z = a then 1 else 0) + (ball (0 : ℂ) r).indicator (analyticOrderNatAt g) z := by
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) r
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      have hmul : analyticOrderNatAt (fun z ↦ (z - a) * g z) z
          = analyticOrderNatAt (fun z : ℂ ↦ z - a) z + analyticOrderNatAt g z :=
        analyticOrderNatAt_mul (hlin.analyticAt z) (hg.analyticAt z)
          (order_ne_top hlin hlin0 z) (order_ne_top hg h0 z)
      rw [hmul]
      congr 1
      split_ifs with h
      · subst h
        have : analyticOrderAt (fun w : ℂ ↦ w - z) z = 1 :=
          (hlin.analyticAt z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp) (by simp)
        simp [analyticOrderNatAt, this]
      · have : analyticOrderAt (fun w : ℂ ↦ w - a) z = 0 :=
          analyticOrderAt_eq_zero.2 (Or.inr (sub_ne_zero.2 h))
        simp [analyticOrderNatAt, this]
    · have hza : z ≠ a := fun h ↦ hz (h ▸ hab)
      simp [indicator_of_notMem hz, hza]
  rw [zeroCount_eq hprod, zeroCount_eq hg, finsum_congr key,
    finsum_add_distrib _ (finite_support_order hg h0 r)]
  · congr 1
    rw [finsum_eq_single _ a (fun z hz ↦ if_neg hz), if_pos rfl]
  · refine (finite_singleton a).subset fun z hz ↦ ?_
    by_contra h
    exact hz (if_neg h)

/-- A zero `a` of an entire function can be split off. -/
lemma exists_factor {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a : ℂ} (ha : f a = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ f = fun z ↦ (z - a) * g z := by
  refine ⟨dslope f a, ?_, ?_⟩
  · rw [← differentiableOn_univ]
    exact (differentiableOn_dslope univ_mem).2 hf.differentiableOn
  · funext z
    have := sub_smul_dslope f a z
    rw [smul_eq_mul, ha, sub_zero] at this
    exact this.symm

lemma logDeriv_circleIntegrable {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ z ∈ sphere (0 : ℂ) r, f z ≠ 0) : CircleIntegrable (logDeriv f) 0 r := by
  refine ContinuousOn.circleIntegrable hr ?_
  have hd : Continuous (deriv f) :=
    (contDiff_infty_iff_deriv.1 (hf.contDiff (n := (⊤ : ℕ∞)))).2.continuous
  exact hd.continuousOn.div hf.continuous.continuousOn h

/-- The argument principle for entire functions. -/
theorem argument_principle {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ sphere (0 : ℂ) r, f z ≠ 0) :
    (∮ z in C(0, r), logDeriv f z) = 2 * Real.pi * I * zeroCount f r := by
  induction hn : zeroCount f r using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    have h0 : ∃ w, f w ≠ 0 := by
      refine ⟨(r : ℂ), h _ ?_⟩
      simp [abs_of_pos hr]
    by_cases hz : ∃ a ∈ ball (0 : ℂ) r, f a = 0
    · obtain ⟨a, hab, ha⟩ := hz
      obtain ⟨g, hg, hfg⟩ := exists_factor hf ha
      have har : ‖a‖ < r := by simpa using hab
      have hg0 : ∀ z ∈ sphere (0 : ℂ) r, g z ≠ 0 := fun z hz hgz ↦
        h z hz (by rw [hfg]; simp [hgz])
      have hg0' : ∃ w, g w ≠ 0 := ⟨(r : ℂ), hg0 _ (by simp [abs_of_pos hr])⟩
      have hcount : zeroCount f r = 1 + zeroCount g r := by
        rw [hfg]; exact zeroCount_linear_mul hg hg0' har
      have hne : ∀ z ∈ sphere (0 : ℂ) r, z - a ≠ 0 := by
        intro z hz hza
        rw [sub_eq_zero] at hza
        rw [mem_sphere_zero_iff_norm, hza] at hz
        exact har.ne hz
      have hlog : EqOn (logDeriv f) (fun z ↦ (z - a)⁻¹ + logDeriv g z) (sphere (0 : ℂ) r) := by
        intro z hz
        have hlin : DifferentiableAt ℂ (fun z : ℂ ↦ z - a) z := by fun_prop
        have h1 := logDeriv_mul z (hne z hz) (hg0 z hz) hlin (hg z)
        have h2 : logDeriv (fun z : ℂ ↦ z - a) z = (z - a)⁻¹ := by
          simp [logDeriv_apply]
        rw [h2] at h1
        rw [hfg]
        exact h1
      have hint : CircleIntegrable (fun z ↦ (z - a)⁻¹) 0 r :=
        ContinuousOn.circleIntegrable hr.le
          ((continuousOn_id.sub continuousOn_const).inv₀ hne)
      rw [circleIntegral.integral_congr hr.le hlog,
        circleIntegral.integral_add hint (logDeriv_circleIntegrable hg hr.le hg0),
        circleIntegral.integral_sub_inv_of_mem_ball hab,
        ih (zeroCount g r) (by omega) hg hg0 rfl, ← hn, hcount]
      push_cast
      ring
    · push Not at hz
      have hclosed : ∀ z ∈ closedBall (0 : ℂ) r, f z ≠ 0 := by
        intro z hz'
        rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hz') with hlt | heq
        · exact hz z (by simpa using hlt)
        · exact h z (by simpa using heq)
      have hn0 : zeroCount f r = 0 := by
        rw [zeroCount_eq hf]
        refine finsum_eq_zero_of_forall_eq_zero fun z ↦ ?_
        by_cases hzb : z ∈ ball (0 : ℂ) r
        · rw [indicator_of_mem hzb]
          have : analyticOrderAt f z = 0 := analyticOrderAt_eq_zero.2 (Or.inr (hz z hzb))
          simp [analyticOrderNatAt, this]
        · exact indicator_of_notMem hzb _
      have hd : Differentiable ℂ (deriv f) := fun z ↦
        ((hf.analyticAt z).deriv).differentiableAt
      have hdiff : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ (logDeriv f) z :=
        fun z hz' ↦ (hd z).div (hf z) (hclosed z hz')
      rw [← hn, hn0]
      simp only [Nat.cast_zero, mul_zero]
      refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
        countable_empty (fun z hz' ↦ (hdiff z hz').continuousAt.continuousWithinAt) ?_
      intro z hz'
      exact hdiff z (ball_subset_closedBall hz'.1)

/-- Rouché's theorem for entire functions. -/
theorem rouche {Q g : ℂ → ℂ} (hQ : Differentiable ℂ Q) (hg : Differentiable ℂ g) {r : ℝ}
    (hr : 0 < r) (h : ∀ z ∈ sphere (0 : ℂ) r, ‖g z‖ < ‖Q z‖) :
    zeroCount (fun z ↦ Q z + g z) r = zeroCount Q r := by
  have hQ0 : ∀ z ∈ sphere (0 : ℂ) r, Q z ≠ 0 := fun z hz hz0 ↦ by
    have := h z hz
    rw [hz0, norm_zero] at this
    exact absurd this (not_lt.2 (norm_nonneg _))
  have hF0 : ∀ z ∈ sphere (0 : ℂ) r, Q z + g z ≠ 0 := fun z hz hz0 ↦ by
    have := h z hz
    rw [eq_neg_of_add_eq_zero_right hz0, norm_neg] at this
    exact lt_irrefl _ this
  set F := fun z ↦ Q z + g z with hF
  have hFd : Differentiable ℂ F := hQ.add hg
  have hzero : (∮ z in C(0, r), (logDeriv F z - logDeriv Q z)) = 0 := by
    refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt
      (f := fun z ↦ Complex.log (1 + g z / Q z)) hr.le fun z hz ↦ ?_
    have hQz := hQ0 z hz
    have hFz := hF0 z hz
    have hslit : 1 + g z / Q z ∈ slitPlane := by
      refine Or.inl ?_
      have h1 : ‖g z / Q z‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.2 hQz)]
        exact h z hz
      have h2 := abs_re_le_norm (g z / Q z)
      have h3 := neg_abs_le (g z / Q z).re
      rw [add_re, one_re]
      linarith
    have hder : HasDerivAt (fun z ↦ 1 + g z / Q z)
        ((deriv g z * Q z - g z * deriv Q z) / Q z ^ 2) z :=
      ((hg z).hasDerivAt.div (hQ z).hasDerivAt hQz).const_add 1
    have hlog := hder.clog hslit
    have heq : (deriv g z * Q z - g z * deriv Q z) / Q z ^ 2 / (1 + g z / Q z)
        = logDeriv F z - logDeriv Q z := by
      have hdF : deriv F z = deriv Q z + deriv g z := deriv_add (hQ z) (hg z)
      have hFz' : Q z + g z ≠ 0 := hFz
      rw [logDeriv_apply, logDeriv_apply, hdF]
      simp only [hF]
      field_simp
      ring
    rw [heq] at hlog
    exact hlog.hasDerivWithinAt
  rw [circleIntegral.integral_sub (logDeriv_circleIntegrable hFd hr.le hF0)
    (logDeriv_circleIntegrable hQ hr.le hQ0), sub_eq_zero,
    argument_principle hFd hr hF0, argument_principle hQ hr hQ0] at hzero
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  exact_mod_cast mul_left_cancel₀ h2 hzero

/-- A polynomial has at most `natDegree` zeros in a disc. -/
theorem zeroCount_polynomial_le (P : Polynomial ℂ) (hP : P ≠ 0) (r : ℝ) :
    zeroCount (fun z ↦ P.eval z) r ≤ P.natDegree := by
  have hd : Differentiable ℂ (fun z ↦ P.eval z) := P.differentiable
  have h0 : ∃ w, P.eval w ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (Polynomial.funext fun z ↦ by simp [h z])
  rw [zeroCount_eq hd]
  have hsub : Function.support ((ball (0 : ℂ) r).indicator (analyticOrderNatAt fun z ↦ P.eval z))
      ⊆ (P.roots.toFinset : Set ℂ) := by
    intro z hz
    rw [Function.mem_support] at hz
    have hzb : z ∈ ball (0 : ℂ) r := by
      by_contra h
      exact hz (indicator_of_notMem h _)
    rw [indicator_of_mem hzb] at hz
    have := apply_eq_zero_of_analyticOrderNatAt_ne_zero hz
    simpa [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def] using this
  rw [finsum_eq_sum_of_support_subset _ hsub]
  refine le_trans ?_ (Polynomial.card_roots' P)
  rw [← Multiset.toFinset_sum_count_eq P.roots]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  refine le_trans (indicator_le_self _ _ z) ?_
  rw [Polynomial.count_roots]
  -- the analytic order of a polynomial is at most its root multiplicity
  obtain ⟨Q, hPQ, hQz⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP z
  have hQ0 : Q.eval z ≠ 0 := by
    rw [Polynomial.dvd_iff_isRoot] at hQz
    exact hQz
  have han : AnalyticAt ℂ (fun z ↦ P.eval z) z := hd.analyticAt z
  have : analyticOrderAt (fun z ↦ P.eval z) z = (P.rootMultiplicity z : ℕ∞) := by
    rw [han.analyticOrderAt_eq_natCast]
    refine ⟨fun w ↦ Q.eval w, Q.differentiable.analyticAt z, hQ0, Eventually.of_forall fun w ↦ ?_⟩
    conv_lhs => rw [hPQ]
    simp
  simp [analyticOrderNatAt, this]

end Hayman
