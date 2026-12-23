/-
The definitions `aPointCount` and `UnboundedCountRatio` and the statement of `erdos_1116` are taken
from `FormalConjectures/ErdosProblems/1116.lean` of google-deepmind/formal-conjectures
(Copyright 2026 The Formal Conjectures Authors, Apache License 2.0). The proof is independent.
-/
import Hayman.ZeroCount
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Rat.Encodable

/-!
# Erdős Problem 1116 (JSP-000927)

There is an entire function `f` such that `limsup n(r,a) / n(r,b) = ∞` for all `a ≠ b`.

## The construction

`F z = ∑ₖ ρₖ ((z + zₖ) / (2 zₖ)) ^ Mₖ`, where `zₖ` solves `Pₖ₋₁ zₖ = cₖ` for the partial sum
`Pₖ₋₁`, `‖zₖ₊₁‖ ≥ 3/2 ‖zₖ‖`, the degrees `Mₖ` grow very fast and the discs `D(cₖ, ρₖ)` run through
a countable base, each infinitely often.

On the circle `‖z‖ = ‖zₖ‖` the `k`-th term has modulus close to `ρₖ` only near `zₖ`, where it winds
about `√Mₖ` times. There `Pₖ₋₁ ≈ cₖ`, so every `a` with `ρₖ/4 < ‖a - cₖ‖ < ρₖ/2` is taken about
`√Mₖ` times just inside the circle. A value `b` with `‖b - cₖ‖ > 2 ρₖ` is taken at most
`deg Pₖ₋₁ = Mₖ₋₁` times, by Rouché's theorem.
-/

open Metric Set Complex Filter Polynomial
open scoped Topology Real

namespace Erdos1116

/-- The number of roots of `f z = a` in the open disc of radius `r`, with multiplicity. -/
noncomputable def aPointCount (f : ℂ → ℂ) (r : ℝ) (a : ℂ) : ℕ :=
  ∑ᶠ z : ℂ,
    Int.toNat (MeromorphicOn.divisor (fun w ↦ f w - a) (Metric.ball (0 : ℂ) r) z)

/-- Division-free form of `limsup n(r,a) / n(r,b) = ∞`. -/
def UnboundedCountRatio (f : ℂ → ℂ) (a b : ℂ) : Prop :=
  ∀ M : ℕ, ∀ R : ℝ, ∃ r : ℝ, R < r ∧
    0 < aPointCount f r b ∧ M * aPointCount f r b < aPointCount f r a

lemma aPointCount_eq (f : ℂ → ℂ) (r : ℝ) (a : ℂ) :
    aPointCount f r a = Hayman.zeroCount (fun w ↦ f w - a) r := rfl

/-! ### The targets -/

/-- Decoding of a triple of rationals as a disc whose centre is not real. -/
noncomputable def disc (q : ℚ × ℚ × ℚ) : ℂ × ℝ :=
  if q.2.1 ≠ 0 ∧ 0 < q.2.2 then (⟨q.1, q.2.1⟩, q.2.2) else (I, 1)

/-- A fixed enumeration of the triples of rationals. -/
noncomputable def enum : ℕ → ℚ × ℚ × ℚ :=
  Classical.choose (exists_surjective_nat (ℚ × ℚ × ℚ))

lemma enum_surjective : Function.Surjective enum :=
  Classical.choose_spec (exists_surjective_nat (ℚ × ℚ × ℚ))

noncomputable def target (k : ℕ) : ℂ × ℝ :=
  disc (enum k.unpair.1)

noncomputable def cen (k : ℕ) : ℂ := (target k).1

noncomputable def rad (k : ℕ) : ℝ := (target k).2

lemma cen_im_ne (k : ℕ) : (cen k).im ≠ 0 := by
  unfold cen target disc
  split_ifs with h
  · simpa using h.1
  · simp

lemma rad_pos (k : ℕ) : 0 < rad k := by
  unfold rad target disc
  split_ifs with h
  · simpa using h.2
  · simp

/-- Any two distinct values are separated by infinitely many of the discs. -/
lemma exists_target {a b : ℂ} (hab : a ≠ b) (N : ℕ) :
    ∃ k ≥ N, rad k / 4 < ‖a - cen k‖ ∧ ‖a - cen k‖ < rad k / 2 ∧ 2 * rad k < ‖b - cen k‖ := by
  have hd : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  obtain ⟨ρ, hρ0, hρ⟩ := exists_rat_btwn (show (0 : ℝ) < ‖a - b‖ / 4 by positivity)
  have hρ0' : 0 < ρ := by exact_mod_cast hρ0
  -- a centre with rational coordinates in the annulus around `a`, off the real axis
  have hopen : IsOpen {c : ℂ | (ρ : ℝ) / 4 < ‖a - c‖ ∧ ‖a - c‖ < (ρ : ℝ) / 2 ∧ c.im ≠ 0} :=
    by
    have hn : Continuous fun c : ℂ ↦ ‖a - c‖ := by fun_prop
    have h1 : IsOpen {c : ℂ | (ρ : ℝ) / 4 < ‖a - c‖} := isOpen_lt continuous_const hn
    have h2 : IsOpen {c : ℂ | ‖a - c‖ < (ρ : ℝ) / 2} := isOpen_lt hn continuous_const
    have h3 : IsOpen {c : ℂ | c.im ≠ 0} := isOpen_ne_fun continuous_im continuous_const
    exact h1.inter (h2.inter h3)
  have hne : {c : ℂ | (ρ : ℝ) / 4 < ‖a - c‖ ∧ ‖a - c‖ < (ρ : ℝ) / 2 ∧ c.im ≠ 0}.Nonempty := by
    set t : ℝ := 3 * ρ / 8 with ht
    have ht0 : 0 < t := by positivity
    set s : ℝ := if 0 ≤ a.im then 1 else -1 with hs
    have hsn : |s| = 1 := by rw [hs]; split_ifs <;> simp
    refine ⟨a + (s * t : ℝ) * I, ?_⟩
    have hnorm : ‖a - (a + (s * t : ℝ) * I)‖ = t := by
      rw [sub_add_cancel_left, norm_neg, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_eq_abs, abs_mul, hsn, one_mul, abs_of_pos ht0]
    refine ⟨by rw [hnorm, ht]; linarith, by rw [hnorm, ht]; linarith, ?_⟩
    have him : (a + (s * t : ℝ) * I).im = a.im + s * t := by
      rw [add_im, mul_I_im, ofReal_re]
    rw [him, hs]
    split_ifs with h
    · exact ne_of_gt (by linarith)
    · exact ne_of_lt (by linarith [not_le.1 h])
  obtain ⟨c, hc⟩ : ∃ c : ℚ × ℚ, ((⟨c.1, c.2⟩ : ℂ)) ∈
      {c : ℂ | (ρ : ℝ) / 4 < ‖a - c‖ ∧ ‖a - c‖ < (ρ : ℝ) / 2 ∧ c.im ≠ 0} := by
    have hdense : DenseRange (fun q : ℚ × ℚ ↦ (⟨q.1, q.2⟩ : ℂ)) := by
      have h1 : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
        Rat.denseRange_cast.prodMap Rat.denseRange_cast
      have h2 := equivRealProdCLM.symm.surjective.denseRange.comp h1
        equivRealProdCLM.symm.continuous
      convert h2 using 1
      funext q
      apply Complex.ext <;> simp
    exact hdense.exists_mem_open hopen hne
  obtain ⟨h1, h2, h3⟩ := hc
  have h3' : c.2 ≠ 0 := by
    intro h
    exact h3 (by simp [h])
  obtain ⟨j, hj⟩ := enum_surjective (c.1, c.2, ρ)
  refine ⟨Nat.pair j N, Nat.right_le_pair j N, ?_⟩
  have htar : target (Nat.pair j N) = ((⟨c.1, c.2⟩ : ℂ), (ρ : ℝ)) := by
    unfold target
    rw [Nat.unpair_pair, hj]
    exact if_pos ⟨h3', hρ0'⟩
  have hc' : cen (Nat.pair j N) = ⟨c.1, c.2⟩ := by rw [cen, htar]
  have hr' : rad (Nat.pair j N) = ρ := by rw [rad, htar]
  rw [hc', hr']
  refine ⟨h1, h2, ?_⟩
  have h4 : ‖a - b‖ ≤ ‖a - ⟨c.1, c.2⟩‖ + ‖b - ⟨c.1, c.2⟩‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub a ⟨c.1, c.2⟩ b
    rwa [norm_sub_rev (⟨c.1, c.2⟩ : ℂ) b] at this
  linarith

attribute [irreducible] cen rad

/-! ### The terms -/

/-- The term `ρ ((X + z) / (2 z)) ^ M`. -/
noncomputable def term (ρ : ℝ) (z : ℂ) (M : ℕ) : ℂ[X] :=
  C (ρ : ℂ) * (C (2 * z)⁻¹ * (X + C z)) ^ M

lemma term_eval (ρ : ℝ) (z w : ℂ) (M : ℕ) :
    (term ρ z M).eval w = ρ * ((w + z) / (2 * z)) ^ M := by
  simp [term, div_eq_inv_mul]

lemma term_natDegree {ρ : ℝ} (hρ : ρ ≠ 0) {z : ℂ} (hz : z ≠ 0) (M : ℕ) :
    (term ρ z M).natDegree = M := by
  have h2 : (2 * z)⁻¹ ≠ 0 := by simp [hz]
  rw [term, natDegree_C_mul (by exact_mod_cast hρ), natDegree_pow, natDegree_C_mul h2,
    natDegree_X_add_C, mul_one]

lemma term_leadingCoeff (ρ : ℝ) (z : ℂ) (M : ℕ) :
    (term ρ z M).leadingCoeff = ρ * ((2 * z)⁻¹) ^ M := by
  rw [term, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow, leadingCoeff_mul, leadingCoeff_C,
    (monic_X_add_C z).leadingCoeff, mul_one]

lemma norm_term_eval {ρ : ℝ} (hρ : 0 < ρ) (z w : ℂ) (M : ℕ) :
    ‖(term ρ z M).eval w‖ = ρ * (‖w + z‖ / (2 * ‖z‖)) ^ M := by
  rw [term_eval, norm_mul, norm_pow, norm_div, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
  norm_num

/-! ### A large root -/

lemma norm_multiset_prod_le {s : Multiset ℂ} {R : ℝ} (h : ∀ x ∈ s, ‖x‖ ≤ R) :
    ‖s.prod‖ ≤ R ^ s.card := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hR : 0 ≤ R := le_trans (norm_nonneg _) ha
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul ha (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)) (norm_nonneg _) hR

/-- A polynomial whose value at `0` is large compared with its leading coefficient has a large
root. -/
lemma exists_large_root (P : ℂ[X]) {R : ℝ}
    (h : ‖P.leadingCoeff‖ * R ^ P.natDegree < ‖P.eval 0‖) :
    ∃ z : ℂ, P.eval z = 0 ∧ R ≤ ‖z‖ := by
  by_contra hc
  push Not at hc
  have hP : P ≠ 0 := by
    rintro rfl
    simp at h
  have hsp : P.Splits := IsAlgClosed.splits P
  have heval : P.eval 0 = P.leadingCoeff * (P.roots.map fun x ↦ 0 - x).prod :=
    hsp.eval_eq_prod_roots 0
  have hle : ‖(P.roots.map fun x ↦ 0 - x).prod‖ ≤ R ^ P.natDegree := by
    have := norm_multiset_prod_le (s := P.roots.map fun x ↦ 0 - x) (R := R) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      rw [zero_sub, norm_neg]
      exact (hc y ((mem_roots hP).1 hy)).le)
    rwa [Multiset.card_map, ← hsp.natDegree_eq_card_roots] at this
  rw [heval, norm_mul] at h
  exact absurd h (not_lt.2 (mul_le_mul_of_nonneg_left hle (norm_nonneg _)))

/-! ### The recursion -/

/-- What is remembered after stage `k`. -/
structure Stage where
  /-- partial sum -/
  P : ℂ[X]
  /-- the point where the `k`-th term has modulus `ρₖ` -/
  z : ℂ
  /-- degree of the `k`-th term -/
  M : ℕ
  /-- bound for all later terms -/
  β : ℝ

/-- The properties of a stage which the next step needs. -/
structure Ok (k : ℕ) (s : Stage) : Prop where
  z_norm : 1 ≤ ‖s.z‖
  natDegree : s.P.natDegree = s.M
  one_le : 1 ≤ s.M
  lead : s.P.leadingCoeff = rad k * ((2 * s.z)⁻¹) ^ s.M
  real : (s.P.eval 0).im = 0
  small : rad k * (3 / 4 : ℝ) ^ s.M < |(cen (k + 1)).im|
  β_pos : 0 < s.β

lemma tendsto_rad_mul_pow (ρ : ℝ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Tendsto (fun M : ℕ ↦ ρ * q ^ M) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul ρ

lemma eventually_rad_mul_pow_lt (ρ : ℝ) {q ε : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ρ * q ^ M < ε :=
  (tendsto_rad_mul_pow ρ h0 h1).eventually_lt_const hε

/-- A root for the next stage. -/
lemma exists_next_root {k : ℕ} {s : Stage} (hs : Ok k s) :
    ∃ z : ℂ, s.P.eval z = cen (k + 1) ∧ 3 / 2 * ‖s.z‖ ≤ ‖z‖ := by
  set Q := s.P - C (cen (k + 1)) with hQ
  have hdeg : Q.natDegree = s.M := by rw [hQ, natDegree_sub_C, hs.natDegree]
  have hz0 : 0 < ‖s.z‖ := lt_of_lt_of_le one_pos hs.z_norm
  have hlc : Q.leadingCoeff = s.P.leadingCoeff := by
    have h1 : 0 < s.P.natDegree := by rw [hs.natDegree]; exact hs.one_le
    rw [hQ, sub_eq_add_neg, ← C_neg, leadingCoeff_add_of_degree_lt']
    exact lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.1 h1)
  have h : ‖Q.leadingCoeff‖ * (3 / 2 * ‖s.z‖) ^ Q.natDegree < ‖Q.eval 0‖ := by
    have hL : ‖Q.leadingCoeff‖ * (3 / 2 * ‖s.z‖) ^ Q.natDegree = rad k * (3 / 4) ^ s.M := by
      rw [hlc, hs.lead, hdeg, norm_mul, norm_pow, norm_inv, norm_mul, norm_real,
        Real.norm_of_nonneg (rad_pos k).le, mul_assoc, ← mul_pow]
      congr 2
      rw [RCLike.norm_ofNat]
      field_simp
      ring
    have hR : |(cen (k + 1)).im| ≤ ‖Q.eval 0‖ := by
      refine le_trans (le_of_eq ?_) (abs_im_le_norm _)
      simp [hQ, hs.real]
    rw [hL]
    exact lt_of_lt_of_le hs.small hR
  obtain ⟨z, hz, hR⟩ := exists_large_root Q h
  exact ⟨z, by simpa [hQ, sub_eq_zero] using hz, hR⟩

noncomputable def nextZ (k : ℕ) (s : Stage) : ℂ :=
  Classical.epsilon fun z ↦ s.P.eval z = cen (k + 1) ∧ 3 / 2 * ‖s.z‖ ≤ ‖z‖

lemma nextZ_spec {k : ℕ} {s : Stage} (hs : Ok k s) :
    s.P.eval (nextZ k s) = cen (k + 1) ∧ 3 / 2 * ‖s.z‖ ≤ ‖nextZ k s‖ :=
  Classical.epsilon_spec (exists_next_root hs)

/-- The window: a disc round the new point on which the partial sum is close to the new centre. -/
def IsWindow (k : ℕ) (s : Stage) (δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ ‖nextZ k s‖ / 4 ∧
    ∀ w : ℂ, ‖w - nextZ k s‖ ≤ δ → ‖s.P.eval w - cen (k + 1)‖ ≤ rad (k + 1) / 128

lemma exists_window {k : ℕ} {s : Stage} (hs : Ok k s) : ∃ δ, IsWindow k s δ := by
  have hz := (nextZ_spec hs).2
  have hz0 : 0 < ‖nextZ k s‖ := by linarith [hs.z_norm]
  have hcont : ContinuousAt (fun w ↦ s.P.eval w) (nextZ k s) := (Polynomial.continuous s.P).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨d, hd, h⟩ := hcont (rad (k + 1) / 128) (by have := rad_pos (k + 1); positivity)
  refine ⟨min (d / 2) (‖nextZ k s‖ / 4), lt_min (by positivity) (by positivity),
    min_le_right _ _, fun w hw ↦ ?_⟩
  have hwd : dist w (nextZ k s) < d := by
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (le_trans hw (min_le_left _ _)) (by linarith)
  have := (h hwd).le
  rwa [dist_eq_norm, (nextZ_spec hs).1] at this

noncomputable def window (k : ℕ) (s : Stage) : ℝ := Classical.epsilon (IsWindow k s)

lemma window_spec {k : ℕ} {s : Stage} (hs : Ok k s) : IsWindow k s (window k s) :=
  Classical.epsilon_spec (exists_window hs)

/-- Lower bound for the previous partial sum away from its zeros, as a function of the new degree. -/
noncomputable def margin (k : ℕ) (s : Stage) (M : ℕ) : ℝ :=
  ‖s.P.leadingCoeff‖ * (‖nextZ k s‖ / (16 * M * (s.M + 1))) ^ s.M

/-- The number of roots found on each side of the centre of the window. -/
def half (M : ℕ) : ℕ := Nat.sqrt M / 40

/-- Everything required of the new degree `M`. -/
structure Good (k : ℕ) (s : Stage) (M : ℕ) : Prop where
  lt : s.M < M
  later : rad (k + 1) * (11 / 12 : ℝ) ^ M ≤ s.β / 2
  small : rad (k + 1) * (3 / 4 : ℝ) ^ M < |(cen (k + 2)).im|
  big : 57600 ≤ M
  many : (k + 1) * (s.M + 1) ≤ half M
  fits : 4 * ‖nextZ k s‖ * (7 * half M + 6) ≤ window k s * M
  outside : rad (k + 1) * √(1 - window k s ^ 2 / (4 * ‖nextZ k s‖ ^ 2)) ^ M < margin k s M / 2

lemma tendsto_half : Tendsto half atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b ↦ ⟨(40 * b) * (40 * b), fun M hM ↦ ?_⟩
  unfold half
  have : 40 * b ≤ Nat.sqrt M := Nat.le_sqrt.2 hM
  omega

lemma margin_pos {k : ℕ} {s : Stage} (hs : Ok k s) {M : ℕ} (hM : 0 < M) : 0 < margin k s M := by
  have hz := (nextZ_spec hs).2
  have hz0 : 0 < ‖nextZ k s‖ := by linarith [hs.z_norm]
  have hlc : s.P.leadingCoeff ≠ 0 := by
    rw [leadingCoeff_ne_zero]
    intro h
    have := hs.natDegree
    rw [h, natDegree_zero] at this
    have := hs.one_le
    omega
  have : 0 < (M : ℝ) := by exact_mod_cast hM
  have := norm_pos_iff.2 hlc
  unfold margin
  positivity

lemma eventually_good {k : ℕ} {s : Stage} (hs : Ok k s) : ∀ᶠ M in atTop, Good k s M := by
  have hz := (nextZ_spec hs).2
  have hz0 : 0 < ‖nextZ k s‖ := by linarith [hs.z_norm]
  obtain ⟨hδ0, hδ, _⟩ := window_spec hs
  set r := ‖nextZ k s‖ with hr
  set δ := window k s with hδd
  have h1 : ∀ᶠ M in atTop, s.M < M := eventually_gt_atTop _
  have h2 : ∀ᶠ M in atTop, rad (k + 1) * (11 / 12 : ℝ) ^ M ≤ s.β / 2 :=
    (eventually_rad_mul_pow_lt _ (by norm_num) (by norm_num) (half_pos hs.β_pos)).mono
      fun _ h ↦ h.le
  have h3 : ∀ᶠ M in atTop, rad (k + 1) * (3 / 4 : ℝ) ^ M < |(cen (k + 2)).im| :=
    eventually_rad_mul_pow_lt _ (by norm_num) (by norm_num) (abs_pos.2 (cen_im_ne _))
  have h4 : ∀ᶠ M : ℕ in atTop, 57600 ≤ M := eventually_ge_atTop _
  have h5 : ∀ᶠ M in atTop, (k + 1) * (s.M + 1) ≤ half M := tendsto_half.eventually_ge_atTop _
  have h6 : ∀ᶠ M : ℕ in atTop, (4 * r / (5 * δ)) ^ 2 ≤ (M : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have h7 : ∀ᶠ M : ℕ in atTop,
      rad (k + 1) * √(1 - δ ^ 2 / (4 * r ^ 2)) ^ M < margin k s M / 2 := by
    set q := √(1 - δ ^ 2 / (4 * r ^ 2)) with hq
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have hq1 : q < 1 := by
      rw [hq, Real.sqrt_lt' one_pos, one_pow, sub_lt_self_iff]
      positivity
    have hlc : 0 < ‖s.P.leadingCoeff‖ := by
      rw [norm_pos_iff, hs.lead]
      have : s.z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le one_pos hs.z_norm)
      simp [this, (rad_pos k).ne']
    set C₀ := ‖s.P.leadingCoeff‖ * (r / (16 * (s.M + 1))) ^ s.M with hC₀
    have hC₀0 : 0 < C₀ := by positivity
    have ht : Tendsto (fun M : ℕ ↦ rad (k + 1) * ((M : ℝ) ^ s.M * q ^ M)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_const_mul_const_pow_of_lt_one s.M hq0 hq1).const_mul (rad (k + 1))
    filter_upwards [ht.eventually_lt_const (half_pos hC₀0), eventually_gt_atTop 0] with M hM hM0
    have hM' : 0 < (M : ℝ) := by exact_mod_cast hM0
    have hm : margin k s M = C₀ / (M : ℝ) ^ s.M := by
      rw [hC₀, margin, ← hr, mul_div_assoc, ← div_pow]
      congr 2
      field_simp
    rw [hm, div_div, mul_comm ((M : ℝ) ^ s.M), ← div_div, lt_div_iff₀ (pow_pos hM' _)]
    calc rad (k + 1) * q ^ M * (M : ℝ) ^ s.M
        = rad (k + 1) * ((M : ℝ) ^ s.M * q ^ M) := by ring
      _ < C₀ / 2 := hM
  filter_upwards [h1, h2, h3, h4, h5, h6, h7] with M h1 h2 h3 h4 h5 h6 h7
  refine ⟨h1, h2, h3, h4, h5, ?_, h7⟩
  have hM : (57600 : ℝ) ≤ M := by exact_mod_cast h4
  have hsq : ((half M : ℕ) : ℝ) * 40 ≤ √M := by
    have h8 : half M * 40 ≤ Nat.sqrt M := Nat.div_mul_le_self _ _
    refine le_trans ?_ (Real.nat_sqrt_le_real_sqrt (a := M))
    exact_mod_cast h8
  have h240 : (240 : ℝ) ≤ √M := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    calc (240 : ℝ) ^ 2 = 57600 := by norm_num
      _ ≤ M := hM
  have h9 : (7 : ℝ) * half M + 6 ≤ √M / 5 := by
    linarith
  have h10 : 4 * r / (5 * δ) ≤ √M := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact h6
  rw [div_le_iff₀ (by positivity)] at h10
  have h11 : √(M : ℝ) * √M = M := Real.mul_self_sqrt (by positivity)
  calc 4 * r * (7 * (half M : ℝ) + 6) ≤ 4 * r * (√M / 5) := by gcongr
    _ = (4 * r) * √M / 5 := by ring
    _ ≤ (√M * (5 * δ)) * √M / 5 := by gcongr
    _ = δ * M := by
      rw [show √(M : ℝ) * (5 * δ) * √M / 5 = δ * (√M * √M) by ring, h11]

noncomputable def nextM (k : ℕ) (s : Stage) : ℕ := Classical.epsilon (Good k s)

lemma nextM_good {k : ℕ} {s : Stage} (hs : Ok k s) : Good k s (nextM k s) :=
  Classical.epsilon_spec (eventually_good hs).exists

/-- One step of the construction. -/
noncomputable def step (k : ℕ) (s : Stage) : Stage where
  P := s.P + term (rad (k + 1)) (nextZ k s) (nextM k s)
  z := nextZ k s
  M := nextM k s
  β := min (s.β / 2) (min (margin k s (nextM k s) / 4) (rad (k + 1) / 128))

lemma step_ok {k : ℕ} {s : Stage} (hs : Ok k s) : Ok (k + 1) (step k s) := by
  have hg := nextM_good hs
  have hz := (nextZ_spec hs).2
  have hz1 : 1 ≤ ‖nextZ k s‖ := by linarith [hs.z_norm]
  have hz0 : nextZ k s ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le one_pos hz1)
  have hM0 : 0 < nextM k s := lt_of_le_of_lt (Nat.zero_le _) hg.lt
  have hdeg : (term (rad (k + 1)) (nextZ k s) (nextM k s)).natDegree = nextM k s :=
    term_natDegree (rad_pos _).ne' hz0 _
  have hlt : s.P.natDegree < (term (rad (k + 1)) (nextZ k s) (nextM k s)).natDegree := by
    rw [hdeg, hs.natDegree]; exact hg.lt
  refine ⟨hz1, ?_, hM0, ?_, ?_, hg.small, ?_⟩
  · exact (natDegree_add_eq_right_of_natDegree_lt hlt).trans hdeg
  · exact (leadingCoeff_add_of_degree_lt (degree_lt_degree hlt)).trans (term_leadingCoeff _ _ _)
  · have h2 : (0 + nextZ k s) / (2 * nextZ k s) = ((2⁻¹ : ℝ) : ℂ) := by
      push_cast
      field_simp
      ring
    change ((s.P + term (rad (k + 1)) (nextZ k s) (nextM k s)).eval 0).im = 0
    rw [eval_add, add_im, hs.real, term_eval, h2, ← ofReal_pow, ← ofReal_mul, ofReal_im, add_zero]
  · change 0 < min (s.β / 2) (min (margin k s (nextM k s) / 4) (rad (k + 1) / 128))
    exact lt_min (half_pos hs.β_pos)
      (lt_min (by have := margin_pos hs hM0; positivity) (by have := rad_pos (k + 1); positivity))

/-- Degree of the first term. -/
noncomputable def M₀ : ℕ :=
  Classical.epsilon fun M ↦ 1 ≤ M ∧ rad 0 * (3 / 4 : ℝ) ^ M < |(cen 1).im|

lemma M₀_spec : 1 ≤ M₀ ∧ rad 0 * (3 / 4 : ℝ) ^ M₀ < |(cen 1).im| :=
  Classical.epsilon_spec ((eventually_ge_atTop 1).and
    (eventually_rad_mul_pow_lt _ (by norm_num) (by norm_num) (abs_pos.2 (cen_im_ne _)))).exists

noncomputable def stage : ℕ → Stage
  | 0 => ⟨term (rad 0) 1 M₀, 1, M₀, 1⟩
  | k + 1 => step k (stage k)

lemma stage_ok : ∀ k, Ok k (stage k)
  | 0 => by
    refine ⟨by simp [stage], term_natDegree (rad_pos _).ne' one_ne_zero _, M₀_spec.1,
      term_leadingCoeff _ _ _, ?_, M₀_spec.2, one_pos⟩
    have h2 : (0 + 1) / (2 * 1 : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by
      push_cast
      ring
    change ((term (rad 0) 1 M₀).eval 0).im = 0
    rw [term_eval, h2, ← ofReal_pow, ← ofReal_mul, ofReal_im]
  | k + 1 => step_ok (stage_ok k)

/-! ### The function -/

/-- The `k`-th term as a function. -/
noncomputable def h (k : ℕ) (w : ℂ) : ℂ := (term (rad k) (stage k).z (stage k).M).eval w

noncomputable def F (w : ℂ) : ℂ := ∑' k, h k w

lemma z_grow (k : ℕ) : 3 / 2 * ‖(stage k).z‖ ≤ ‖(stage (k + 1)).z‖ :=
  (nextZ_spec (stage_ok k)).2

lemma z_grow_lt {j k : ℕ} (hjk : j < k) : 3 / 2 * ‖(stage j).z‖ ≤ ‖(stage k).z‖ := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with hlt | rfl
    · have := ih hlt
      have := z_grow k
      have := (stage_ok k).z_norm
      linarith
    · exact z_grow _

lemma z_ge_pow (k : ℕ) : (3 / 2 : ℝ) ^ k ≤ ‖(stage k).z‖ := by
  induction k with
  | zero => simp [stage]
  | succ k ih =>
    rw [pow_succ']
    exact le_trans (mul_le_mul_of_nonneg_left ih (by norm_num)) (z_grow k)

lemma β_le (j m : ℕ) : (stage (j + m)).β ≤ (stage j).β * (1 / 2) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (stage (j + m + 1)).β ≤ (stage (j + m)).β / 2 := min_le_left _ _
    rw [← add_assoc, pow_succ]
    linarith

/-- The bound for later terms. -/
lemma norm_h_later {j m : ℕ} {w : ℂ} (hw : ‖w‖ ≤ 5 / 4 * ‖(stage j).z‖) :
    ‖h (j + m + 1) w‖ ≤ (stage j).β * (1 / 2) ^ (m + 1) := by
  set k := j + m with hk
  have hr := z_grow_lt (show j < k + 1 by omega)
  have hr0 : 0 < ‖(stage (k + 1)).z‖ := lt_of_lt_of_le one_pos (stage_ok _).z_norm
  have hg := nextM_good (stage_ok k)
  have h1 : ‖h (k + 1) w‖ ≤ rad (k + 1) * (11 / 12) ^ (stage (k + 1)).M := by
    unfold h
    rw [norm_term_eval (rad_pos _)]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (rad_pos _).le
    rw [div_le_iff₀ (by positivity)]
    have := norm_add_le w (stage (k + 1)).z
    linarith
  have h2 : rad (k + 1) * (11 / 12 : ℝ) ^ (stage (k + 1)).M ≤ (stage k).β / 2 := hg.later
  have h3 := β_le j m
  rw [← hk] at h3
  rw [pow_succ]
  linarith

lemma β_zero : (stage 0).β = 1 := rfl

lemma norm_h_bound {R : ℝ} {n : ℕ} (hn : R ≤ ‖(stage n).z‖) (m : ℕ) {w : ℂ} (hw : ‖w‖ ≤ R) :
    ‖h (m + (n + 1)) w‖ ≤ (1 / 2) ^ (m + 1) := by
  have h1 : ‖w‖ ≤ 5 / 4 * ‖(stage (n + m)).z‖ := by
    have h2 : ‖(stage n).z‖ ≤ ‖(stage (n + m)).z‖ := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · simp [hm]
      · have := z_grow_lt (show n < n + m by omega)
        have := norm_nonneg (stage n).z
        linarith
    have := norm_nonneg (stage (n + m)).z
    linarith
  have h3 := norm_h_later (j := n + m) (m := 0) h1
  rw [show n + m + 0 + 1 = m + (n + 1) by omega, zero_add, pow_one] at h3
  have h4 : (stage (n + m)).β ≤ (1 / 2) ^ (n + m) := by
    have := β_le 0 (n + m)
    rwa [zero_add, β_zero, one_mul] at this
  have h5 : (1 / 2 : ℝ) ^ (n + m) ≤ (1 / 2) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [pow_succ]
  linarith

lemma exists_radius (R : ℝ) : ∃ n, R ≤ ‖(stage n).z‖ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R (show (1 : ℝ) < 3 / 2 by norm_num)
  exact ⟨n, le_trans hn.le (z_ge_pow n)⟩

lemma summable_half : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1) := by
  simp_rw [pow_succ]
  exact summable_geometric_two.mul_right _

lemma summable_h (w : ℂ) : Summable fun k ↦ h k w := by
  obtain ⟨n, hn⟩ := exists_radius ‖w‖
  rw [← summable_nat_add_iff (n + 1)]
  exact Summable.of_norm_bounded summable_half fun m ↦ norm_h_bound hn m le_rfl

lemma differentiable_h (k : ℕ) : Differentiable ℂ (h k) := Polynomial.differentiable _

lemma differentiable_tail {R : ℝ} {n : ℕ} (hn : R ≤ ‖(stage n).z‖) :
    DifferentiableOn ℂ (fun w ↦ ∑' m, h (m + (n + 1)) w) (ball 0 R) :=
  differentiableOn_tsum_of_summable_norm summable_half
    (fun _ ↦ (differentiable_h _).differentiableOn) isOpen_ball
    fun m w hw ↦ norm_h_bound hn m (mem_ball_zero_iff.1 hw).le

lemma F_split (n : ℕ) (w : ℂ) :
    F w = (∑ k ∈ Finset.range n, h k w) + ∑' m, h (m + n) w :=
  ((summable_h w).sum_add_tsum_nat_add n).symm

lemma differentiable_F : Differentiable ℂ F := by
  intro w
  obtain ⟨n, hn⟩ := exists_radius (‖w‖ + 1)
  have h1 : DifferentiableOn ℂ F (ball 0 (‖w‖ + 1)) := by
    have h2 : F = fun w ↦ (∑ k ∈ Finset.range (n + 1), h k w) + ∑' m, h (m + (n + 1)) w :=
      funext fun w ↦ F_split _ w
    rw [h2]
    exact (DifferentiableOn.fun_sum fun k _ ↦ (differentiable_h k).differentiableOn).add
      (differentiable_tail hn)
  exact h1.differentiableAt (isOpen_ball.mem_nhds (by simp))

lemma stage_P (n : ℕ) (w : ℂ) : (stage n).P.eval w = ∑ k ∈ Finset.range (n + 1), h k w := by
  induction n with
  | zero => simp [stage, h]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact eval_add

/-- The sum of the terms after stage `n`. -/
noncomputable def T (n : ℕ) (w : ℂ) : ℂ := F w - (stage n).P.eval w

lemma T_eq (n : ℕ) (w : ℂ) : T n w = ∑' m, h (m + (n + 1)) w := by
  rw [T, stage_P, F_split (n + 1)]
  ring

lemma differentiable_T (n : ℕ) : Differentiable ℂ (T n) :=
  differentiable_F.sub (Polynomial.differentiable _)

lemma norm_T_le (n : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 5 / 4 * ‖(stage n).z‖) :
    ‖T n w‖ ≤ (stage n).β := by
  rw [T_eq]
  have hsum : HasSum (fun m : ℕ ↦ (stage n).β * (1 / 2) ^ (m + 1)) (stage n).β := by
    have h1 := (hasSum_geometric_two.mul_right (1 / 2 : ℝ)).mul_left (stage n).β
    simp_rw [← pow_succ] at h1
    simpa using h1
  refine tsum_of_norm_bounded hsum fun m ↦ ?_
  have := norm_h_later (j := n) (m := m) hw
  rwa [show n + m + 1 = m + (n + 1) by omega] at this

/-! ### Many roots near the window -/

/-- A zero of `exp s - Q s` near a logarithm of `α`, when `Q` is close to the constant `α`. -/
lemma exists_exp_eq {Q : ℂ → ℂ} {α lam : ℂ} (hα : exp lam = α) (hα4 : 1 / 4 ≤ ‖α‖)
    (hQ : DifferentiableOn ℂ Q (closedBall lam (1 / 2)))
    (hQα : ∀ s ∈ closedBall lam (1 / 2), ‖Q s - α‖ ≤ 1 / 64) :
    ∃ s ∈ closedBall lam (1 / 2), exp s = Q s := by
  by_contra hc
  push Not at hc
  set G := fun s ↦ exp s - Q s with hG
  have hG0 : ∀ s ∈ closedBall lam (1 / 2), G s ≠ 0 := fun s hs ↦ sub_ne_zero.2 (hc s hs)
  have hGd : DifferentiableOn ℂ G (closedBall lam (1 / 2)) :=
    differentiable_exp.differentiableOn.sub hQ
  have hinv : DiffContOnCl ℂ (fun s ↦ (G s)⁻¹) (ball lam (1 / 2)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball lam (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    exact hGd.inv hG0
  have hfront : ∀ s ∈ frontier (ball lam (1 / 2)), ‖(G s)⁻¹‖ ≤ 64 / 3 := by
    intro s hs
    rw [frontier_ball lam (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hs
    have hs' : ‖s - lam‖ = 1 / 2 := by rwa [mem_sphere_iff_norm] at hs
    have h1 : 1 / 4 ≤ ‖exp (s - lam) - 1‖ := by
      have h2 := norm_exp_sub_one_sub_id_le (x := s - lam) (by rw [hs']; norm_num)
      rw [hs'] at h2
      have h3 := norm_sub_norm_le (s - lam) (exp (s - lam) - 1)
      rw [hs', norm_sub_rev (s - lam)] at h3
      nlinarith
    have h4 : 1 / 16 ≤ ‖exp s - α‖ := by
      have h5 : exp s - α = α * (exp (s - lam) - 1) := by
        rw [← hα, mul_sub, mul_one, ← exp_add, add_sub_cancel]
      rw [h5, norm_mul]
      nlinarith
    have h6 : 3 / 64 ≤ ‖G s‖ := by
      have h7 := hQα s (sphere_subset_closedBall hs)
      have h8 := norm_sub_norm_le (exp s - α) (Q s - α)
      rw [sub_sub_sub_cancel_right] at h8
      change 3 / 64 ≤ ‖exp s - Q s‖
      linarith
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv hfront
    (subset_closure (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))
  have hc0 : lam ∈ closedBall lam (1 / 2) := mem_closedBall_self (by norm_num)
  have h9 : ‖G lam‖ ≤ 1 / 64 := by
    change ‖exp lam - Q lam‖ ≤ 1 / 64
    rw [hα, norm_sub_rev]
    exact hQα lam hc0
  have h10 : 0 < ‖G lam‖ := norm_pos_iff.2 (hG0 lam hc0)
  rw [norm_inv] at hmax
  have h11 : (1 / 64 : ℝ)⁻¹ ≤ ‖G lam‖⁻¹ := inv_anti₀ h10 h9
  norm_num at h11 hmax
  linarith

/-- The point `2 e^(s/M) - 1` lies inside the disc of radius `1 - 1/(4M)`. -/
lemma norm_two_exp_sub_one {M : ℕ} {J : ℕ} (hM : 57600 ≤ M) (hJ : (J : ℝ) * 40 ≤ √M) {s : ℂ}
    (hre : s.re ≤ -(19 / 100)) (hre' : -2 ≤ s.re) (him : |s.im| ≤ 7 * J + 4) :
    ‖2 * exp (s / M) - 1‖ ≤ 1 - 1 / (4 * M) := by
  have hM' : (57600 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  set x := s.re / M with hx
  set y := s.im / M with hy
  have hxy : s / M = x + y * I := by
    apply Complex.ext <;> simp [hx, hy, Complex.div_natCast_re, Complex.div_natCast_im]
  have hsq : ‖2 * exp (s / M) - 1‖ ^ 2
      = (2 * Real.exp x - 1) ^ 2 + 4 * Real.exp x * (1 - Real.cos y) := by
    have h1 : (2 * exp (s / M) - 1).re = 2 * (Real.exp x * Real.cos y) - 1 := by
      rw [hxy]
      simp [exp_re]
    have h2 : (2 * exp (s / M) - 1).im = 2 * (Real.exp x * Real.sin y) := by
      rw [hxy]
      simp [exp_im]
    rw [← normSq_eq_norm_sq, normSq_apply, h1, h2]
    have := Real.sin_sq_add_cos_sq y
    linear_combination (4 * Real.exp x ^ 2) * this
  have hxM : x * M = s.re := by rw [hx]; field_simp
  have hx1 : x ≤ -(19 / 100) / M := by
    rw [le_div_iff₀ hM0, hxM]; exact hre
  have hx2 : -2 / M ≤ x := by
    rw [div_le_iff₀ hM0, hxM]; exact hre'
  have hx0 : x ≤ 0 := le_trans hx1 (by
    rw [div_nonpos_iff]; exact Or.inr ⟨by norm_num, hM0.le⟩)
  have hx3 : -(1 / 20) ≤ x := by
    refine le_trans ?_ hx2
    rw [le_div_iff₀ hM0]; linarith
  have hexp1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 hx0
  have hexp2 : Real.exp x ≤ 1 + x + x ^ 2 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_le]; constructor <;> linarith)
    have := le_abs_self (Real.exp x - 1 - x)
    linarith
  have hexp3 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hA : (2 * Real.exp x - 1) ^ 2 ≤ 1 + 18 / 5 * x := by
    have h1 : 0 ≤ 2 * Real.exp x - 1 := by linarith
    have h2 : 2 * Real.exp x - 1 ≤ 1 + 19 / 10 * x := by nlinarith
    have h3 := pow_le_pow_left₀ h1 h2 2
    nlinarith
  have hB : 4 * Real.exp x * (1 - Real.cos y) ≤ 2 * y ^ 2 := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := y)
    have h2 := Real.cos_le_one y
    nlinarith [Real.exp_pos x]
  have hsqM : (240 : ℝ) ≤ √M := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    calc (240 : ℝ) ^ 2 = 57600 := by norm_num
      _ ≤ M := hM'
  have him' : |s.im| ≤ √M / 5 := le_trans him (by linarith)
  have hy2 : 2 * y ^ 2 ≤ 2 / 25 / M := by
    have h1 : s.im ^ 2 ≤ M / 25 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) him' 2
      rw [sq_abs, div_pow, Real.sq_sqrt hM0.le] at h2
      linarith
    rw [hy, div_pow]
    rw [show 2 / 25 / (M : ℝ) = 2 * ((M / 25) / M ^ 2) by field_simp]
    gcongr
  have hfin : ‖2 * exp (s / M) - 1‖ ^ 2 ≤ (1 - 1 / (4 * M)) ^ 2 := by
    have h1 : (18 / 5 : ℝ) * x ≤ -(684 / 1000) / M := by
      have := mul_le_mul_of_nonneg_left hx1 (show (0 : ℝ) ≤ 18 / 5 by norm_num)
      refine le_trans this (le_of_eq ?_)
      ring
    have h2 : (1 : ℝ) + -(684 / 1000) / M + 2 / 25 / M ≤ (1 - 1 / (4 * M)) ^ 2 := by
      have h3 : (1 - 1 / (4 * (M : ℝ))) ^ 2 = 1 + -(1 / 2) / M + (1 / (4 * M)) ^ 2 := by
        field_simp
        ring
      have h4 : -(684 / 1000 : ℝ) / M + 2 / 25 / M ≤ -(1 / 2) / M := by
        rw [← add_div]
        gcongr
        norm_num
      have := sq_nonneg (1 / (4 * (M : ℝ)))
      linarith
    rw [hsq]
    linarith
  have hnn : (0 : ℝ) ≤ 1 - 1 / (4 * M) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  exact le_of_sq_le_sq hfin hnn

/-- Every value in the annulus of the `(k+1)`-st disc is taken many times just inside the circle. -/
theorem many_roots (k : ℕ) {a : ℂ} (ha1 : rad (k + 1) / 4 < ‖a - cen (k + 1)‖)
    (ha2 : ‖a - cen (k + 1)‖ < rad (k + 1) / 2) :
    ∃ S : Finset ℂ, 2 * half (stage (k + 1)).M + 1 ≤ S.card ∧
      ∀ z ∈ S, F z = a ∧
        ‖z‖ ≤ ‖(stage (k + 1)).z‖ * (1 - 1 / (4 * (stage (k + 1)).M)) := by
  have hs := stage_ok k
  have hg : Good k (stage k) (nextM k (stage k)) := nextM_good hs
  have hw := window_spec hs
  set M := nextM k (stage k) with hMd
  set zk := nextZ k (stage k) with hzk
  set ρ := rad (k + 1) with hρd
  set c := cen (k + 1) with hcd
  set δ := window k (stage k) with hδd
  have hzM : (stage (k + 1)).z = zk := rfl
  have hMM : (stage (k + 1)).M = M := rfl
  rw [hzM, hMM]
  set J := half M with hJd
  have hρ : 0 < ρ := rad_pos _
  have hz0 : 0 < ‖zk‖ := by
    have := (nextZ_spec hs).2
    have := hs.z_norm
    rw [hzk]; linarith
  have hzk0 : zk ≠ 0 := norm_pos_iff.1 hz0
  have hMbig : 57600 ≤ M := hg.big
  have hM0 : (0 : ℝ) < M := by
    have : (57600 : ℝ) ≤ M := by exact_mod_cast hMbig
    linarith
  have hJsq : (J : ℝ) * 40 ≤ √M := by
    have h1 : J * 40 ≤ Nat.sqrt M := Nat.div_mul_le_self _ _
    exact le_trans (by exact_mod_cast h1) (Real.nat_sqrt_le_real_sqrt (a := M))
  set α := (a - c) / ρ with hα
  have hαn : ‖α‖ = ‖a - c‖ / ρ := by rw [hα, norm_div, norm_real, Real.norm_of_nonneg hρ.le]
  have hα1 : 1 / 4 < ‖α‖ := by rw [hαn, lt_div_iff₀ hρ]; linarith
  have hα2 : ‖α‖ < 1 / 2 := by rw [hαn, div_lt_iff₀ hρ]; linarith
  have hα0 : α ≠ 0 := norm_pos_iff.1 (by linarith)
  have hlog1 : (log α).re ≤ -(69 / 100) := by
    rw [log_re]
    have h1 := Real.log_le_log (by linarith : 0 < ‖α‖) hα2.le
    have h2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have := Real.log_two_gt_d9
    linarith
  have hlog2 : -(139 / 100) ≤ (log α).re := by
    rw [log_re]
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 4) hα1.le
    have h2 : Real.log (1 / 4) = -(2 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_lt_d9
    linarith
  have harg : |(log α).im| ≤ π := by
    rw [log_im]; exact abs_arg_le_pi _
  -- the change of variable
  set ζ := fun s : ℂ ↦ zk * (2 * exp (s / M) - 1) with hζ
  have key : ∀ j : ℤ, |j| ≤ J → ∃ s : ℂ,
      ‖s - (log α + j * (2 * π * I))‖ ≤ 1 / 2 ∧ F (ζ s) = a ∧
        ‖ζ s‖ ≤ ‖zk‖ * (1 - 1 / (4 * M)) ∧ |s.im| ≤ 7 * J + 4 := by
    intro j hj
    set lam := log α + j * (2 * π * I) with hlam
    have hjR : |(j : ℝ)| ≤ J := by exact_mod_cast hj
    have hlre : lam.re = (log α).re := by simp [hlam]
    have hlim : lam.im = (log α).im + j * (2 * π) := by simp [hlam]
    have hlim' : |lam.im| ≤ π + J * (2 * π) := by
      rw [hlim]
      refine le_trans (abs_add_le _ _) (add_le_add harg ?_)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      gcongr
    have hball : ∀ s ∈ closedBall lam (1 / 2),
        s.re ≤ -(19 / 100) ∧ -2 ≤ s.re ∧ |s.im| ≤ 7 * J + 4 ∧ ‖s‖ ≤ 7 * J + 6 := by
      intro s hs'
      rw [mem_closedBall_iff_norm] at hs'
      have h1 := le_trans (abs_re_le_norm (s - lam)) hs'
      have h2 := le_trans (abs_im_le_norm (s - lam)) hs'
      rw [sub_re, abs_le] at h1
      rw [sub_im] at h2
      have h3 : |s.im| ≤ 7 * J + 4 := by
        have h4 := abs_sub_abs_le_abs_sub s.im lam.im
        have h5 := Real.pi_lt_d2
        have h6 : (J : ℝ) * (2 * π) ≤ J * 7 := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have h7 : s.re ≤ -(19 / 100) := by rw [hlre] at h1; linarith
      have h8 : -2 ≤ s.re := by rw [hlre] at h1; linarith
      refine ⟨h7, h8, h3, le_trans (norm_le_abs_re_add_abs_im s) ?_⟩
      have h9 : |s.re| ≤ 2 := abs_le.2 ⟨h8, by linarith⟩
      linarith
    have hζz : ∀ s ∈ closedBall lam (1 / 2), ‖ζ s - zk‖ ≤ δ := by
      intro s hs'
      have h1 := (hball s hs').2.2.2
      have h2 : ‖s / M‖ = ‖s‖ / M := by rw [norm_div, RCLike.norm_natCast]
      have h3 : ‖s / M‖ ≤ 1 := by
        rw [h2, div_le_one hM0]
        have h4 : √(M : ℝ) ≤ M := by
          have h5 : (1 : ℝ) ≤ M := by
            have : (57600 : ℝ) ≤ M := by exact_mod_cast hMbig
            linarith
          exact Real.sqrt_le_left (by positivity) |>.2 (by nlinarith)
        have h6 : (240 : ℝ) ≤ √M := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          have : (57600 : ℝ) ≤ M := by exact_mod_cast hMbig
          linarith
        linarith
      have h7 := norm_exp_sub_one_le h3
      have h8 : ζ s - zk = zk * (2 * (exp (s / M) - 1)) := by simp only [hζ]; ring
      rw [h8, norm_mul, norm_mul, RCLike.norm_ofNat]
      have h9 : ‖zk‖ * (2 * ‖exp (s / M) - 1‖) ≤ 4 * ‖zk‖ * (7 * J + 6) / M := by
        have h10 : ‖exp (s / M) - 1‖ ≤ 2 * ((7 * J + 6) / M) := by
          refine le_trans h7 ?_
          rw [h2]
          gcongr
        calc ‖zk‖ * (2 * ‖exp (s / M) - 1‖)
            ≤ ‖zk‖ * (2 * (2 * ((7 * J + 6) / M))) := by gcongr
          _ = 4 * ‖zk‖ * (7 * J + 6) / M := by ring
      refine le_trans h9 ?_
      rw [div_le_iff₀ hM0]
      exact hg.fits
    have hζn : ∀ s ∈ closedBall lam (1 / 2), ‖ζ s‖ ≤ 5 / 4 * ‖zk‖ := by
      intro s hs'
      have h1 := hζz s hs'
      have h2 : δ ≤ ‖zk‖ / 4 := hw.2.1
      have h3 := norm_le_norm_add_norm_sub' (ζ s) zk
      linarith
    set Q := fun s ↦ (a - (stage k).P.eval (ζ s) - T (k + 1) (ζ s)) / ρ with hQ
    have hζd : Differentiable ℂ ζ := by
      rw [hζ]; fun_prop
    have hQd : Differentiable ℂ Q :=
      (((differentiable_const a).sub ((Polynomial.differentiable (stage k).P).comp hζd)).sub
        ((differentiable_T _).comp hζd)).div_const _
    have hQα : ∀ s ∈ closedBall lam (1 / 2), ‖Q s - α‖ ≤ 1 / 64 := by
      intro s hs'
      have h1 : ‖(stage k).P.eval (ζ s) - c‖ ≤ ρ / 128 := hw.2.2 _ (hζz s hs')
      have h2 : ‖T (k + 1) (ζ s)‖ ≤ ρ / 128 := by
        refine le_trans (norm_T_le (k + 1) (by rw [hzM]; exact hζn s hs')) ?_
        exact le_trans (min_le_right _ _) (min_le_right _ _)
      have h3 : Q s - α = -(((stage k).P.eval (ζ s) - c) + T (k + 1) (ζ s)) / ρ := by
        simp only [hQ, hα]; ring
      rw [h3, norm_div, norm_neg, norm_real, Real.norm_of_nonneg hρ.le, div_le_iff₀ hρ]
      refine le_trans (norm_add_le _ _) ?_
      linarith
    have hlamα : exp lam = α := by
      rw [hlam, exp_add, exp_log hα0, exp_int_mul_two_pi_mul_I, mul_one]
    obtain ⟨s, hs', hsQ⟩ := exists_exp_eq hlamα hα1.le hQd.differentiableOn hQα
    refine ⟨s, ?_, ?_, ?_, (hball s hs').2.2.1⟩
    · rwa [mem_closedBall_iff_norm] at hs'
    · have hh : h (k + 1) (ζ s) = ρ * exp s := by
        change (term ρ zk M).eval (ζ s) = ρ * exp s
        rw [term_eval]
        have h1 : (ζ s + zk) / (2 * zk) = exp (s / M) := by
          simp only [hζ]; field_simp; ring
        have hMc : (M : ℂ) ≠ 0 := by
          have : M ≠ 0 := by omega
          exact_mod_cast this
        rw [h1, ← exp_nat_mul, mul_div_cancel₀ _ hMc]
      have hP : (stage (k + 1)).P.eval (ζ s) = (stage k).P.eval (ζ s) + h (k + 1) (ζ s) := by
        rw [stage_P, stage_P, Finset.sum_range_succ]
      have hF : F (ζ s) = (stage (k + 1)).P.eval (ζ s) + T (k + 1) (ζ s) := by
        rw [T]; ring
      rw [hF, hP, hh, hsQ, hQ]
      have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
      field_simp
      ring
    · have h1 := norm_two_exp_sub_one hMbig hJsq (hball s hs').1 (hball s hs').2.1
        (hball s hs').2.2.1
      change ‖zk * (2 * exp (s / M) - 1)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  choose! s hs1 hs2 hs3 hs4 using key
  have hinj : Set.InjOn (fun j ↦ ζ (s j)) (Finset.Icc (-(J : ℤ)) J) := by
    intro i hi j hj hij
    rw [Finset.coe_Icc, Set.mem_Icc, ← abs_le] at hi hj
    have h1 : exp (s i / M) = exp (s j / M) := by
      have h2 := mul_left_cancel₀ hzk0 hij
      linear_combination h2 / 2
    have hMbig' : (57600 : ℝ) ≤ M := by exact_mod_cast hMbig
    have him : ∀ j : ℤ, |j| ≤ J → -π < (s j / M).im ∧ (s j / M).im ≤ π := by
      intro j hj
      have h3 := hs4 j hj
      have h4 : √(M : ℝ) ≤ M :=
        Real.sqrt_le_left (by positivity) |>.2 (by nlinarith)
      have h5 : |(s j / M).im| ≤ 1 := by
        rw [Complex.div_natCast_im, abs_div, abs_of_pos hM0, div_le_one hM0]
        have h6 : (240 : ℝ) ≤ √M := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          linarith
        linarith
      have h7 := Real.pi_gt_three
      rw [abs_le] at h5
      constructor <;> linarith [h5.1, h5.2]
    have h8 : s i / M = s j / M := by
      rw [← log_exp (him i hi).1 (him i hi).2, ← log_exp (him j hj).1 (him j hj).2, h1]
    have hMc : (M : ℂ) ≠ 0 := by
      have : M ≠ 0 := by omega
      exact_mod_cast this
    have h9 : s i = s j := by
      field_simp at h8
      exact h8
    have h10 : ‖((i : ℂ) - j) * (2 * π * I)‖ ≤ 1 := by
      have h11 : ((i : ℂ) - j) * (2 * π * I)
          = (s j - (log α + j * (2 * π * I))) - (s i - (log α + i * (2 * π * I))) := by
        rw [h9]; ring
      rw [h11]
      refine le_trans (norm_sub_le _ _) ?_
      linarith [hs1 i hi, hs1 j hj]
    by_contra hne
    have h12 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      have : (1 : ℤ) ≤ |i - j| := Int.one_le_abs (sub_ne_zero.2 hne)
      exact_mod_cast this
    rw [norm_mul, ← Int.cast_sub, norm_intCast, Int.cast_sub] at h10
    have h13 : ‖(2 * π * I : ℂ)‖ = 2 * π := by
      simp [abs_of_pos Real.pi_pos]
    rw [h13] at h10
    have h14 := Real.pi_gt_three
    nlinarith
  refine ⟨(Finset.Icc (-(J : ℤ)) J).image fun j ↦ ζ (s j), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Int.card_Icc]
    omega
  · intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
    rw [Finset.mem_Icc, ← abs_le] at hj
    exact ⟨hs2 j hj, hs3 j hj⟩

/-! ### Few roots of the other values -/

/-- A radius in a thin annulus which keeps away from finitely many points. -/
lemma exists_good_radius (S : Finset ℝ) (d : ℕ) (hS : S.card ≤ d) (lo η : ℝ) (hη : 0 < η) :
    ∃ r, lo < r ∧ r ≤ lo + (2 * d + 1) * η ∧ ∀ x ∈ S, η ≤ |r - x| := by
  by_contra hc
  push Not at hc
  have : ∀ m ∈ Finset.range (d + 1), ∃ x ∈ S, |lo + (2 * (m : ℝ) + 1) * η - x| < η := by
    intro m hm
    rw [Finset.mem_range, Nat.lt_succ_iff] at hm
    have hm' : (m : ℝ) ≤ d := by exact_mod_cast hm
    refine hc _ (lt_add_of_pos_right _ (by positivity)) ?_
    gcongr
  choose! x hx hxd using this
  have hinj : Set.InjOn x (Finset.range (d + 1)) := by
    intro i hi j hj hij
    have h1 := hxd i hi
    have h2 := hxd j hj
    rw [hij, abs_lt] at h1
    rw [abs_lt] at h2
    have h3 : (i : ℝ) < j + 1 := by
      by_contra h
      have := mul_le_mul_of_nonneg_right (not_lt.1 h) hη.le
      nlinarith [h1.1, h1.2, h2.1, h2.2]
    have h4 : (j : ℝ) < i + 1 := by
      by_contra h
      have := mul_le_mul_of_nonneg_right (not_lt.1 h) hη.le
      nlinarith [h1.1, h1.2, h2.1, h2.2]
    have h5 : i < j + 1 := by exact_mod_cast h3
    have h6 : j < i + 1 := by exact_mod_cast h4
    omega
  have := Finset.card_le_card_of_injOn x (fun m hm ↦ hx m hm) hinj
  rw [Finset.card_range] at this
  omega

lemma norm_eval_ge (Q : ℂ[X]) {z : ℂ} {η : ℝ} (hη : 0 ≤ η) (h : ∀ w ∈ Q.roots, η ≤ ‖z - w‖) :
    ‖Q.leadingCoeff‖ * η ^ Q.natDegree ≤ ‖Q.eval z‖ := by
  have hsp : Q.Splits := IsAlgClosed.splits Q
  rw [hsp.eval_eq_prod_roots z, norm_mul, hsp.natDegree_eq_card_roots]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  generalize Q.roots = s at h ⊢
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (h a (Multiset.mem_cons_self _ _))
      (ih fun w hw ↦ h w (Multiset.mem_cons_of_mem hw)) (pow_nonneg hη _) (norm_nonneg _)

/-- A value far from the `(k+1)`-st disc is taken at most `Mₖ` times up to a suitable radius. -/
theorem few_roots (k : ℕ) {b : ℂ} (hb : 2 * rad (k + 1) < ‖b - cen (k + 1)‖) :
    ∃ r, ‖(stage (k + 1)).z‖ * (1 - 1 / (4 * (stage (k + 1)).M)) < r ∧
      (∀ z ∈ sphere (0 : ℂ) r, F z ≠ b) ∧
      Hayman.zeroCount (fun w ↦ F w - b) r ≤ (stage k).M := by
  have hs := stage_ok k
  have hg : Good k (stage k) (nextM k (stage k)) := nextM_good hs
  have hw := window_spec hs
  set M := nextM k (stage k) with hMd
  set zk := nextZ k (stage k) with hzk
  set ρ := rad (k + 1) with hρd
  set c := cen (k + 1) with hcd
  set δ := window k (stage k) with hδd
  set d := (stage k).M with hdd
  have hzM : (stage (k + 1)).z = zk := rfl
  have hMM : (stage (k + 1)).M = M := rfl
  rw [hzM, hMM]
  have hρ : 0 < ρ := rad_pos _
  have hz0 : 0 < ‖zk‖ := by
    have := (nextZ_spec hs).2
    have := hs.z_norm
    rw [hzk]; linarith
  have hMbig : 57600 ≤ M := hg.big
  have hM' : (57600 : ℝ) ≤ M := by exact_mod_cast hMbig
  have hM0 : (0 : ℝ) < M := by linarith
  set Q := (stage k).P - C b with hQ
  have hdeg : Q.natDegree = d := by rw [hQ, natDegree_sub_C, hs.natDegree]
  have hlc : Q.leadingCoeff = (stage k).P.leadingCoeff := by
    have h1 : 0 < (stage k).P.natDegree := by rw [hs.natDegree]; exact hs.one_le
    rw [hQ, sub_eq_add_neg, ← C_neg, leadingCoeff_add_of_degree_lt']
    exact lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.1 h1)
  have hQ0 : Q ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    have := hs.one_le
    omega
  set η := ‖zk‖ / (16 * M * (d + 1)) with hη
  have hη0 : 0 < η := by positivity
  set lo := ‖zk‖ * (1 - 1 / (4 * M)) with hlo
  have hlo0 : 0 < lo := by
    refine mul_pos hz0 (sub_pos.2 ?_)
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨r, hr1, hr2, hr3⟩ := exists_good_radius (Q.roots.toFinset.image fun w ↦ ‖w‖) d
    (le_trans Finset.card_image_le (le_trans (Multiset.toFinset_card_le _)
      (hdeg ▸ card_roots' Q))) lo η hη0
  have hr0 : 0 < r := lt_trans hlo0 hr1
  have hrzk : r ≤ ‖zk‖ := by
    refine le_trans hr2 ?_
    have h1 : (2 * (d : ℝ) + 1) * η ≤ ‖zk‖ * (1 / (4 * M)) := by
      rw [hη]
      have h2 : (2 * (d : ℝ) + 1) * (‖zk‖ / (16 * M * (d + 1)))
          = ‖zk‖ * ((2 * d + 1) / (16 * M * (d + 1))) := by ring
      rw [h2]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ d := by positivity
      nlinarith
    rw [hlo, mul_sub, mul_one]
    linarith
  have hQbig : ∀ z ∈ sphere (0 : ℂ) r, margin k (stage k) M ≤ ‖Q.eval z‖ := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have h1 := norm_eval_ge Q (z := z) hη0.le fun w hw' ↦ by
      have h2 := hr3 ‖w‖ (Finset.mem_image.2 ⟨w, Multiset.mem_toFinset.2 hw', rfl⟩)
      refine le_trans h2 ?_
      rw [← hz]
      exact abs_norm_sub_norm_le z w
    rw [hlc, hdeg] at h1
    exact h1
  set g := fun w ↦ h (k + 1) w + T (k + 1) w with hgd
  have hgdiff : Differentiable ℂ g := (differentiable_h _).add (differentiable_T _)
  have hFQ : (fun w ↦ F w - b) = fun w ↦ Q.eval w + g w := by
    funext w
    have hP : (stage (k + 1)).P.eval w = (stage k).P.eval w + h (k + 1) w := by
      rw [stage_P, stage_P, Finset.sum_range_succ]
    simp only [hgd, hQ, eval_sub, eval_C, T, hP]
    ring
  have hlt : ∀ z ∈ sphere (0 : ℂ) r, ‖g z‖ < ‖Q.eval z‖ := by
    intro z hz
    have hQz := hQbig z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hzle : ‖z‖ ≤ ‖zk‖ := hz ▸ hrzk
    have hm : 0 < margin k (stage k) M := margin_pos hs (by omega)
    have hhz : ‖h (k + 1) z‖ = ρ * (‖z + zk‖ / (2 * ‖zk‖)) ^ M := norm_term_eval hρ _ _ _
    have hw1 : ‖z + zk‖ / (2 * ‖zk‖) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := norm_add_le z zk
      linarith
    have hT1 : ‖T (k + 1) z‖ ≤ (stage (k + 1)).β := by
      refine norm_T_le _ ?_
      rw [hzM]
      linarith
    have hβ1 : (stage (k + 1)).β ≤ margin k (stage k) M / 4 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hβ2 : (stage (k + 1)).β ≤ ρ / 128 :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hg1 : ‖g z‖ ≤ ‖h (k + 1) z‖ + ‖T (k + 1) z‖ := norm_add_le _ _
    by_cases hwin : ‖z - zk‖ ≤ δ
    · have h1 : ‖(stage k).P.eval z - c‖ ≤ ρ / 128 := hw.2.2 _ hwin
      have h2 : ‖h (k + 1) z‖ ≤ ρ := by
        rw [hhz]
        exact mul_le_of_le_one_right hρ.le (pow_le_one₀ (by positivity) hw1)
      have h3 : 2 * ρ - ρ / 128 ≤ ‖Q.eval z‖ := by
        have h4 : Q.eval z = ((stage k).P.eval z - c) - (b - c) := by
          simp only [hQ, eval_sub, eval_C]; ring
        have h5 := norm_sub_norm_le (b - c) ((stage k).P.eval z - c)
        rw [h4, norm_sub_rev]
        linarith
      linarith
    · have h1 : ‖z + zk‖ / (2 * ‖zk‖) ≤ √(1 - δ ^ 2 / (4 * ‖zk‖ ^ 2)) := by
        refine Real.le_sqrt_of_sq_le ?_
        have h2 := parallelogram_law_with_norm ℝ z zk
        have h3 : δ ^ 2 ≤ ‖z - zk‖ ^ 2 :=
          pow_le_pow_left₀ hw.1.le (not_le.1 hwin).le 2
        have h4 : ‖z‖ ^ 2 ≤ ‖zk‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzle 2
        rw [div_pow, div_le_iff₀ (by positivity)]
        have h5 : (1 - δ ^ 2 / (4 * ‖zk‖ ^ 2)) * (2 * ‖zk‖) ^ 2 = 4 * ‖zk‖ ^ 2 - δ ^ 2 := by
          field_simp
          ring
        rw [h5]
        nlinarith
      have h6 : ‖h (k + 1) z‖ < margin k (stage k) M / 2 := by
        rw [hhz]
        refine lt_of_le_of_lt ?_ hg.outside
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 _) hρ.le
      linarith
  refine ⟨r, hr1, fun z hz hFz ↦ ?_, ?_⟩
  · have h1 := hlt z hz
    have h2 : Q.eval z + g z = 0 := by
      have := congrFun hFQ z
      rw [← this, hFz, sub_self]
    rw [eq_neg_of_add_eq_zero_right h2, norm_neg] at h1
    exact lt_irrefl _ h1
  · rw [hFQ, Hayman.rouche (Polynomial.differentiable Q) hgdiff hr0 hlt]
    exact hdeg ▸ Hayman.zeroCount_polynomial_le Q hQ0 r

/-! ### Conclusion -/

lemma F_surjective (a : ℂ) : ∃ z, F z = a := by
  obtain ⟨k, hk, h1, h2, -⟩ := exists_target (a := a) (b := a + 1) (by simp) 1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨S, hS, hz⟩ := many_roots n h1 h2
  obtain ⟨z, hzS⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  exact ⟨z, (hz z hzS).1⟩

theorem erdos_1116 :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ a b : ℂ, a ≠ b → UnboundedCountRatio f a b := by
  refine ⟨F, differentiable_F, fun a b hab m R ↦ ?_⟩
  obtain ⟨zb, hzb⟩ := F_surjective b
  obtain ⟨n₀, hn₀⟩ := exists_radius (2 * (max R ‖zb‖ + 1))
  obtain ⟨k, hk, ha1, ha2, hb⟩ := exists_target hab (max (n₀ + 1) (m + 2))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  have hnm : m ≤ n := by omega
  obtain ⟨r, hr1, hr2, hr3⟩ := few_roots n hb
  obtain ⟨S, hS, hSz⟩ := many_roots n ha1 ha2
  have hg : Good n (stage n) (nextM n (stage n)) := nextM_good (stage_ok n)
  have hMbig : 57600 ≤ (stage (n + 1)).M := hg.big
  have hM' : (57600 : ℝ) ≤ (stage (n + 1)).M := by exact_mod_cast hMbig
  have hbig : max R ‖zb‖ < r := by
    refine lt_trans ?_ hr1
    have h1 : ‖(stage n₀).z‖ ≤ ‖(stage (n + 1)).z‖ := by
      have h2 := z_grow_lt (show n₀ < n + 1 by omega)
      have := norm_nonneg (stage n₀).z
      linarith
    have h3 : (1 / 2 : ℝ) ≤ 1 - 1 / (4 * (stage (n + 1)).M) := by
      have : 1 / (4 * ((stage (n + 1)).M : ℝ)) ≤ 1 / 2 := by
        apply one_div_le_one_div_of_le (by norm_num)
        linarith
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (stage (n + 1)).z)
    linarith
  have hR : R < r := lt_of_le_of_lt (le_max_left _ _) hbig
  have hzbr : ‖zb‖ < r := lt_of_le_of_lt (le_max_right _ _) hbig
  have hne : ∀ v : ℂ, ∃ w, F w - v ≠ 0 := by
    intro v
    obtain ⟨w, hw⟩ := F_surjective (v + 1)
    exact ⟨w, by simp [hw]⟩
  have hd : ∀ v : ℂ, Differentiable ℂ (fun w ↦ F w - v) := fun v ↦
    differentiable_F.sub_const v
  have hb0 : 0 < aPointCount F r b := by
    rw [aPointCount_eq]
    refine lt_of_lt_of_le (show 0 < ({zb} : Finset ℂ).card by simp)
      (Hayman.card_le_zeroCount (hd b) (hne b) {zb} fun z hz ↦ ?_)
    rw [Finset.mem_singleton] at hz
    subst hz
    exact ⟨hzbr, by simp [hzb]⟩
  have hbd : aPointCount F r b ≤ (stage n).M := hr3
  have ha : 2 * half (stage (n + 1)).M + 1 ≤ aPointCount F r a := by
    rw [aPointCount_eq]
    refine le_trans hS (Hayman.card_le_zeroCount (hd a) (hne a) S fun z hz ↦ ?_)
    exact ⟨lt_of_le_of_lt (hSz z hz).2 hr1, by simp [(hSz z hz).1]⟩
  refine ⟨r, hR, hb0, ?_⟩
  have hmany : (n + 1) * ((stage n).M + 1) ≤ half (stage (n + 1)).M := hg.many
  calc m * aPointCount F r b ≤ n * (stage n).M := Nat.mul_le_mul hnm hbd
    _ ≤ (n + 1) * ((stage n).M + 1) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ half (stage (n + 1)).M := hmany
    _ < aPointCount F r a := by omega

end Erdos1116
