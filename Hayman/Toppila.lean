/-
`aPointCount` comes from google-deepmind/formal-conjectures (see `Hayman/Erdos1116.lean`).
The construction follows the approach of S. Toppila's proof of Theorem 2 of the paper cited below.
The Lean code is not derived from an earlier formalization.
-/
import Hayman.Erdos1116
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Erdős Problem 1116, the meromorphic case (JSP-000927)

There is a meromorphic `f` such that `limsup n(r,a) / n(r,b) = ∞` for **every** pair of distinct
values `a ≠ b` on the Riemann sphere, `∞` included. This is Theorem 2 of S. Toppila, *On the counting
function for the a-values of a meromorphic function*, Ann. Acad. Sci. Fenn. Ser. A I 2 (1976).

## The construction

As in Toppila's proof, with different estimates (a contraction mapping in place of Rouché's theorem).
`G z = z + ∑ cᵢ / (z - pᵢ)`. The poles come in clusters: cluster `n` consists of `(n+2)!` poles on
the circle `‖z‖ = ρₙ`, on a short arc at angle `θₙ`, with tiny coefficients
`cᵢ = i εₙ uᵢ (qₙ - pᵢ)`, where `uᵢ = pᵢ / ρₙ` and `(qₙ, θₙ)` runs densely, infinitely often.

Each value `w` is taken once next to each far pole. That point lies inside or outside the circle
`‖z‖ = ρₙ` according to the sign of `Im ((w - qₙ) * conj uᵢ)`. Choosing `qₙ` and `θₙ` one puts the
`a`-points of a cluster inside the circle and its `b`-points outside; the cluster is much larger than
all the earlier ones together.
-/

open Metric Set Complex Filter
open scoped Topology Real ComplexConjugate

namespace Erdos1116

/-- The number of poles of `f` in the open disc of radius `r`, with multiplicity. -/
noncomputable def poleCount (f : ℂ → ℂ) (r : ℝ) : ℕ :=
  ∑ᶠ z : ℂ, Int.toNat (-(MeromorphicOn.divisor f (Metric.ball (0 : ℂ) r) z))

/-- `n(r,a)` for a value `a` on the Riemann sphere. -/
noncomputable def sphereCount (f : ℂ → ℂ) (r : ℝ) (a : OnePoint ℂ) : ℕ :=
  OnePoint.rec (poleCount f r) (fun w ↦ aPointCount f r w) a

namespace Toppila

/-! ### Parameters -/

noncomputable def node (n : ℕ) : ℂ × ℝ := TopologicalSpace.denseSeq (ℂ × ℝ) n.unpair.1

noncomputable def q (n : ℕ) : ℂ := (node n).1

noncomputable def th (n : ℕ) : ℝ := (node n).2

def t (n : ℕ) : ℕ := (n + 2).factorial

noncomputable def rho (n : ℕ) : ℝ := ∑ m ∈ Finset.range (n + 1), (2 * ‖q m‖ + 10)

noncomputable def gap (n : ℕ) : ℝ := 1 / ((n + 1) * t n)

noncomputable def eps (n : ℕ) : ℝ := (1 / 2) ^ n * gap n ^ 2 / (16 * t n * rho n)

abbrev Idx : Type := Σ n : ℕ, Fin (t n)

noncomputable def uni (i : Idx) : ℂ := exp (I * ((th i.1 + (i.2 : ℕ) * gap i.1 : ℝ) : ℂ))

noncomputable def pole (i : Idx) : ℂ := (rho i.1 : ℂ) * uni i

noncomputable def coef (i : Idx) : ℂ := I * (eps i.1 : ℂ) * uni i * (q i.1 - pole i)

noncomputable def term (i : Idx) (z : ℂ) : ℂ := coef i / (z - pole i)

noncomputable def block (n : ℕ) (z : ℂ) : ℂ := ∑ k : Fin (t n), term ⟨n, k⟩ z

noncomputable def G (z : ℂ) : ℂ := z + ∑' n, block n z

/-! ### Elementary bounds -/

lemma t_pos (n : ℕ) : (0 : ℝ) < t n := by
  unfold t; exact_mod_cast Nat.factorial_pos _

lemma two_le_t (n : ℕ) : (2 : ℝ) ≤ t n := by
  have : 2 ≤ t n := by
    unfold t
    exact le_trans (by decide) (Nat.factorial_le (show 2 ≤ n + 2 by omega))
  exact_mod_cast this

lemma rho_ge_q (n : ℕ) : 2 * ‖q n‖ + 10 ≤ rho n :=
  Finset.single_le_sum (f := fun m ↦ 2 * ‖q m‖ + 10) (fun _ _ ↦ by positivity)
    (Finset.self_mem_range_succ n)

lemma ten_le_rho (n : ℕ) : 10 ≤ rho n := by
  linarith [rho_ge_q n, norm_nonneg (q n)]

lemma rho_pos (n : ℕ) : 0 < rho n := by linarith [ten_le_rho n]

lemma ten_mul_le_rho (n : ℕ) : 10 * ((n : ℝ) + 1) ≤ rho n := by
  have h : ∑ _m ∈ Finset.range (n + 1), (10 : ℝ) ≤ rho n :=
    Finset.sum_le_sum fun m _ ↦ by linarith [norm_nonneg (q m)]
  simpa [mul_comm] using h

lemma rho_add_le {n m : ℕ} (h : n < m) : rho n + 10 ≤ rho m := by
  have h1 : ∀ k, rho k + 10 ≤ rho (k + 1) := fun k ↦ by
    unfold rho
    rw [Finset.sum_range_succ _ (k + 1)]
    linarith [norm_nonneg (q (k + 1))]
  have h2 : Monotone rho := monotone_nat_of_le_succ fun k ↦ by linarith [h1 k]
  exact (h1 n).trans (h2 h)

lemma strictMono_rho : StrictMono rho := fun _ _ h ↦ by linarith [rho_add_le h]

lemma tendsto_rho : Tendsto rho atTop atTop :=
  tendsto_atTop_mono ten_mul_le_rho <| Tendsto.const_mul_atTop (by norm_num)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

lemma gap_pos (n : ℕ) : 0 < gap n := by
  have := t_pos n
  unfold gap; positivity

lemma gap_le_half (n : ℕ) : gap n ≤ 1 / 2 := by
  unfold gap
  have h1 : (2 : ℝ) ≤ (n + 1) * t n := by
    calc (2 : ℝ) = 1 * 2 := by ring
      _ ≤ (n + 1) * t n := by
          gcongr
          · have : (0 : ℝ) ≤ n := n.cast_nonneg
            linarith
          · exact two_le_t n
  exact one_div_le_one_div_of_le (by norm_num) h1

lemma eps_pos (n : ℕ) : 0 < eps n := by
  have := t_pos n
  have := rho_pos n
  have := gap_pos n
  unfold eps; positivity

lemma eps_den (n : ℕ) : (160 : ℝ) ≤ 16 * t n * rho n := by
  have h1 := two_le_t n
  have h2 := ten_le_rho n
  nlinarith

lemma eps_le_gap_sq (n : ℕ) : eps n ≤ gap n ^ 2 / 160 := by
  unfold eps
  refine div_le_div₀ (sq_nonneg _) ?_ (by norm_num) (eps_den n)
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))

lemma eps_le_gap (n : ℕ) : eps n ≤ gap n / 320 := by
  have h1 := eps_le_gap_sq n
  have h2 := gap_le_half n
  have h3 := gap_pos n
  nlinarith

lemma eps_le_one (n : ℕ) : eps n ≤ 1 / 640 := by
  linarith [eps_le_gap n, gap_le_half n]

lemma eps_le_pow (n : ℕ) : eps n ≤ (1 / 2) ^ n := by
  unfold eps
  have h1 : gap n ^ 2 ≤ 1 := pow_le_one₀ (gap_pos n).le (by linarith [gap_le_half n])
  refine (div_le_self ?_ (by linarith [eps_den n])).trans (mul_le_of_le_one_right (by positivity) h1)
  have := sq_nonneg (gap n)
  positivity

lemma norm_uni (i : Idx) : ‖uni i‖ = 1 := by
  unfold uni
  rw [mul_comm]
  exact norm_exp_ofReal_mul_I _

lemma norm_pole (i : Idx) : ‖pole i‖ = rho i.1 := by
  rw [pole, norm_mul, norm_uni, mul_one, norm_real, Real.norm_of_nonneg (rho_pos _).le]

lemma norm_coef (i : Idx) : ‖coef i‖ = eps i.1 * ‖q i.1 - pole i‖ := by
  rw [coef, norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_uni, mul_one, norm_real,
    Real.norm_of_nonneg (eps_pos _).le]

lemma norm_coef_le (i : Idx) : ‖coef i‖ ≤ 3 / 2 * eps i.1 * rho i.1 := by
  rw [norm_coef]
  have h1 : ‖q i.1 - pole i‖ ≤ 3 / 2 * rho i.1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pole]
    linarith [rho_ge_q i.1]
  calc eps i.1 * ‖q i.1 - pole i‖ ≤ eps i.1 * (3 / 2 * rho i.1) :=
        mul_le_mul_of_nonneg_left h1 (eps_pos _).le
    _ = 3 / 2 * eps i.1 * rho i.1 := by ring

lemma le_norm_coef (i : Idx) : eps i.1 * rho i.1 / 2 ≤ ‖coef i‖ := by
  rw [norm_coef]
  have h1 : rho i.1 / 2 ≤ ‖q i.1 - pole i‖ := by
    have := norm_sub_norm_le (pole i) (q i.1)
    rw [norm_pole, norm_sub_rev] at this
    linarith [rho_ge_q i.1]
  calc eps i.1 * rho i.1 / 2 = eps i.1 * (rho i.1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (eps_pos _).le

lemma coef_ne_zero (i : Idx) : coef i ≠ 0 := by
  have h := le_norm_coef i
  have : 0 < eps i.1 * rho i.1 / 2 := by
    have := eps_pos i.1
    have := rho_pos i.1
    positivity
  exact norm_pos_iff.1 (this.trans_le h)

/-! ### Separation of the poles -/

lemma gap_le_dist {i j : Idx} (h : i ≠ j) : gap i.1 ≤ ‖pole i - pole j‖ := by
  by_cases hn : i.1 = j.1
  · obtain ⟨n, k⟩ := i
    obtain ⟨m, l⟩ := j
    dsimp only at hn
    subst hn
    dsimp only
    have hkl : (k : ℕ) ≠ (l : ℕ) := fun h' ↦ h (by rw [Fin.ext h'])
    set Δ : ℝ := ((k : ℕ) : ℝ) * gap n - ((l : ℕ) : ℝ) * gap n with hΔ
    have h1 : gap n ≤ |Δ| := by
      have : (1 : ℝ) ≤ |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)| := by
        rcases Nat.lt_or_gt_of_ne hkl with h' | h'
        · have : ((k : ℕ) : ℝ) + 1 ≤ ((l : ℕ) : ℝ) := by exact_mod_cast h'
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        · have : ((l : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast h'
          rw [abs_of_nonneg (by linarith)]; linarith
      rw [hΔ, ← sub_mul, abs_mul, abs_of_pos (gap_pos n)]
      exact le_mul_of_one_le_left (gap_pos n).le this
    have hb : ∀ x : Fin (t n), ((x : ℕ) : ℝ) * gap n ∈ Icc (0 : ℝ) 1 := fun x ↦ by
      refine ⟨mul_nonneg (Nat.cast_nonneg _) (gap_pos n).le, ?_⟩
      have hx : ((x : ℕ) : ℝ) ≤ t n := by exact_mod_cast x.2.le
      have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
      have ht := t_pos n
      unfold gap
      rw [mul_one_div, div_le_one (by positivity)]
      nlinarith
    have h2 : |Δ| ≤ 1 := by
      rw [abs_le]
      have := hb k
      have := hb l
      constructor <;> linarith [(hb k).1, (hb k).2, (hb l).1, (hb l).2]
    have h3 : uni ⟨n, k⟩ - uni ⟨n, l⟩ = uni ⟨n, l⟩ * (exp (I * (Δ : ℂ)) - 1) := by
      have : uni ⟨n, k⟩ = uni ⟨n, l⟩ * exp (I * (Δ : ℂ)) := by
        unfold uni
        rw [← exp_add]
        congr 1
        simp only [hΔ]
        push_cast
        ring
      rw [this]; ring
    have h4 : |Δ| / 2 ≤ ‖uni ⟨n, k⟩ - uni ⟨n, l⟩‖ := by
      rw [h3, norm_mul, norm_uni, one_mul, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
        abs_mul, abs_two]
      have hπ := Real.pi_pos
      have hπ4 := Real.pi_le_four
      have h5 : |Δ / 2| ≤ π / 2 := by
        rw [abs_div, abs_two]
        linarith [Real.two_le_pi]
      have h6 := Real.mul_abs_le_abs_sin h5
      rw [abs_div, abs_two] at h6
      have h7 : |Δ| / 4 ≤ 2 / π * (|Δ| / 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hπ]
        nlinarith [abs_nonneg Δ]
      linarith
    have h8 : ‖pole ⟨n, k⟩ - pole ⟨n, l⟩‖ = rho n * ‖uni ⟨n, k⟩ - uni ⟨n, l⟩‖ := by
      simp only [pole]
      rw [← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg (rho_pos n).le]
    rw [h8]
    have h9 := ten_le_rho n
    nlinarith [gap_pos n, abs_nonneg Δ]
  · have h1 : 10 ≤ |rho i.1 - rho j.1| := by
      rcases Nat.lt_or_gt_of_ne hn with h' | h'
      · rw [abs_sub_comm, abs_of_nonneg] <;> linarith [rho_add_le h']
      · rw [abs_of_nonneg] <;> linarith [rho_add_le h']
    have h2 := abs_norm_sub_norm_le (pole i) (pole j)
    rw [norm_pole, norm_pole] at h2
    linarith [gap_le_half i.1]

lemma pole_injective : Function.Injective pole := by
  intro i j h
  by_contra hne
  have := gap_le_dist hne
  rw [h, sub_self, norm_zero] at this
  linarith [gap_pos i.1]

lemma gap_le_dist_of_near {i j : Idx} (h : j ≠ i) {z : ℂ} (hz : ‖z - pole i‖ ≤ gap i.1 / 2) :
    gap j.1 / 2 ≤ ‖z - pole j‖ := by
  have h1 := gap_le_dist h.symm
  have h2 := gap_le_dist h
  rw [norm_sub_rev (pole j)] at h2
  have h3 := norm_sub_le_norm_sub_add_norm_sub (pole i) z (pole j)
  rw [norm_sub_rev (pole i) z] at h3
  linarith

/-! ### Bounds for the terms and blocks -/

lemma norm_term_le {i : Idx} {z : ℂ} (h : gap i.1 / 2 ≤ ‖z - pole i‖) :
    ‖term i z‖ ≤ (1 / 2) ^ i.1 / t i.1 := by
  have hg := gap_pos i.1
  have ht := t_pos i.1
  have hr := rho_pos i.1
  have he := eps_pos i.1
  unfold term
  rw [norm_div]
  refine (div_le_div₀ (by positivity) (norm_coef_le i) (by positivity) h).trans ?_
  have : 3 / 2 * eps i.1 * rho i.1 / (gap i.1 / 2)
      = (1 / 2) ^ i.1 / t i.1 * (3 * gap i.1 / 16) := by
    unfold eps; field_simp
  rw [this]
  exact mul_le_of_le_one_right (by positivity) (by linarith [gap_le_half i.1])

lemma lip_term {i : Idx} {z z' : ℂ} (h : gap i.1 / 2 ≤ ‖z - pole i‖)
    (h' : gap i.1 / 2 ≤ ‖z' - pole i‖) :
    ‖term i z - term i z'‖ ≤ (1 / 2) ^ i.1 / 2 / t i.1 * ‖z - z'‖ := by
  have hg := gap_pos i.1
  have ht := t_pos i.1
  have hr := rho_pos i.1
  have he := eps_pos i.1
  have hz : z - pole i ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h)
  have hz' : z' - pole i ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h')
  have e : term i z - term i z' = coef i * (z' - z) / ((z - pole i) * (z' - pole i)) := by
    unfold term
    rw [div_sub_div _ _ hz hz']
    ring
  rw [e, norm_div, norm_mul, norm_mul, norm_sub_rev z' z]
  have h1 : (gap i.1 / 2) * (gap i.1 / 2) ≤ ‖z - pole i‖ * ‖z' - pole i‖ :=
    mul_le_mul h h' (by positivity) (norm_nonneg _)
  have h2 : ‖coef i‖ * ‖z - z'‖ ≤ 3 / 2 * eps i.1 * rho i.1 * ‖z - z'‖ :=
    mul_le_mul_of_nonneg_right (norm_coef_le i) (norm_nonneg _)
  refine (div_le_div₀ (by positivity) h2 (by positivity) h1).trans ?_
  have : 3 / 2 * eps i.1 * rho i.1 * ‖z - z'‖ / (gap i.1 / 2 * (gap i.1 / 2))
      = (1 / 2) ^ i.1 / 2 / t i.1 * ‖z - z'‖ * (3 / 4) := by
    unfold eps; field_simp; ring
  rw [this]
  exact mul_le_of_le_one_right (by positivity) (by norm_num)

lemma sum_t (n : ℕ) (a : ℝ) : ∑ _k : Fin (t n), a / t n = a := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ (t_pos n).ne']

lemma norm_block_le {n : ℕ} {z : ℂ} (h : ∀ k, gap n / 2 ≤ ‖z - pole ⟨n, k⟩‖) :
    ‖block n z‖ ≤ (1 / 2) ^ n := by
  have h1 : ∀ k : Fin (t n), ‖term ⟨n, k⟩ z‖ ≤ (1 / 2) ^ n / t n := fun k ↦ norm_term_le (h k)
  unfold block
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ h1 k).trans_eq (sum_t n _))

lemma far_of_norm {z : ℂ} {n : ℕ} (h : ‖z‖ + 1 ≤ rho n) (k : Fin (t n)) :
    gap n / 2 ≤ ‖z - pole ⟨n, k⟩‖ := by
  have h1 := norm_sub_norm_le (pole ⟨n, k⟩) z
  rw [norm_pole, norm_sub_rev] at h1
  dsimp only at h1
  linarith [gap_le_half n]

lemma ne_pole_of_far {z : ℂ} {i : Idx} (h : gap i.1 / 2 ≤ ‖z - pole i‖) : z ≠ pole i := by
  rintro rfl
  rw [sub_self, norm_zero] at h
  linarith [gap_pos i.1]

lemma summable_block (z : ℂ) : Summable fun n ↦ block n z := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun n ↦ (1 / 2 : ℝ) ^ n)
    summable_geometric_two ?_
  filter_upwards [tendsto_rho.eventually_ge_atTop (‖z‖ + 1)] with n hn
  exact norm_block_le (far_of_norm hn)

lemma analyticAt_term {i : Idx} {z : ℂ} (h : z ≠ pole i) : AnalyticAt ℂ (term i) z := by
  have h0 : z - pole i ≠ 0 := sub_ne_zero.2 h
  unfold term
  fun_prop (disch := assumption)

lemma meromorphicAt_term (i : Idx) (z : ℂ) : MeromorphicAt (term i) z := by
  unfold term
  fun_prop

lemma differentiableAt_term {i : Idx} {z : ℂ} (h : z ≠ pole i) : DifferentiableAt ℂ (term i) z :=
  (analyticAt_term h).differentiableAt

/-! ### `G` is meromorphic -/

noncomputable def tail (N : ℕ) (z : ℂ) : ℂ := ∑' n, block (n + N) z

lemma G_split (N : ℕ) : G = fun z ↦ z + ∑ n ∈ Finset.range N, block n z + tail N z := by
  funext z
  unfold G tail
  rw [← (summable_block z).sum_add_tsum_nat_add N]
  ring

lemma exists_split (z₀ : ℂ) : ∃ N, ∀ n ≥ N, ‖z₀‖ + 2 ≤ rho n :=
  eventually_atTop.1 (tendsto_rho.eventually_ge_atTop _)

lemma analyticAt_tail {N : ℕ} {z₀ : ℂ} (h : ∀ n ≥ N, ‖z₀‖ + 2 ≤ rho n) :
    AnalyticAt ℂ (tail N) z₀ := by
  have hfar : ∀ z ∈ ball z₀ 1, ∀ (n : ℕ) (k : Fin (t (n + N))),
      gap (n + N) / 2 ≤ ‖z - pole ⟨n + N, k⟩‖ := by
    intro z hz n k
    refine far_of_norm ?_ k
    have h1 := norm_sub_norm_le z z₀
    rw [mem_ball_iff_norm] at hz
    linarith [h (n + N) (Nat.le_add_left _ _)]
  have : DifferentiableOn ℂ (tail N) (ball z₀ 1) := by
    refine differentiableOn_tsum_of_summable_norm summable_geometric_two (fun n ↦ ?_)
      isOpen_ball (fun n z hz ↦ ?_)
    · intro z hz
      refine DifferentiableAt.differentiableWithinAt ?_
      unfold block
      exact DifferentiableAt.fun_sum fun k _ ↦
        differentiableAt_term (ne_pole_of_far (i := ⟨n + N, k⟩) (hfar z hz n k))
    · exact (norm_block_le (hfar z hz n)).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _))
  exact this.analyticAt (ball_mem_nhds _ one_pos)

lemma meromorphicAt_G (z₀ : ℂ) : MeromorphicAt G z₀ := by
  obtain ⟨N, hN⟩ := exists_split z₀
  rw [G_split N]
  have h1 : MeromorphicAt (fun z ↦ ∑ n ∈ Finset.range N, block n z) z₀ := by
    refine MeromorphicAt.fun_sum fun n _ ↦ ?_
    have e : block n = fun z ↦ ∑ k : Fin (t n), term ⟨n, k⟩ z := rfl
    rw [e]
    exact MeromorphicAt.fun_sum fun k _ ↦ meromorphicAt_term _ _
  exact ((analyticAt_id.meromorphicAt.fun_add h1).fun_add (analyticAt_tail hN).meromorphicAt)

lemma analyticAt_G {z₀ : ℂ} (h : ∀ i, z₀ ≠ pole i) : AnalyticAt ℂ G z₀ := by
  obtain ⟨N, hN⟩ := exists_split z₀
  rw [G_split N]
  have h1 : AnalyticAt ℂ (fun z ↦ ∑ n ∈ Finset.range N, block n z) z₀ := by
    refine Finset.analyticAt_fun_sum _ fun n _ ↦ ?_
    have e : block n = fun z ↦ ∑ k : Fin (t n), term ⟨n, k⟩ z := rfl
    rw [e]
    exact Finset.analyticAt_fun_sum _ fun k _ ↦ analyticAt_term (h _)
  exact (analyticAt_id.fun_add h1).fun_add (analyticAt_tail hN)

/-! ### Splitting off one pole -/

noncomputable def restBlock (i₀ : Idx) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k : Fin (t n), if (⟨n, k⟩ : Idx) = i₀ then 0 else term ⟨n, k⟩ z

noncomputable def rest (i₀ : Idx) (z : ℂ) : ℂ := ∑' n, restBlock i₀ n z

lemma block_eq (i₀ : Idx) (n : ℕ) (z : ℂ) :
    block n z = restBlock i₀ n z + if n = i₀.1 then term i₀ z else 0 := by
  obtain ⟨m, l⟩ := i₀
  have h1 : block n z = restBlock ⟨m, l⟩ n z
      + ∑ k : Fin (t n), if (⟨n, k⟩ : Idx) = ⟨m, l⟩ then term ⟨m, l⟩ z else 0 := by
    unfold block restBlock
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h
    · rw [h, zero_add]
    · rw [add_zero]
  rw [h1]
  congr 1
  by_cases hn : n = m
  · subst hn
    simp [Sigma.mk.injEq, Finset.sum_ite_eq']
  · rw [if_neg hn]
    exact Finset.sum_eq_zero fun k _ ↦ if_neg fun h ↦ hn (congrArg Sigma.fst h)

lemma summable_restBlock (i₀ : Idx) (z : ℂ) : Summable fun n ↦ restBlock i₀ n z := by
  have : (fun n ↦ restBlock i₀ n z)
      = fun n ↦ block n z - if n = i₀.1 then term i₀ z else 0 := by
    funext n
    rw [block_eq i₀]
    ring
  rw [this]
  exact (summable_block z).sub (hasSum_ite_eq i₀.1 (term i₀ z)).summable

lemma G_eq_rest (i₀ : Idx) (z : ℂ) : G z = z + term i₀ z + rest i₀ z := by
  unfold G rest
  rw [tsum_congr (fun n ↦ block_eq i₀ n z),
    (summable_restBlock i₀ z).tsum_add (hasSum_ite_eq _ _).summable, tsum_ite_eq]
  ring

lemma norm_restBlock_le {i₀ : Idx} {z : ℂ} (hz : ‖z - pole i₀‖ ≤ gap i₀.1 / 2) (n : ℕ) :
    ‖restBlock i₀ n z‖ ≤ (1 / 2) ^ n := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (sum_t n _))
  split_ifs with h
  · rw [norm_zero]
    have := t_pos n
    positivity
  · exact norm_term_le (i := ⟨n, k⟩) (gap_le_dist_of_near h hz)

lemma norm_rest_le {i₀ : Idx} {z : ℂ} (hz : ‖z - pole i₀‖ ≤ gap i₀.1 / 2) : ‖rest i₀ z‖ ≤ 2 :=
  tsum_of_norm_bounded hasSum_geometric_two (norm_restBlock_le hz)

lemma lip_restBlock {i₀ : Idx} {z z' : ℂ} (hz : ‖z - pole i₀‖ ≤ gap i₀.1 / 2)
    (hz' : ‖z' - pole i₀‖ ≤ gap i₀.1 / 2) (n : ℕ) :
    ‖restBlock i₀ n z - restBlock i₀ n z'‖ ≤ (1 / 2) ^ n / 2 * ‖z - z'‖ := by
  unfold restBlock
  rw [← Finset.sum_sub_distrib]
  have e : ∑ _k : Fin (t n), (1 / 2) ^ n / 2 * ‖z - z'‖ / t n = (1 / 2) ^ n / 2 * ‖z - z'‖ :=
    sum_t n _
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq e)
  split_ifs with h
  · rw [sub_zero, norm_zero]
    have := t_pos n
    positivity
  · exact (lip_term (i := ⟨n, k⟩) (gap_le_dist_of_near h hz)
      (gap_le_dist_of_near h hz')).trans_eq (by ring)

lemma lip_rest {i₀ : Idx} {z z' : ℂ} (hz : ‖z - pole i₀‖ ≤ gap i₀.1 / 2)
    (hz' : ‖z' - pole i₀‖ ≤ gap i₀.1 / 2) : ‖rest i₀ z - rest i₀ z'‖ ≤ ‖z - z'‖ := by
  unfold rest
  rw [← (summable_restBlock i₀ z).tsum_sub (summable_restBlock i₀ z')]
  have : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n / 2 * ‖z - z'‖) ‖z - z'‖ := by
    have h := (hasSum_geometric_two.div_const 2).mul_right ‖z - z'‖
    rwa [div_self two_ne_zero, one_mul] at h
  exact tsum_of_norm_bounded this (lip_restBlock hz hz')

lemma analyticAt_rest {i₀ : Idx} {z : ℂ} (hz : z ∈ ball (pole i₀) (gap i₀.1 / 2)) :
    AnalyticAt ℂ (rest i₀) z := by
  have : DifferentiableOn ℂ (rest i₀) (ball (pole i₀) (gap i₀.1 / 2)) := by
    refine differentiableOn_tsum_of_summable_norm summable_geometric_two (fun n ↦ ?_)
      isOpen_ball (fun n w hw ↦ norm_restBlock_le (mem_ball_iff_norm.1 hw).le n)
    intro w hw
    unfold restBlock
    refine DifferentiableWithinAt.fun_sum fun k _ ↦ ?_
    split_ifs with h
    · exact differentiableWithinAt_const _
    · exact (differentiableAt_term (ne_pole_of_far (i := ⟨n, k⟩)
        (gap_le_dist_of_near h (mem_ball_iff_norm.1 hw).le))).differentiableWithinAt
  exact this.analyticAt (isOpen_ball.mem_nhds hz)

/-- The contribution of the other poles is small near a far pole. -/
lemma rest_small {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, ∀ (k : Fin (t n)) (z : ℂ),
    ‖z - pole ⟨n, k⟩‖ ≤ gap n / 2 → ‖rest ⟨n, k⟩ z‖ < η := by
  obtain ⟨N, hN⟩ : ∃ N, (1 / 2 : ℝ) ^ N < η / 4 :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  set C : ℝ := ∑ n ∈ Finset.range N, ∑ k : Fin (t n), ‖coef ⟨n, k⟩‖ with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hd : 0 < 2 * C / η + 1 := by positivity
  filter_upwards [tendsto_rho.eventually_ge_atTop (rho N + 2 * C / η + 2)] with n hn k z hz
  have hz1 : rho n - 1 ≤ ‖z‖ := by
    have h1 := norm_sub_norm_le (pole ⟨n, k⟩) z
    rw [norm_pole, norm_sub_rev] at h1
    dsimp only at h1
    linarith [gap_le_half n]
  rw [show rest ⟨n, k⟩ z = ∑ m ∈ Finset.range N, restBlock ⟨n, k⟩ m z
      + ∑' m, restBlock ⟨n, k⟩ (m + N) z from
    ((summable_restBlock _ z).sum_add_tsum_nat_add N).symm]
  have head : ‖∑ m ∈ Finset.range N, restBlock ⟨n, k⟩ m z‖ ≤ C / (2 * C / η + 1) := by
    refine (norm_sum_le _ _).trans ?_
    rw [hC, Finset.sum_div]
    refine Finset.sum_le_sum fun m hm ↦ (norm_sum_le _ _).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [← hC]
    split_ifs with h
    · rw [norm_zero]
      positivity
    · unfold term
      rw [norm_div]
      refine div_le_div_of_nonneg_left (norm_nonneg _) hd ?_
      have h1 := norm_sub_norm_le z (pole ⟨m, l⟩)
      rw [norm_pole] at h1
      dsimp only at h1
      have h2 : rho m ≤ rho N := strictMono_rho.monotone (Finset.mem_range.1 hm).le
      linarith
  have htail : ‖∑' m, restBlock ⟨n, k⟩ (m + N) z‖ ≤ 2 * (1 / 2) ^ N := by
    refine tsum_of_norm_bounded (g := fun m ↦ (1 / 2 : ℝ) ^ m * (1 / 2) ^ N)
      (hasSum_geometric_two.mul_right _) fun m ↦ ?_
    rw [← pow_add]
    exact norm_restBlock_le hz _
  have h3 : C / (2 * C / η + 1) < η / 2 := by
    rw [div_lt_iff₀ hd]
    have : η / 2 * (2 * C / η + 1) = C + η / 2 := by field_simp
    linarith
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ C / (2 * C / η + 1) + 2 * (1 / 2) ^ N := add_le_add head htail
    _ < η := by linarith

/-! ### Where the value `w` is taken -/

lemma near_pole {w z : ℂ} (hw : 2 * ‖w‖ + 20 ≤ ‖z‖) (hz : G z = w) :
    ∃ i, ‖z - pole i‖ ≤ 4 * eps i.1 := by
  by_contra h
  push Not at h
  have key : ‖∑' n, block n z‖ ≤ ‖z‖ / 2 + 3 := by
    by_cases hnear : ∃ i, ‖z - pole i‖ ≤ gap i.1 / 2
    · obtain ⟨i, hi⟩ := hnear
      have e : ∑' n, block n z = term i z + rest i z := by
        have := G_eq_rest i z
        unfold G at this
        linear_combination this
      rw [e]
      have he := eps_pos i.1
      have hr := rho_pos i.1
      have h1 : ‖term i z‖ ≤ 3 * rho i.1 / 8 := by
        unfold term
        rw [norm_div, div_le_iff₀ (lt_trans (by positivity) (h i))]
        calc ‖coef i‖ ≤ 3 / 2 * eps i.1 * rho i.1 := norm_coef_le i
          _ = 3 * rho i.1 / 8 * (4 * eps i.1) := by ring
          _ ≤ 3 * rho i.1 / 8 * ‖z - pole i‖ := mul_le_mul_of_nonneg_left (h i).le (by positivity)
      have h2 : rho i.1 ≤ ‖z‖ + 1 := by
        have := norm_sub_norm_le (pole i) z
        rw [norm_pole, norm_sub_rev] at this
        linarith [gap_le_half i.1]
      linarith [norm_add_le (term i z) (rest i z), norm_rest_le hi, norm_nonneg z]
    · push Not at hnear
      have : ‖∑' n, block n z‖ ≤ 2 := tsum_of_norm_bounded hasSum_geometric_two
        fun n ↦ norm_block_le fun k ↦ (hnear ⟨n, k⟩).le
      linarith [norm_nonneg z]
  have : ‖z‖ ≤ ‖w‖ + ‖∑' n, block n z‖ := by
    have e : z = w - ∑' n, block n z := by
      rw [← hz]; unfold G; ring
    calc ‖z‖ = ‖w - ∑' n, block n z‖ := by rw [← e]
      _ ≤ _ := norm_sub_le _ _
  linarith [norm_nonneg w]

/-- Next to each far pole the value `w` is taken exactly once. -/
lemma exists_root {w : ℂ} {i : Idx} (hi : 2 * ‖w‖ + 30 ≤ rho i.1) :
    ∃ z, ‖z - pole i‖ ≤ 4 * eps i.1 ∧ z ≠ pole i ∧ G z = w ∧
      ∀ z', ‖z' - pole i‖ ≤ 4 * eps i.1 → z' ≠ pole i → G z' = w → z' = z := by
  have he := eps_pos i.1
  have he1 := eps_le_one i.1
  have hr := rho_pos i.1
  have hr10 := ten_le_rho i.1
  set s : Set ℂ := closedBall (pole i) (4 * eps i.1) with hs
  set T : ℂ → ℂ := fun z ↦ pole i + coef i / (w - z - rest i z) with hT
  have hnear : ∀ z ∈ s, ‖z - pole i‖ ≤ gap i.1 / 2 := fun z hz ↦ by
    have := mem_closedBall_iff_norm.1 hz
    linarith [eps_le_gap i.1, gap_pos i.1]
  have hD : ∀ z ∈ s, rho i.1 / 2 ≤ ‖w - z - rest i z‖ := fun z hz ↦ by
    have h1 := norm_sub_norm_le (pole i) z
    rw [norm_pole, norm_sub_rev] at h1
    have h2 := mem_closedBall_iff_norm.1 hz
    have h3 := norm_rest_le (hnear z hz)
    have h4 : ‖z‖ ≤ ‖w - z - rest i z‖ + ‖w‖ + ‖rest i z‖ := by
      have e : z = -(w - z - rest i z) + w - rest i z := by ring
      calc ‖z‖ = ‖-(w - z - rest i z) + w - rest i z‖ := by rw [← e]
        _ ≤ ‖-(w - z - rest i z) + w‖ + ‖rest i z‖ := norm_sub_le _ _
        _ ≤ ‖-(w - z - rest i z)‖ + ‖w‖ + ‖rest i z‖ := by
            gcongr
            exact norm_add_le _ _
        _ = _ := by rw [norm_neg]
    linarith
  have hD0 : ∀ z ∈ s, w - z - rest i z ≠ 0 := fun z hz ↦
    norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hD z hz))
  have hTs : ∀ z ∈ s, ‖T z - pole i‖ ≤ 4 * eps i.1 := fun z hz ↦ by
    simp only [hT, add_sub_cancel_left, norm_div]
    refine (div_le_div₀ (by positivity) (norm_coef_le i) (by positivity) (hD z hz)).trans ?_
    have : 3 / 2 * eps i.1 * rho i.1 / (rho i.1 / 2) = 3 * eps i.1 := by field_simp
    rw [this]
    linarith
  have hmaps : MapsTo T s s := fun z hz ↦ mem_closedBall_iff_norm.2 (hTs z hz)
  have hlip : ∀ z ∈ s, ∀ z' ∈ s, ‖T z - T z'‖ ≤ ‖z - z'‖ / 2 := by
    intro z hz z' hz'
    have e : T z - T z' = coef i * ((w - z' - rest i z') - (w - z - rest i z))
        / ((w - z - rest i z) * (w - z' - rest i z')) := by
      simp only [hT]
      rw [add_sub_add_left_eq_sub, div_sub_div _ _ (hD0 z hz) (hD0 z' hz')]
      ring
    have h1 : ‖(w - z' - rest i z') - (w - z - rest i z)‖ ≤ 2 * ‖z - z'‖ := by
      have e' : (w - z' - rest i z') - (w - z - rest i z)
          = (z - z') + (rest i z - rest i z') := by ring
      rw [e', two_mul]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (lip_rest (hnear z hz) (hnear z' hz')))
    rw [e, norm_div, norm_mul, norm_mul]
    have h2 : (rho i.1 / 2) * (rho i.1 / 2)
        ≤ ‖w - z - rest i z‖ * ‖w - z' - rest i z'‖ :=
      mul_le_mul (hD z hz) (hD z' hz') (by positivity) (norm_nonneg _)
    refine (div_le_div₀ (by positivity)
      (mul_le_mul (norm_coef_le i) h1 (norm_nonneg _) (by positivity)) (by positivity) h2).trans ?_
    have : 3 / 2 * eps i.1 * rho i.1 * (2 * ‖z - z'‖) / (rho i.1 / 2 * (rho i.1 / 2))
        = ‖z - z'‖ * (12 * eps i.1 / rho i.1) := by
      field_simp
      ring
    rw [this, div_eq_mul_one_div ‖z - z'‖]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [div_le_iff₀ hr]
    linarith
  have hc : ContractingWith (1 / 2) (hmaps.restrict T s s) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have := hlip a a.2 b b.2
    push_cast
    simp only [MapsTo.val_restrict_apply]
    linarith
  obtain ⟨y, hy, hfix, -⟩ := hc.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    (x := pole i) (mem_closedBall_self (by positivity)) (edist_ne_top _ _)
  have hfix' : T y = y := hfix
  have hy1 : y ≠ pole i := by
    intro h
    have h1 : T y - pole i = 0 := by rw [hfix', h, sub_self]
    simp only [hT, add_sub_cancel_left] at h1
    rcases div_eq_zero_iff.1 h1 with h2 | h2
    · exact coef_ne_zero i h2
    · exact hD0 y hy h2
  have hiff : ∀ z ∈ s, z ≠ pole i → (G z = w ↔ T z = z) := by
    intro z hz hzp
    have h0 : z - pole i ≠ 0 := sub_ne_zero.2 hzp
    have h1 : G z = w ↔ coef i / (z - pole i) = w - z - rest i z := by
      rw [G_eq_rest i z, term]
      constructor <;> intro h <;> linear_combination h
    have h2 : T z = z ↔ coef i / (w - z - rest i z) = z - pole i := by
      simp only [hT]
      constructor <;> intro h <;> linear_combination h
    rw [h1, h2, div_eq_iff h0, div_eq_iff (hD0 z hz), mul_comm (w - z - rest i z)]
  refine ⟨y, mem_closedBall_iff_norm.1 hy, hy1, (hiff y hy hy1).2 hfix', fun z' h1 h2 h3 ↦ ?_⟩
  have hz' : z' ∈ s := mem_closedBall_iff_norm.2 h1
  have h4 := hlip z' hz' y hy
  rw [(hiff z' hz' h2).1 h3, hfix'] at h4
  have h5 : ‖z' - y‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h5)

/-! ### Orders -/

/-- The multiplicity of `z` as a root of `G z = w`. -/
noncomputable def ord (w z : ℂ) : ℕ := (meromorphicOrderAt (fun y ↦ G y - w) z).untop₀.toNat

lemma order_root {w : ℂ} {i : Idx} {z : ℂ} (hz : ‖z - pole i‖ ≤ 4 * eps i.1) (hz1 : z ≠ pole i)
    (hG : G z = w) : meromorphicOrderAt (fun y ↦ G y - w) z = 1 := by
  have he := eps_pos i.1
  have hg := gap_pos i.1
  have hmem : z ∈ ball (pole i) (gap i.1 / 2) := by
    rw [mem_ball_iff_norm]
    linarith [eps_le_gap i.1]
  have hS := analyticAt_rest hmem
  have hfun : (fun y ↦ G y - w) = fun y ↦ y + term i y + rest i y - w :=
    funext fun y ↦ by rw [G_eq_rest i y]
  have hz0 : z - pole i ≠ 0 := sub_ne_zero.2 hz1
  have hTa : AnalyticAt ℂ (term i) z := analyticAt_term hz1
  have hA : AnalyticAt ℂ (fun y ↦ y + term i y + rest i y - w) z :=
    ((analyticAt_id.fun_add hTa).fun_add hS).fun_sub analyticAt_const
  have hT : HasDerivAt (term i) (-(coef i) / (z - pole i) ^ 2) z := by
    have h := (hasDerivAt_const z (coef i)).fun_div ((hasDerivAt_id z).sub_const (pole i)) hz0
    have e : term i = fun y ↦ coef i / (id y - pole i) := rfl
    rw [e]
    exact h.congr_deriv (by simp [id])
  have hd : HasDerivAt (fun y ↦ y + term i y + rest i y - w)
      (1 + -(coef i) / (z - pole i) ^ 2 + deriv (rest i) z) z :=
    (((hasDerivAt_id z).fun_add hT).fun_add hS.differentiableAt.hasDerivAt).sub_const w
  have hS1 : ‖deriv (rest i) z‖ ≤ 1 := by
    have hlip : LipschitzOnWith 1 (rest i) (ball (pole i) (gap i.1 / 2)) := by
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
      exact lip_rest (mem_ball_iff_norm.1 ha).le (mem_ball_iff_norm.1 hb).le
    simpa using norm_deriv_le_of_lipschitzOn (isOpen_ball.mem_nhds hmem) hlip
  have hbig : 2 < ‖coef i / (z - pole i) ^ 2‖ := by
    rw [norm_div, norm_pow, lt_div_iff₀ (pow_pos (norm_pos_iff.2 hz0) 2)]
    have h1 : ‖z - pole i‖ ^ 2 ≤ (4 * eps i.1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    have h2 := le_norm_coef i
    have h3 : 2 * (4 * eps i.1) ^ 2 < eps i.1 * rho i.1 / 2 := by
      have h4 : 64 * eps i.1 < rho i.1 := by linarith [eps_le_one i.1, ten_le_rho i.1]
      nlinarith
    linarith
  have hne : 1 + -(coef i) / (z - pole i) ^ 2 + deriv (rest i) z ≠ 0 := by
    intro h0
    have e : coef i / (z - pole i) ^ 2 = 1 + deriv (rest i) z := by
      rw [neg_div] at h0
      linear_combination -h0
    rw [e] at hbig
    have := norm_add_le (1 : ℂ) (deriv (rest i) z)
    rw [norm_one] at this
    linarith
  have h0 : z + term i z + rest i z - w = 0 := by
    rw [← G_eq_rest i z, hG, sub_self]
  rw [hfun, hA.meromorphicOrderAt_eq,
    hA.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 (by rw [hd.deriv]; exact hne)]
  rfl

lemma order_pole (w : ℂ) (i : Idx) :
    meromorphicOrderAt (fun y ↦ G y - w) (pole i) = ((-1 : ℤ) : WithTop ℤ) := by
  have hm : MeromorphicAt (fun y ↦ G y - w) (pole i) :=
    (meromorphicAt_G _).sub (MeromorphicAt.const _ _)
  rw [meromorphicOrderAt_eq_int_iff hm]
  refine ⟨fun y ↦ coef i + (y - pole i) * (y + rest i y - w), ?_, ?_, ?_⟩
  · have hS := analyticAt_rest (mem_ball_self (x := pole i) (half_pos (gap_pos i.1)))
    exact analyticAt_const.add
      ((analyticAt_id.sub analyticAt_const).mul ((analyticAt_id.add hS).sub analyticAt_const))
  · simpa using coef_ne_zero i
  · refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
    have h0 : y - pole i ≠ 0 := sub_ne_zero.2 hy
    rw [G_eq_rest i y, term, zpow_neg_one, smul_eq_mul]
    field_simp
    ring

lemma eq_of_ord_ne_zero {w z : ℂ} (h : ord w z ≠ 0) : G z = w ∧ ∀ i, z ≠ pole i := by
  have hp : ∀ i, z ≠ pole i := by
    intro i hi
    apply h
    unfold ord
    rw [hi, order_pole]
    rfl
  refine ⟨?_, hp⟩
  by_contra hne
  apply h
  have hA : AnalyticAt ℂ (fun y ↦ G y - w) z := (analyticAt_G hp).sub analyticAt_const
  have h0 : analyticOrderAt (fun y ↦ G y - w) z = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (sub_ne_zero.2 hne))
  unfold ord
  rw [hA.meromorphicOrderAt_eq, h0]
  rfl

/-! ### The counting functions -/

lemma aPointCount_G (r : ℝ) (w : ℂ) :
    aPointCount G r w = ∑ᶠ z, (ball (0 : ℂ) r).indicator (ord w) z := by
  unfold aPointCount
  refine finsum_congr fun z ↦ ?_
  have hm : MeromorphicOn (fun y ↦ G y - w) (ball (0 : ℂ) r) := fun y _ ↦
    (meromorphicAt_G y).sub (MeromorphicAt.const _ _)
  by_cases hz : z ∈ ball (0 : ℂ) r
  · rw [MeromorphicOn.divisor_apply hm hz, indicator_of_mem hz]
    rfl
  · rw [indicator_of_notMem hz, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]
    rfl

lemma finite_ord (r : ℝ) (w : ℂ) :
    (Function.support ((ball (0 : ℂ) r).indicator (ord w))).Finite := by
  have hm : MeromorphicOn (fun y ↦ G y - w) (closedBall (0 : ℂ) r) := fun y _ ↦
    (meromorphicAt_G y).sub (MeromorphicAt.const _ _)
  refine ((MeromorphicOn.divisor (fun y ↦ G y - w) (closedBall (0 : ℂ) r)).finiteSupport
    (isCompact_closedBall _ _)).subset fun z hz ↦ ?_
  rw [Function.mem_support] at hz ⊢
  have hzb : z ∈ ball (0 : ℂ) r := mem_of_indicator_ne_zero hz
  rw [indicator_of_mem hzb] at hz
  rw [MeromorphicOn.divisor_apply hm (ball_subset_closedBall hzb)]
  intro h0
  apply hz
  unfold ord
  rw [h0]
  rfl

lemma card_le_count {r : ℝ} {w : ℂ} (s : Finset ℂ) (hs : ∀ z ∈ s, ‖z‖ < r ∧ ord w z = 1) :
    s.card ≤ aPointCount G r w := by
  rw [aPointCount_G, finsum_eq_sum_of_support_subset _
    (s := (finite_ord r w).toFinset ∪ s) (by simp)]
  calc s.card = ∑ z ∈ s, 1 := by simp
    _ ≤ ∑ z ∈ s, (ball (0 : ℂ) r).indicator (ord w) z := by
        refine Finset.sum_le_sum fun z hz ↦ ?_
        have hzb : z ∈ ball (0 : ℂ) r := by simpa using (hs z hz).1
        rw [indicator_of_mem hzb, (hs z hz).2]
    _ ≤ _ := Finset.sum_le_sum_of_subset Finset.subset_union_right

lemma count_le {r R : ℝ} {w : ℂ} (s : Finset ℂ)
    (hs : ∀ z, ‖z‖ < r → R ≤ ‖z‖ → ord w z ≠ 0 → z ∈ s ∧ ord w z = 1) :
    aPointCount G r w ≤ aPointCount G R w + s.card := by
  set U := (finite_ord r w).toFinset ∪ (finite_ord R w).toFinset ∪ s with hU
  have h1 : Function.support ((ball (0 : ℂ) r).indicator (ord w)) ⊆ U := fun z hz ↦ by
    rw [hU]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ ((finite_ord r w).mem_toFinset.2 hz))
  have h2 : Function.support ((ball (0 : ℂ) R).indicator (ord w)) ⊆ U := fun z hz ↦ by
    rw [hU]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ ((finite_ord R w).mem_toFinset.2 hz))
  rw [aPointCount_G, aPointCount_G, finsum_eq_sum_of_support_subset _ h1,
    finsum_eq_sum_of_support_subset _ h2]
  calc ∑ z ∈ U, (ball (0 : ℂ) r).indicator (ord w) z
      ≤ ∑ z ∈ U, ((ball (0 : ℂ) R).indicator (ord w) z + if z ∈ s then 1 else 0) := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        by_cases hr : z ∈ ball (0 : ℂ) r
        swap
        · rw [indicator_of_notMem hr]; exact Nat.zero_le _
        rw [indicator_of_mem hr]
        by_cases hR : ‖z‖ < R
        · have hzR : z ∈ ball (0 : ℂ) R := by simpa using hR
          rw [indicator_of_mem hzR]
          exact Nat.le_add_right _ _
        · by_cases h0 : ord w z = 0
          · rw [h0]; exact Nat.zero_le _
          obtain ⟨h3, h4⟩ := hs z (by simpa using hr) (not_lt.1 hR) h0
          rw [if_pos h3, h4]
          exact Nat.le_add_left _ _
    _ = ∑ z ∈ U, (ball (0 : ℂ) R).indicator (ord w) z + (U.filter (· ∈ s)).card := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    _ ≤ _ := Nat.add_le_add_left
        (Finset.card_le_card fun z hz ↦ (Finset.mem_filter.1 hz).2) _

lemma poleCount_G {r : ℝ} (s : Finset Idx) (hs : ∀ i, i ∈ s ↔ rho i.1 < r) :
    poleCount G r = s.card := by
  have hm : MeromorphicOn G (ball (0 : ℂ) r) := fun y _ ↦ meromorphicAt_G y
  have key : ∀ z, Int.toNat (-(MeromorphicOn.divisor G (ball (0 : ℂ) r) z))
      = if z ∈ s.image pole then 1 else 0 := by
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) r
    · rw [MeromorphicOn.divisor_apply hm hz]
      by_cases hp : ∃ i, z = pole i
      · obtain ⟨i, rfl⟩ := hp
        have hi : i ∈ s := (hs i).2 (by simpa [norm_pole] using hz)
        rw [if_pos (Finset.mem_image_of_mem _ hi)]
        have := order_pole 0 i
        simp only [sub_zero] at this
        rw [this]
        rfl
      · push Not at hp
        rw [if_neg]
        · have h0 := (analyticAt_G hp).meromorphicOrderAt_nonneg
          have : 0 ≤ (meromorphicOrderAt G z).untop₀ := WithTop.untop₀_nonneg.2 h0
          omega
        · intro h
          obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
          exact hp i hi.symm
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz, if_neg]
      · rfl
      intro h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
      exact hz (by simpa [norm_pole] using (hs i).1 hi)
  unfold poleCount
  rw [finsum_congr key, finsum_eq_sum_of_support_subset (s := s.image pole)]
  · rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_image_of_injective _ pole_injective]
  · intro z hz
    by_contra h
    exact hz (if_neg h)

/-! ### The clusters -/

def below (N : ℕ) : Finset Idx := (Finset.range N).sigma fun _ ↦ Finset.univ

lemma mem_below {N : ℕ} {i : Idx} : i ∈ below N ↔ i.1 < N := by simp [below]

lemma card_below (N : ℕ) : (below N).card = ∑ n ∈ Finset.range N, t n := by
  simp [below, Finset.card_sigma]

lemma card_below_le (N : ℕ) : (below N).card ≤ 2 * (N + 1).factorial := by
  induction N with
  | zero => simp [card_below]
  | succ N ih =>
    rw [card_below, Finset.sum_range_succ, ← card_below]
    have h1 : 2 * (N + 1).factorial ≤ (N + 2).factorial := by
      rw [Nat.factorial_succ (N + 1)]
      exact Nat.mul_le_mul_right _ (by omega)
    have h2 : t N = (N + 2).factorial := rfl
    have h3 : N + 1 + 1 = N + 2 := rfl
    rw [h3]
    omega

lemma growth (M C : ℕ) : ∀ᶠ N in atTop, M * (C + (below N).card) < t N := by
  filter_upwards [eventually_ge_atTop (M * (C + 2))] with N hN
  have h1 : 1 ≤ (N + 1).factorial := Nat.factorial_pos _
  have h2 : C + (below N).card ≤ (C + 2) * (N + 1).factorial := by
    rw [add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ h1) (card_below_le N)
  calc M * (C + (below N).card) ≤ M * ((C + 2) * (N + 1).factorial) := Nat.mul_le_mul_left _ h2
    _ = M * (C + 2) * (N + 1).factorial := by rw [mul_assoc]
    _ < (N + 2) * (N + 1).factorial := Nat.mul_lt_mul_of_pos_right (by omega) h1
    _ = t N := (Nat.factorial_succ (N + 1)).symm

lemma poleCount_rho (N : ℕ) : poleCount G (rho N) = (below N).card :=
  poleCount_G _ fun i ↦ by rw [mem_below, strictMono_rho.lt_iff_lt]

lemma poleCount_rho_add {N : ℕ} {η : ℝ} (h0 : 0 < η) (h1 : η < 10) :
    poleCount G (rho N + η) = (below (N + 1)).card := by
  refine poleCount_G _ fun i ↦ ?_
  rw [mem_below]
  constructor
  · intro h
    have := strictMono_rho.monotone (Nat.le_of_lt_succ h)
    linarith
  · intro h
    by_contra hc
    have := rho_add_le (show N < i.1 by omega)
    linarith

/-- All `w`-points next to the poles of cluster `n` lie inside the circle of radius `ρₙ`. -/
def In (w : ℂ) (n : ℕ) : Prop := ∀ (k : Fin (t n)) (z : ℂ), ‖z - pole ⟨n, k⟩‖ ≤ 4 * eps n →
  z ≠ pole ⟨n, k⟩ → G z = w → ‖z‖ < rho n

/-- All `w`-points next to the poles of cluster `n` lie well outside that circle. -/
def Out (w : ℂ) (n : ℕ) : Prop := ∀ (k : Fin (t n)) (z : ℂ), ‖z - pole ⟨n, k⟩‖ ≤ 4 * eps n →
  z ≠ pole ⟨n, k⟩ → G z = w → rho n + eps n / rho n ^ 2 < ‖z‖

noncomputable def root (w : ℂ) (i : Idx) : ℂ :=
  if h : 2 * ‖w‖ + 30 ≤ rho i.1 then (exists_root h).choose else 0

lemma root_spec {w : ℂ} {i : Idx} (h : 2 * ‖w‖ + 30 ≤ rho i.1) :
    ‖root w i - pole i‖ ≤ 4 * eps i.1 ∧ root w i ≠ pole i ∧ G (root w i) = w ∧
      ∀ z', ‖z' - pole i‖ ≤ 4 * eps i.1 → z' ≠ pole i → G z' = w → z' = root w i := by
  unfold root
  rw [dif_pos h]
  exact (exists_root h).choose_spec

lemma ord_root {w : ℂ} {i : Idx} (h : 2 * ‖w‖ + 30 ≤ rho i.1) : ord w (root w i) = 1 := by
  obtain ⟨h1, h2, h3, -⟩ := root_spec h
  unfold ord
  rw [order_root h1 h2 h3]
  rfl

lemma t_le_count {w : ℂ} {N : ℕ} (hN : 2 * ‖w‖ + 30 ≤ rho N) (h : In w N) :
    t N ≤ aPointCount G (rho N) w := by
  set s := Finset.univ.image (fun k : Fin (t N) ↦ root w ⟨N, k⟩) with hs
  have inj : Function.Injective (fun k : Fin (t N) ↦ root w ⟨N, k⟩) := by
    intro k l hkl
    by_contra hne
    obtain ⟨hk, -⟩ := root_spec (w := w) (i := ⟨N, k⟩) hN
    obtain ⟨hl, -⟩ := root_spec (w := w) (i := ⟨N, l⟩) hN
    have hsep := gap_le_dist (i := ⟨N, k⟩) (j := ⟨N, l⟩) (by simpa using hne)
    simp only at hkl hk hl hsep
    rw [← hkl] at hl
    have h3 := norm_sub_le_norm_sub_add_norm_sub (pole ⟨N, k⟩) (root w ⟨N, k⟩) (pole ⟨N, l⟩)
    rw [norm_sub_rev (pole ⟨N, k⟩) (root w ⟨N, k⟩)] at h3
    linarith [eps_le_gap N, gap_pos N]
  calc t N = s.card := by
        rw [hs, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := by
        refine card_le_count s fun z hz ↦ ?_
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨h1, h2, h3, -⟩ := root_spec (w := w) (i := ⟨N, k⟩) hN
        exact ⟨h k _ h1 h2 h3, ord_root hN⟩

lemma norm_root_le {w : ℂ} {i : Idx} (h : 2 * ‖w‖ + 30 ≤ rho i.1) : ‖root w i‖ ≤ rho i.1 + 1 := by
  obtain ⟨h1, -⟩ := root_spec h
  have h2 := norm_sub_norm_le (root w i) (pole i)
  rw [norm_pole] at h2
  linarith [eps_le_one i.1]

lemma count_pos {w : ℂ} {N₀ N : ℕ} {r : ℝ} (hN₀ : 2 * ‖w‖ + 30 ≤ rho N₀) (h : N₀ < N)
    (hr : rho N ≤ r) : 0 < aPointCount G r w := by
  set i : Idx := ⟨N₀, ⟨0, Nat.factorial_pos _⟩⟩ with hi
  have : ({root w i} : Finset ℂ).card ≤ aPointCount G r w := by
    refine card_le_count _ fun z hz ↦ ?_
    rw [Finset.mem_singleton] at hz
    subst hz
    refine ⟨?_, ord_root hN₀⟩
    have h1 : ‖root w i‖ ≤ rho N₀ + 1 := norm_root_le hN₀
    linarith [rho_add_le h]
  rw [Finset.card_singleton] at this
  omega

lemma count_le_of_out {w : ℂ} {N : ℕ} {r : ℝ} (hN : 2 * ‖w‖ + 50 ≤ rho N) (hr : rho N ≤ r)
    (hr' : r ≤ rho N + eps N / rho N ^ 2) (h : Out w N) :
    aPointCount G r w ≤ aPointCount G (2 * ‖w‖ + 40) w + (below N).card := by
  refine (count_le (R := 2 * ‖w‖ + 40) ((below N).image (root w)) fun z hz hR h0 ↦ ?_).trans
    (Nat.add_le_add_left Finset.card_image_le _)
  obtain ⟨hG, hp⟩ := eq_of_ord_ne_zero h0
  obtain ⟨i, hi⟩ := near_pole (w := w) (by linarith) hG
  have h4 : 4 * eps i.1 ≤ 1 := by linarith [eps_le_one i.1]
  have hzi : ‖z‖ ≤ rho i.1 + 1 := by
    have := norm_sub_norm_le z (pole i)
    rw [norm_pole] at this
    linarith
  have hrho : 2 * ‖w‖ + 30 ≤ rho i.1 := by linarith
  have hz_eq : z = root w i := (root_spec hrho).2.2.2 z hi (hp i) hG
  have hord : ord w z = 1 := by
    rw [hz_eq]
    exact ord_root hrho
  refine ⟨Finset.mem_image.2 ⟨i, mem_below.2 ?_, hz_eq.symm⟩, hord⟩
  by_contra hlt
  have hη : eps N / rho N ^ 2 ≤ 1 := by
    have h1 : 1 ≤ rho N ^ 2 := one_le_pow₀ (by linarith [ten_le_rho N])
    exact (div_le_self (eps_pos N).le h1).trans (by linarith [eps_le_one N])
  rcases (not_lt.1 hlt).eq_or_lt with heq | hlt'
  · obtain ⟨n, k⟩ := i
    dsimp only at heq hi hp
    subst heq
    have := h k z hi (hp _) hG
    linarith
  · have h1 := rho_add_le hlt'
    have h2 : rho i.1 ≤ ‖z‖ + 1 := by
      have := norm_sub_norm_le (pole i) z
      rw [norm_pole, norm_sub_rev] at this
      linarith
    linarith

/-! ### On which side of the circle -/

lemma norm_sq_root (w : ℂ) (Q κ : ℝ) (hκ : 0 < κ) : ∀ᶠ n in atTop, ‖q n‖ ≤ Q →
    ∀ (k : Fin (t n)) (z : ℂ), ‖z - pole ⟨n, k⟩‖ ≤ 4 * eps n → z ≠ pole ⟨n, k⟩ → G z = w →
      ∃ X d : ℝ, |X - ((w - q n) * conj (uni ⟨n, k⟩)).im| ≤ κ / 2 ∧ d ≤ 9 * eps n ^ 2 ∧ 0 ≤ d ∧
        ‖z‖ ^ 2 = rho n ^ 2 - 2 * eps n * X + d := by
  have heps : ∀ᶠ n in atTop, eps n < κ / 48 := by
    have : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    filter_upwards [this.eventually_lt_const (show 0 < κ / 48 by positivity)] with n hn
    exact (eps_le_pow n).trans_lt hn
  filter_upwards [rest_small (η := κ / 8) (by positivity), heps,
    tendsto_rho.eventually_ge_atTop (2 * ‖w‖ + 6 + 16 * (‖w‖ + |Q|) * (‖w‖ + 3) / κ)]
    with n hS he hρ hq k z hz hzp hGz
  set i : Idx := ⟨n, k⟩ with hi
  have hfr : 0 ≤ 16 * (‖w‖ + |Q|) * (‖w‖ + 3) / κ := by positivity
  have he0 := eps_pos n
  have he1 := eps_le_one n
  have hr := rho_pos n
  have hr10 := ten_le_rho n
  have hz2 : ‖z - pole i‖ ≤ gap n / 2 := by linarith [eps_le_gap n, gap_pos n]
  set S := rest i z with hSd
  set δ := z - pole i with hδd
  set D := w - z - S with hDd
  have hS1 : ‖S‖ < κ / 8 := hS k z hz2
  have hS2 : ‖S‖ ≤ 2 := norm_rest_le (i₀ := i) hz2
  have hδ0 : δ ≠ 0 := sub_ne_zero.2 hzp
  have hD1 : D = coef i / δ := by
    have := G_eq_rest i z
    rw [hGz, term] at this
    rw [hDd]
    linear_combination this
  have hD0 : D ≠ 0 := by
    rw [hD1]
    exact div_ne_zero (coef_ne_zero i) hδ0
  have hδ1 : δ = coef i / D := by
    rw [eq_div_iff hD0, hD1]
    field_simp
  have hδ4 : ‖δ‖ ≤ 4 * eps n := hz
  have hDv : D = (w - δ - S) - pole i := by rw [hDd, hδd]; ring
  have hDn : rho n / 2 ≤ ‖D‖ := by
    have h1 : ‖pole i‖ ≤ ‖D‖ + ‖w - δ - S‖ := by
      have e : pole i = -D + (w - δ - S) := by rw [hDv]; ring
      calc ‖pole i‖ = ‖-D + (w - δ - S)‖ := by rw [← e]
        _ ≤ ‖-D‖ + ‖w - δ - S‖ := norm_add_le _ _
        _ = _ := by rw [norm_neg]
    have h2 : ‖w - δ - S‖ ≤ ‖w‖ + ‖δ‖ + ‖S‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    rw [norm_pole] at h1
    simp only [hi] at h1
    linarith
  have hδ3 : ‖δ‖ ≤ 3 * eps n := by
    rw [hδ1, norm_div]
    refine (div_le_div₀ (by positivity) (norm_coef_le i) (by positivity) hDn).trans_eq ?_
    simp only [hi]
    field_simp
  set h := (q n - w + δ + S) / D with hhd
  have hδu : δ = I * (eps n : ℂ) * uni i * (1 + h) := by
    have e : 1 + h = (q n - pole i) / D := by
      rw [hhd, eq_div_iff hD0, add_mul, one_mul, div_mul_cancel₀ _ hD0, hDd, hδd]
      ring
    rw [e, hδ1, coef]
    simp only [hi]
    ring
  have huu : uni i * conj (uni i) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, norm_uni]
    norm_num
  have hre : (δ * conj (uni i)).re = -(eps n * h.im) := by
    have e : δ * conj (uni i) = I * ((eps n : ℂ) * (1 + h)) := by
      rw [hδu]
      linear_combination (I * (eps n : ℂ) * (1 + h)) * huu
    rw [e, I_mul_re, im_ofReal_mul, add_im, one_im, zero_add]
  have hsq : ‖z‖ ^ 2 = rho n ^ 2 - 2 * eps n * (rho n * h.im) + ‖δ‖ ^ 2 := by
    have e : z = δ + pole i := by rw [hδd]; ring
    have h1 : (δ * conj (pole i)).re = rho n * (δ * conj (uni i)).re := by
      have : δ * conj (pole i) = (rho n : ℂ) * (δ * conj (uni i)) := by
        simp only [pole, hi, map_mul, conj_ofReal]
        ring
      rw [this, re_ofReal_mul]
    have h2 : normSq (pole i) = rho n ^ 2 := by
      rw [normSq_eq_norm_sq, norm_pole]
    conv_lhs => rw [e]
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_add, h1, h2, hre]
    ring
  refine ⟨rho n * h.im, ‖δ‖ ^ 2, ?_, ?_, sq_nonneg _, hsq⟩
  swap
  · calc ‖δ‖ ^ 2 ≤ (3 * eps n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hδ3 2
      _ = 9 * eps n ^ 2 := by ring
  set v := w - δ - S with hvd
  have hv : ‖v‖ ≤ ‖w‖ + 3 := by
    have h2 : ‖v‖ ≤ ‖w‖ + ‖δ‖ + ‖S‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    linarith
  have hden : (rho n : ℂ) * uni i - v = -D := by
    rw [hDv]
    simp only [pole, hi]
    ring
  have hX : (rho n : ℂ) * h - (w - q n) * conj (uni i)
      = (-((rho n : ℂ) * (δ + S)) + (w - q n) * conj (uni i) * v) / (-D) := by
    have hD0' : -D ≠ 0 := neg_ne_zero.2 hD0
    have e1 : h * (-D) = w - q n - δ - S := by
      rw [hhd, mul_neg, div_mul_cancel₀ _ hD0]
      ring
    rw [eq_div_iff hD0', sub_mul, mul_assoc, e1, ← hden]
    linear_combination (-(rho n : ℂ) * (w - q n)) * huu
  have him : rho n * h.im - ((w - q n) * conj (uni i)).im
      = ((rho n : ℂ) * h - (w - q n) * conj (uni i)).im := by
    rw [sub_im, im_ofReal_mul]
  rw [him]
  refine (abs_im_le_norm _).trans ?_
  rw [hX, norm_div, norm_neg]
  have hwq : ‖w - q n‖ ≤ ‖w‖ + |Q| :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (hq.trans (le_abs_self _)))
  have hnum : ‖-((rho n : ℂ) * (δ + S)) + (w - q n) * conj (uni i) * v‖
      ≤ rho n * (‖δ‖ + ‖S‖) + (‖w‖ + |Q|) * (‖w‖ + 3) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg, norm_mul, norm_real, Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hr.le
    · rw [norm_mul, norm_mul, RCLike.norm_conj, norm_uni, mul_one]
      exact mul_le_mul hwq hv (norm_nonneg _) (by positivity)
  have hbig : 16 * (‖w‖ + |Q|) * (‖w‖ + 3) ≤ rho n * κ := by
    rw [← div_le_iff₀ hκ]
    linarith [norm_nonneg w]
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hDn)]
  refine hnum.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hDn (by positivity)))
  have h5 : ‖δ‖ + ‖S‖ ≤ 3 * κ / 16 := by linarith
  have h6 : rho n * (‖δ‖ + ‖S‖) ≤ rho n * (3 * κ / 16) := mul_le_mul_of_nonneg_left h5 hr.le
  have h7 : 0 ≤ rho n * κ := by positivity
  linarith

lemma radial (w : ℂ) (Q κ : ℝ) (hκ : 0 < κ) : ∀ᶠ n in atTop, ‖q n‖ ≤ Q →
    ((∀ k : Fin (t n), κ ≤ ((w - q n) * conj (uni ⟨n, k⟩)).im) → In w n) ∧
    ((∀ k : Fin (t n), ((w - q n) * conj (uni ⟨n, k⟩)).im ≤ -κ) → Out w n) := by
  have heps : ∀ᶠ n in atTop, eps n < κ / 48 := by
    have : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    filter_upwards [this.eventually_lt_const (show 0 < κ / 48 by positivity)] with n hn
    exact (eps_le_pow n).trans_lt hn
  filter_upwards [norm_sq_root w Q κ hκ, heps, tendsto_rho.eventually_ge_atTop (4 / κ + 1)]
    with n hn he hρ hq
  have he0 := eps_pos n
  have hr := rho_pos n
  constructor
  · intro hsign k z hz hzp hGz
    obtain ⟨X, d, hX, hd, -, hsq⟩ := hn hq k z hz hzp hGz
    have hX1 : κ / 2 ≤ X := by
      have := (abs_le.1 hX).1
      linarith [hsign k]
    have h1 : eps n * κ ≤ eps n * (2 * X) := mul_le_mul_of_nonneg_left (by linarith) he0.le
    have h2 : eps n * (9 * eps n) < eps n * κ := mul_lt_mul_of_pos_left (by linarith) he0
    have h3 : ‖z‖ ^ 2 < rho n ^ 2 := by nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 h3
  · intro hsign k z hz hzp hGz
    obtain ⟨X, d, hX, -, hd, hsq⟩ := hn hq k z hz hzp hGz
    have hX1 : X ≤ -(κ / 2) := by
      have := (abs_le.1 hX).2
      linarith [hsign k]
    have h1 : eps n * κ ≤ eps n * (-(2 * X)) := mul_le_mul_of_nonneg_left (by linarith) he0.le
    have h2 : rho n ^ 2 + eps n * κ ≤ ‖z‖ ^ 2 := by nlinarith
    have h3 : (rho n + eps n / rho n ^ 2) ^ 2 < rho n ^ 2 + eps n * κ := by
      have e : (rho n + eps n / rho n ^ 2) ^ 2
          = rho n ^ 2 + eps n * (2 / rho n + eps n / rho n ^ 4) := by
        field_simp
        ring
      rw [e]
      have h4 : 2 / rho n < κ / 2 := by
        rw [div_lt_iff₀ hr]
        have : 4 / κ * κ = 4 := div_mul_cancel₀ _ hκ.ne'
        nlinarith
      have h5 : eps n / rho n ^ 4 ≤ eps n :=
        div_le_self he0.le (one_le_pow₀ (by linarith [ten_le_rho n]))
      have h6 : eps n * (2 / rho n + eps n / rho n ^ 4) < eps n * κ :=
        mul_lt_mul_of_pos_left (by linarith) he0
      linarith
    have h4 : (rho n + eps n / rho n ^ 2) ^ 2 < ‖z‖ ^ 2 := h3.trans_le h2
    exact (pow_lt_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h4

/-! ### The dense choice of `q` and `θ` -/

lemma approx (q₀ e₀ : ℂ) (he : ‖e₀‖ = 1) (B σ : ℝ) (hB : 0 ≤ B) (hσ : 0 < σ) (N : ℕ) :
    ∃ n ≥ N, ‖q n‖ ≤ ‖q₀‖ + 1 ∧ ∀ (k : Fin (t n)) (w : ℂ), ‖w - q₀‖ ≤ B →
      |((w - q n) * conj (uni ⟨n, k⟩)).im - ((w - q₀) * conj e₀).im| < σ := by
  set τ : ℝ := min 1 (σ / (2 * (B + 1))) with hτ
  have hτ0 : 0 < τ := lt_min one_pos (by positivity)
  set V : Set (ℂ × ℝ) := {x | ‖x.1 - q₀‖ < τ ∧ ‖exp (I * (x.2 : ℂ)) - e₀‖ < τ} with hV
  have hVo : IsOpen V := by
    have c1 : Continuous fun x : ℂ × ℝ ↦ ‖x.1 - q₀‖ := by fun_prop
    have c2 : Continuous fun x : ℂ × ℝ ↦ ‖exp (I * (x.2 : ℂ)) - e₀‖ := by fun_prop
    exact IsOpen.inter (isOpen_lt c1 continuous_const) (isOpen_lt c2 continuous_const)
  have hVne : V.Nonempty := by
    refine ⟨(q₀, arg e₀), by simpa using hτ0, ?_⟩
    have h := norm_mul_exp_arg_mul_I e₀
    rw [he, ofReal_one, one_mul, mul_comm] at h
    simpa [h] using hτ0
  obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq (ℂ × ℝ)).exists_mem_open hVo hVne
  obtain ⟨j, hj⟩ := exists_nat_ge (max (N : ℝ) (2 * B / σ))
  set n := Nat.pair m j with hn
  have hjn : j ≤ n := Nat.right_le_pair _ _
  have hnode : node n = TopologicalSpace.denseSeq (ℂ × ℝ) m := by
    rw [node, hn, Nat.unpair_pair]
  have hq : ‖q n - q₀‖ < τ := by
    rw [q, hnode]; exact hm.1
  have hth : ‖exp (I * (th n : ℂ)) - e₀‖ < τ := by
    rw [th, hnode]; exact hm.2
  have hnN : N ≤ n := by
    have : (N : ℝ) ≤ j := (le_max_left _ _).trans hj
    exact le_trans (by exact_mod_cast this) hjn
  refine ⟨n, hnN, ?_, fun k w hw ↦ ?_⟩
  · have := norm_sub_norm_le (q n) q₀
    linarith [min_le_left (1 : ℝ) (σ / (2 * (B + 1)))]
  have hu : ‖uni ⟨n, k⟩ - exp (I * (th n : ℂ))‖ ≤ 1 / (n + 1) := by
    have e : uni ⟨n, k⟩ - exp (I * (th n : ℂ))
        = exp (I * (th n : ℂ)) * (exp (I * ((((k : ℕ) : ℝ) * gap n : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← exp_add, uni]
      congr 2
      push_cast
      ring
    have h1 : ‖exp (I * (th n : ℂ))‖ = 1 := by
      rw [mul_comm]; exact norm_exp_ofReal_mul_I _
    rw [e, norm_mul, h1, one_mul]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (gap_pos n).le)]
    have hk : ((k : ℕ) : ℝ) ≤ t n := by exact_mod_cast k.2.le
    refine (mul_le_mul_of_nonneg_right hk (gap_pos n).le).trans_eq ?_
    have := t_pos n
    unfold gap
    field_simp
  have hue : ‖uni ⟨n, k⟩ - e₀‖ ≤ 1 / (n + 1) + τ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (exp (I * (th n : ℂ))) _).trans ?_
    exact add_le_add hu hth.le
  have e : (w - q n) * conj (uni ⟨n, k⟩) - (w - q₀) * conj e₀
      = -(q n - q₀) * conj (uni ⟨n, k⟩) + (w - q₀) * conj (uni ⟨n, k⟩ - e₀) := by
    rw [map_sub]; ring
  rw [← sub_im, e]
  refine (abs_im_le_norm _).trans_lt ((norm_add_le _ _).trans_lt ?_)
  rw [norm_mul, norm_mul, norm_neg, RCLike.norm_conj, RCLike.norm_conj, norm_uni, mul_one]
  have h2 : ‖w - q₀‖ * ‖uni ⟨n, k⟩ - e₀‖ ≤ B * (1 / (n + 1) + τ) :=
    mul_le_mul hw hue (norm_nonneg _) hB
  have h3 : τ * (B + 1) ≤ σ / 2 := by
    calc τ * (B + 1) ≤ σ / (2 * (B + 1)) * (B + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = σ / 2 := by field_simp
  have h4 : B * (1 / (n + 1)) < σ / 2 := by
    have h5 : 2 * B / σ ≤ n := by
      refine (le_max_right _ _).trans (hj.trans ?_)
      exact_mod_cast hjn
    rw [div_le_iff₀ hσ] at h5
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-! ### The three kinds of pairs -/

lemma eta_small (n : ℕ) : 0 < eps n / rho n ^ 2 ∧ eps n / rho n ^ 2 < 10 := by
  have h0 := eps_pos n
  have h1 := rho_pos n
  refine ⟨by positivity, ?_⟩
  have h2 : 1 ≤ rho n ^ 2 := one_le_pow₀ (by linarith [ten_le_rho n])
  exact (div_le_self h0.le h2).trans_lt (by linarith [eps_le_one n])

lemma finite_finite {a b : ℂ} (hab : a ≠ b) (M : ℕ) (R : ℝ) :
    ∃ r : ℝ, R < r ∧ 0 < aPointCount G r b ∧ M * aPointCount G r b < aPointCount G r a := by
  set d := a - b with hd
  have hd0 : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  set q₀ := (a + b) / 2 with hq₀
  set e₀ : ℂ := -I * d / (‖d‖ : ℂ) with he₀
  have he : ‖e₀‖ = 1 := by
    rw [he₀, norm_div, norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_of_nonneg hd0.le,
      div_self hd0.ne']
  have hc : conj e₀ = I * conj d / (‖d‖ : ℂ) := by
    rw [he₀, map_div₀, map_mul, map_neg, conj_I, neg_neg, conj_ofReal]
  have hdd : d * conj d = (‖d‖ : ℂ) * (‖d‖ : ℂ) := by
    rw [mul_conj, normSq_eq_norm_sq]; push_cast; ring
  have hne : (‖d‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hd0.ne'
  have hda : (a - q₀) * conj e₀ = I * ((‖d‖ / 2 : ℝ) : ℂ) := by
    have : a - q₀ = d / 2 := by rw [hq₀, hd]; ring
    rw [this, hc]
    push_cast
    field_simp
    linear_combination hdd
  have hdb : (b - q₀) * conj e₀ = -(I * ((‖d‖ / 2 : ℝ) : ℂ)) := by
    have : b - q₀ = -(a - q₀) := by rw [hq₀]; ring
    rw [this, neg_mul, hda]
  have ha : ((a - q₀) * conj e₀).im = ‖d‖ / 2 := by
    rw [hda, I_mul_im, ofReal_re]
  have hb : ((b - q₀) * conj e₀).im = -(‖d‖ / 2) := by
    rw [hdb, neg_im, I_mul_im, ofReal_re]
  have hBa : ‖a - q₀‖ ≤ ‖d‖ / 2 := by
    have : a - q₀ = d / 2 := by rw [hq₀, hd]; ring
    rw [this, norm_div, RCLike.norm_ofNat]
  have hBb : ‖b - q₀‖ ≤ ‖d‖ / 2 := by
    have : b - q₀ = -(d / 2) := by rw [hq₀, hd]; ring
    rw [this, norm_neg, norm_div, RCLike.norm_ofNat]
  obtain ⟨N₀, hN₀⟩ := (tendsto_rho.eventually_ge_atTop (2 * ‖b‖ + 30)).exists
  have ev := (radial a (‖q₀‖ + 1) (‖d‖ / 4) (by positivity)).and <|
    (radial b (‖q₀‖ + 1) (‖d‖ / 4) (by positivity)).and <|
    (growth M (aPointCount G (2 * ‖b‖ + 40) b)).and <|
    (tendsto_rho.eventually_ge_atTop (2 * ‖a‖ + 30)).and <|
    (tendsto_rho.eventually_ge_atTop (2 * ‖b‖ + 50)).and <|
    (tendsto_rho.eventually_gt_atTop R).and (eventually_gt_atTop N₀)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ev
  obtain ⟨n, hn, hq, happ⟩ := approx q₀ e₀ he (‖d‖ / 2) (‖d‖ / 4) (by positivity)
    (by positivity) N₁
  obtain ⟨hra, hrb, hgrow, ha30, hb50, hR, hlt⟩ := hN₁ n hn
  have hIn : In a n := (hra hq).1 fun k ↦ by
    have := (abs_lt.1 (happ k a hBa)).1
    rw [ha] at this
    linarith
  have hOut : Out b n := (hrb hq).2 fun k ↦ by
    have := (abs_lt.1 (happ k b hBb)).2
    rw [hb] at this
    linarith
  refine ⟨rho n, hR, count_pos hN₀ hlt le_rfl, ?_⟩
  have h1 := count_le_of_out (r := rho n) hb50 le_rfl (by linarith [(eta_small n).1]) hOut
  calc M * aPointCount G (rho n) b
      ≤ M * (aPointCount G (2 * ‖b‖ + 40) b + (below n).card) := Nat.mul_le_mul_left M h1
    _ < t n := hgrow
    _ ≤ aPointCount G (rho n) a := t_le_count ha30 hIn

lemma finite_infty (a : ℂ) (M : ℕ) (R : ℝ) :
    ∃ r : ℝ, R < r ∧ 0 < poleCount G r ∧ M * poleCount G r < aPointCount G r a := by
  have hBa : ‖a - (a - I)‖ ≤ 1 := by rw [sub_sub_cancel, norm_I]
  have ha : ((a - (a - I)) * conj 1).im = 1 := by rw [sub_sub_cancel, map_one, mul_one, I_im]
  have ev := (radial a (‖a - I‖ + 1) (1 / 2) (by norm_num)).and <|
    (growth M 0).and <|
    (tendsto_rho.eventually_ge_atTop (2 * ‖a‖ + 30)).and <|
    (tendsto_rho.eventually_gt_atTop R).and (eventually_gt_atTop 0)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ev
  obtain ⟨n, hn, hq, happ⟩ := approx (a - I) 1 norm_one 1 (1 / 2) zero_le_one (by norm_num) N₁
  obtain ⟨hra, hgrow, ha30, hR, hlt⟩ := hN₁ n hn
  have hIn : In a n := (hra hq).1 fun k ↦ by
    have := (abs_lt.1 (happ k a hBa)).1
    rw [ha] at this
    linarith
  rw [Nat.zero_add] at hgrow
  refine ⟨rho n, hR, ?_, ?_⟩
  · rw [poleCount_rho]
    exact Finset.card_pos.2 ⟨⟨0, ⟨0, Nat.factorial_pos _⟩⟩, mem_below.2 hlt⟩
  · rw [poleCount_rho]
    exact hgrow.trans_le (t_le_count ha30 hIn)

lemma infty_finite (b : ℂ) (M : ℕ) (R : ℝ) :
    ∃ r : ℝ, R < r ∧ 0 < aPointCount G r b ∧ M * aPointCount G r b < poleCount G r := by
  have hBb : ‖b - (b + I)‖ ≤ 1 := by rw [sub_add_cancel_left, norm_neg, norm_I]
  have hb : ((b - (b + I)) * conj 1).im = -1 := by
    rw [sub_add_cancel_left, map_one, mul_one, neg_im, I_im]
  obtain ⟨N₀, hN₀⟩ := (tendsto_rho.eventually_ge_atTop (2 * ‖b‖ + 30)).exists
  have ev := (radial b (‖b + I‖ + 1) (1 / 2) (by norm_num)).and <|
    (growth M (aPointCount G (2 * ‖b‖ + 40) b)).and <|
    (tendsto_rho.eventually_ge_atTop (2 * ‖b‖ + 50)).and <|
    (tendsto_rho.eventually_gt_atTop R).and (eventually_gt_atTop N₀)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ev
  obtain ⟨n, hn, hq, happ⟩ := approx (b + I) 1 norm_one 1 (1 / 2) zero_le_one (by norm_num) N₁
  obtain ⟨hrb, hgrow, hb50, hR, hlt⟩ := hN₁ n hn
  have hOut : Out b n := (hrb hq).2 fun k ↦ by
    have := (abs_lt.1 (happ k b hBb)).2
    rw [hb] at this
    linarith
  obtain ⟨hη0, hη1⟩ := eta_small n
  refine ⟨rho n + eps n / rho n ^ 2, by linarith, count_pos hN₀ hlt (by linarith), ?_⟩
  have h1 := count_le_of_out (r := rho n + eps n / rho n ^ 2) hb50 (by linarith) le_rfl hOut
  rw [poleCount_rho_add hη0 hη1]
  have h2 : t n ≤ (below (n + 1)).card := by
    rw [card_below, Finset.sum_range_succ]
    exact Nat.le_add_left _ _
  calc M * aPointCount G (rho n + eps n / rho n ^ 2) b
      ≤ M * (aPointCount G (2 * ‖b‖ + 40) b + (below n).card) := Nat.mul_le_mul_left M h1
    _ < t n := hgrow
    _ ≤ _ := h2

end Toppila

/-- There is a meromorphic function for which `limsup n(r,a) / n(r,b) = ∞` for all distinct
values `a`, `b` on the Riemann sphere (Toppila 1976, Theorem 2). -/
theorem toppila_meromorphic :
    ∃ f : ℂ → ℂ, MeromorphicOn f Set.univ ∧
      ∀ a b : OnePoint ℂ, a ≠ b → ∀ M : ℕ, ∀ R : ℝ, ∃ r : ℝ, R < r ∧
        0 < sphereCount f r b ∧ M * sphereCount f r b < sphereCount f r a := by
  refine ⟨Toppila.G, fun z _ ↦ Toppila.meromorphicAt_G z, fun a b hab M R ↦ ?_⟩
  induction a using OnePoint.rec with
  | infty =>
    induction b using OnePoint.rec with
    | infty => exact absurd rfl hab
    | coe b => exact Toppila.infty_finite b M R
  | coe a =>
    induction b using OnePoint.rec with
    | infty => exact Toppila.finite_infty a M R
    | coe b => exact Toppila.finite_finite (fun h ↦ hab (by rw [h])) M R

end Erdos1116
