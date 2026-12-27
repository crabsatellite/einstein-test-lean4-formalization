import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace EinsteinTest.Repetition
open Filter Topology

/-- Probability of no witness so far. The hazard is conditional on prior misses. -/
noncomputable def survive (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => survive p n * (1 - p n)

theorem survive_product (p : ℕ → ℝ) (n : ℕ) :
    survive p n = ∏ i ∈ Finset.range n, (1-p i) := by
  induction n with
  | zero => simp [survive]
  | succ n ih => rw [survive,ih,Finset.prod_range_succ]

theorem survive_nonneg (p : ℕ → ℝ) (hu : ∀ i, p i ≤ 1) (n : ℕ) :
    0 ≤ survive p n := by
  induction n with
  | zero => simp [survive]
  | succ n ih => exact mul_nonneg ih (sub_nonneg.mpr (hu n))

theorem survive_le (p : ℕ → ℝ) {r : ℝ}
    (hl : ∀ i, r ≤ p i) (hu : ∀ i, p i ≤ 1) (n : ℕ) :
    survive p n ≤ (1-r)^n := by
  induction n with
  | zero => simp [survive]
  | succ n ih =>
    rw [survive,pow_succ]
    exact mul_le_mul ih (sub_le_sub_left (hl n) 1) (sub_nonneg.mpr (hu n))
      ((survive_nonneg p hu n).trans ih)

theorem no_witness (p : ℕ → ℝ) (h : ∀ i, p i = 0) (n : ℕ) : survive p n = 1 := by
  simp [survive_product,h]

theorem vanishing_failure_iff (p : ℕ → ℝ) (hl : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1) :
    (∀ δ : ℝ, 0 < δ → ∃ n, survive p n < δ) ↔
      Tendsto (survive p) atTop (𝓝 0) := by
  have hanti : Antitone (survive p) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [survive]
    exact mul_le_of_le_one_right (survive_nonneg _ hu n) (sub_le_self _ (hl n))
  rw [Metric.tendsto_nhds]
  constructor
  · intro h δ hd
    obtain ⟨n,hn⟩ := h δ hd
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (survive_nonneg _ hu m)]
    exact (hanti hm).trans_lt hn
  · intro h δ hd
    obtain ⟨n,hn⟩ := (h δ hd).exists
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (survive_nonneg _ hu n)] at hn
    exact ⟨n,hn⟩

noncomputable def shrinking (i : ℕ) : ℝ := 1/((i:ℝ)+2)

theorem shrinking_product (n : ℕ) :
    survive shrinking n = 1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num [survive]
  | succ n ih =>
    rw [survive,ih,shrinking,Nat.cast_succ]
    field_simp
    <;> ring

theorem shrinking_limit : Tendsto (survive shrinking) atTop (𝓝 0) := by
  simp_rw [show survive shrinking = (fun n : ℕ => 1/((n:ℝ)+1)) from funext shrinking_product]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem no_positive_floor : ¬ ∃ r : ℝ, 0 < r ∧ ∀ i, r ≤ shrinking i := by
  rintro ⟨r,hr,h⟩
  obtain ⟨n,hn⟩ := (shrinking_limit.eventually (gt_mem_nhds hr)).exists
  rw [shrinking_product] at hn
  have hc := h n
  unfold shrinking at hc
  have hlt : 1/((n:ℝ)+2) < 1/((n:ℝ)+1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

theorem confidence_without_floor :
    (∀ δ : ℝ, 0 < δ → ∃ n, survive shrinking n < δ) ∧
    ¬ ∃ r : ℝ, 0 < r ∧ ∀ i, r ≤ shrinking i := by
  refine ⟨(vanishing_failure_iff shrinking ?_ ?_).2 shrinking_limit,no_positive_floor⟩
  · intro i; unfold shrinking; positivity
  · intro i; unfold shrinking; exact (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg (α := ℝ) i)])

end EinsteinTest.Repetition
