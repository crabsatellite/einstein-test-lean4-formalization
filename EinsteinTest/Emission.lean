import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace EinsteinTest.Emission

/-- At level k, strict lower approximations to mass certify fewer than 2^k
distinct outputs. This is the finite counting step of the description code. -/
theorem rank_capacity {α : Type} (s : Finset α) (mass : α → ℝ) (k : ℕ)
    (total : ∑ x ∈ s, mass x ≤ 1)
    (certified : ∀ x ∈ s, 1 / (2:ℝ)^k < mass x) : s.card < 2^k := by
  by_cases he : s.Nonempty
  · have hsum : ∑ _x ∈ s, 1 / (2:ℝ)^k < ∑ x ∈ s, mass x :=
      Finset.sum_lt_sum (fun x hx => (certified x hx).le)
        (by obtain ⟨x,hx⟩ := he; exact ⟨x,hx,certified x hx⟩)
    have hc : (s.card : ℝ) / (2:ℝ)^k < 1 := by
      simpa [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv] using hsum.trans_le total
    have h := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^k)).1 hc
    rw [one_mul] at h
    exact_mod_cast h
  · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty]
    exact pow_pos (by decide) k

/-- An upper bound on the probability gives the reciprocal waiting bound. -/
theorem reciprocal_wait {p a : ℝ} (hp : 0 < p) (ha : p ≤ a) :
    1/a ≤ 1/p := one_div_le_one_div_of_le hp ha

end EinsteinTest.Emission
