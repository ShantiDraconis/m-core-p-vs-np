import Mathlib

namespace MCore.Research.QuantitativeClosure

theorem squeeze_zero (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 0) :
    a = 0 := le_antisymm (le_trans hab hb) ha

theorem epsilon_zero (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ε) : a = 0 := by
  by_contra hn
  have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm hn)
  have hh := h (a / 2) (by linarith)
  linarith

theorem residual_decay (a b : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hab : ∀ n, a n ≤ b n)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, b n ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |a n| ≤ ε := by
  intro ε he
  obtain ⟨N, hN⟩ := hb ε he
  refine ⟨N, ?_⟩
  intro n hn
  rw [abs_of_nonneg (ha n)]
  exact le_trans (hab n) (hN n hn)

theorem coercive_zero {A : Type} (f g : A → ℝ) (c : ℝ)
    (hc : 0 < c) (h : ∀ x, c * |g x| ≤ |f x|)
    (x : A) (hx : f x = 0) : g x = 0 := by
  have hh := h x
  rw [hx, abs_zero] at hh
  have hn := abs_nonneg (g x)
  have hz : |g x| = 0 := by nlinarith
  exact abs_eq_zero.mp hz

theorem finite_testing_insufficient (N : ℕ) :
    ∃ p : ℕ → Prop, (∀ n ≤ N, p n) ∧ ¬ (∀ n, p n) := by
  refine ⟨fun n => n ≤ N, fun _ h => h, ?_⟩
  intro h
  have hh := h (N + 1)
  omega

#print axioms MCore.Research.QuantitativeClosure.epsilon_zero
#print axioms MCore.Research.QuantitativeClosure.residual_decay
#print axioms MCore.Research.QuantitativeClosure.coercive_zero
#print axioms MCore.Research.QuantitativeClosure.finite_testing_insufficient

end MCore.Research.QuantitativeClosure
