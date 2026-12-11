import Mathlib

open scoped Matrix.Norms.L2Operator

def wishpool_target_prop : Prop :=
  ∀ t r : ℕ, 2 ≤ t → r.Prime → Odd r →
    let n := 2 ^ t * r - 1
    ∀ u : Fin n, 2 ^ (t - 1) ∣ u.val + 1 →
      let A : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
        fun p q =>
          if p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val then 1 else 0
      (∃ τ : ℕ → ℝ,
        Filter.Tendsto
          (fun k => ‖NormedSpace.exp ((-(τ k)) • ((-Complex.I) • A)) (0, u) (1, u)‖)
          Filter.atTop (nhds (1 : ℝ))) ↔
        2 ^ t ∣ u.val + 1
