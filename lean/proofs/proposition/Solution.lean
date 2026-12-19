import Mathlib
import Target

open Matrix Filter Topology

private def dec9A (n : ℕ) : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  fun p q => if p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val then 1 else 0

private noncomputable def dec9H (a b : Fin 2) : ℝ :=
  if a = 1 ∧ b = 1 then -(1 / Real.sqrt 2) else 1 / Real.sqrt 2

private noncomputable def dec9Q (n : ℕ) (u j : Fin n) : ℝ :=
  Real.sqrt (2 / ((n : ℝ) + 1)) *
    Real.sin (((u.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))

private noncomputable def dec9V (n : ℕ) : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  fun p q => ((dec9H p.1 q.1 * dec9Q n p.2 q.2 : ℝ) : ℂ)

private noncomputable def dec9Lam (n : ℕ) (j : Fin n) : ℝ :=
  2 * Real.cos (((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))

private noncomputable def dec9Diag (n : ℕ) : Fin 2 × Fin n → ℂ :=
  fun p => if p.1 = 0 then ((2 * dec9Lam n p.2 : ℝ) : ℂ) else 0

private lemma dec9H_mul (a c : Fin 2) :
    ∑ b : Fin 2, dec9H a b * dec9H b c = if a = c then 1 else 0 := by
  fin_cases a <;> fin_cases c <;> simp [dec9H, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma dec9H_sum_left (b : Fin 2) :
    ∑ a : Fin 2, dec9H a b = if b = 0 then Real.sqrt 2 else 0 := by
  fin_cases b <;> simp [dec9H, Fin.sum_univ_two]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma dec9H_zero_right (a : Fin 2) : dec9H a 0 = 1 / Real.sqrt 2 := by
  fin_cases a <;> simp [dec9H]

private lemma dec9_cos_sum (N : ℕ) (hN : 1 ≤ N) (m : ℤ) (hndvd : ¬ ((2 * N : ℤ) ∣ m)) :
    ∑ j ∈ Finset.range N, Real.cos ((m : ℝ) * (j : ℝ) * Real.pi / (N : ℝ)) =
      if Even m then 0 else 1 := by
  set z : ℂ := Complex.exp (Complex.I * ((m : ℝ) * Real.pi / (N : ℝ)))
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hz_ne : z ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨k, hk⟩
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have h1 : (((m : ℝ) * Real.pi / (N : ℝ) : ℝ) : ℂ) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_left_cancel₀ hI
      calc Complex.I * (((m : ℝ) * Real.pi / (N : ℝ) : ℝ) : ℂ)
          = Complex.I * ((m : ℝ) * Real.pi / (N : ℝ)) := by push_cast; ring
        _ = ↑k * (2 * ↑Real.pi * Complex.I) := hk
        _ = Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
    have h2 : (m : ℝ) * Real.pi / (N : ℝ) = (k : ℝ) * (2 * Real.pi) :=
      Complex.ofReal_injective h1
    have h3 : (m : ℝ) = (2 * (N : ℝ)) * (k : ℝ) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
      field_simp at h2
      nlinarith
    have h4 : m = (2 * (N : ℤ)) * k := by exact_mod_cast h3
    exact hndvd ⟨k, h4⟩
  have hsum : ∑ j ∈ Finset.range N, z ^ j = (z ^ N - 1) / (z - 1) :=
    geom_sum_eq hz_ne N
  have hre : (∑ j ∈ Finset.range N, z ^ j).re =
      ∑ j ∈ Finset.range N, Real.cos ((m : ℝ) * (j : ℝ) * Real.pi / (N : ℝ)) := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Complex.exp_nat_mul]
    have harg : (j : ℂ) * (Complex.I * ((m : ℝ) * Real.pi / (N : ℝ))) =
        (((m : ℝ) * (j : ℝ) * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  rw [← hre, hsum]
  have hzN : z ^ N = if Even m then 1 else -1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (N : ℂ) * (Complex.I * ((m : ℝ) * Real.pi / (N : ℝ))) =
        (m : ℂ) * (↑Real.pi * Complex.I) := by
      have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hNpos)
      calc (N : ℂ) * (Complex.I * ((m : ℝ) * Real.pi / (N : ℝ)))
          = ((N : ℂ) / (N : ℂ)) * ((m : ℂ) * (↑Real.pi * Complex.I)) := by push_cast; ring
        _ = (m : ℂ) * (↑Real.pi * Complex.I) := by rw [div_self hNne, one_mul]
    rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rcases Int.even_or_odd m with hm | hm
    · simp only [hm, ite_true, hm.neg_one_zpow]
    · have hne : ¬ Even m := Int.not_even_iff_odd.mpr hm
      simp only [hne, ite_false, hm.neg_one_zpow]
  rcases Int.even_or_odd m with hm | hm
  · simp only [hm, ite_true] at hzN ⊢
    rw [hzN, sub_self, zero_div, Complex.zero_re]
  · have hne : ¬ Even m := Int.not_even_iff_odd.mpr hm
    simp only [hne, ite_false] at hzN ⊢
    rw [hzN]
    have hnum : (-1 : ℂ) - 1 = -2 := by ring
    rw [hnum]
    set θ : ℝ := (m : ℝ) * Real.pi / (N : ℝ)
    have harg : Complex.I * ((m : ℝ) * Real.pi / (N : ℝ)) = (θ : ℂ) * Complex.I := by
      simp [θ]; ring
    have hre_z : z.re = Real.cos θ := by
      rw [show z = Complex.exp (Complex.I * ((m : ℝ) * Real.pi / (N : ℝ))) from rfl,
          harg, Complex.exp_ofReal_mul_I_re]
    have him_z : z.im = Real.sin θ := by
      rw [show z = Complex.exp (Complex.I * ((m : ℝ) * Real.pi / (N : ℝ))) from rfl,
          harg, Complex.exp_ofReal_mul_I_im]
    have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne
    have hre_sub : (z - 1).re = Real.cos θ - 1 := by simp [hre_z]
    have him_sub : (z - 1).im = Real.sin θ := by simp [him_z]
    have hnormsq : Complex.normSq (z - 1) = 2 * (1 - Real.cos θ) := by
      rw [Complex.normSq_apply, hre_sub, him_sub]
      have hcs := Real.cos_sq_add_sin_sq θ
      nlinarith
    have hden_ne : 1 - Real.cos θ ≠ 0 := by
      intro h0
      have : Complex.normSq (z - 1) = 0 := by rw [hnormsq, h0, mul_zero]
      exact hsub_ne (Complex.normSq_eq_zero.mp this)
    rw [Complex.div_re, hnormsq, hre_sub]
    simp only [Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat]
    field_simp
    ring

private lemma dec9Q_mul (n : ℕ) (u v : Fin n) :
    ∑ j : Fin n, dec9Q n u j * dec9Q n v j = if u = v then 1 else 0 := by
  set N : ℕ := n + 1
  have hN : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le n)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hcastN : (n : ℝ) + 1 = (N : ℝ) := by simp [N]
  have hsum1 : ∑ j : Fin n, dec9Q n u j * dec9Q n v j =
      (2 / (N : ℝ)) * ∑ j : Fin n,
        Real.sin (((u.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / (N : ℝ)) *
        Real.sin (((v.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / (N : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [dec9Q, hcastN]
    have hsq : Real.sqrt (2 / (N : ℝ)) * Real.sqrt (2 / (N : ℝ)) = 2 / (N : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    rw [mul_mul_mul_comm, hsq]
  rw [hsum1]
  set m1 : ℤ := (u.val : ℤ) - (v.val : ℤ)
  set m2 : ℤ := (u.val : ℤ) + (v.val : ℤ) + 2
  have htrig : ∀ j : Fin n,
      Real.sin (((u.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / (N : ℝ)) *
      Real.sin (((v.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / (N : ℝ)) =
      (Real.cos ((m1 : ℝ) * ((j.val : ℝ) + 1) * Real.pi / (N : ℝ)) -
       Real.cos ((m2 : ℝ) * ((j.val : ℝ) + 1) * Real.pi / (N : ℝ))) / 2 := by
    intro j
    have ha : ((u.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / (N : ℝ) -
              ((v.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / (N : ℝ) =
              (m1 : ℝ) * ((j.val : ℝ) + 1) * Real.pi / (N : ℝ) := by
      simp only [m1]; push_cast; ring
    have hb : ((u.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / (N : ℝ) +
              ((v.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / (N : ℝ) =
              (m2 : ℝ) * ((j.val : ℝ) + 1) * Real.pi / (N : ℝ) := by
      simp only [m2]; push_cast; ring
    rw [← ha, ← hb, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [htrig]
  have hshift : ∀ m : ℤ,
      ∑ j : Fin n, Real.cos ((m : ℝ) * ((j.val : ℝ) + 1) * Real.pi / (N : ℝ)) =
      (∑ j ∈ Finset.range N, Real.cos ((m : ℝ) * (j : ℝ) * Real.pi / (N : ℝ))) - 1 := by
    intro m
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, add_sub_cancel_right]
    rw [Fin.sum_univ_eq_sum_range (fun k => Real.cos ((m : ℝ) * ((k : ℝ) + 1) * Real.pi / (N : ℝ))) n]
    apply Finset.sum_congr rfl
    intro j _
    push_cast; rfl
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hshift m1, hshift m2]
  have hm2_ndvd : ¬ ((2 * (N : ℤ)) ∣ m2) := by
    intro ⟨k, hk⟩
    have hpos : 0 < m2 := by simp [m2]; omega
    have hlt : m2 < 2 * (N : ℤ) := by simp [m2, N]; omega
    have hk_pos : 0 < k := by nlinarith
    have hk_ge : 1 ≤ k := by omega
    nlinarith
  rw [dec9_cos_sum N hN m2 hm2_ndvd]
  by_cases huv : u = v
  · subst huv
    simp only [ite_true]
    have hm1_zero : m1 = 0 := by simp [m1]
    have hm2_even : Even m2 := by
      refine ⟨(u.val : ℤ) + 1, ?_⟩
      simp [m2]; ring
    simp only [hm1_zero, hm2_even, ite_true, Int.cast_zero, zero_mul, zero_div, Real.cos_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    field_simp
    ring
  · simp only [huv, ite_false]
    have hm1_ndvd : ¬ ((2 * (N : ℤ)) ∣ m1) := by
      intro ⟨k, hk⟩
      have hne0 : m1 ≠ 0 := by
        intro h0
        apply huv; ext; simp [m1] at h0; omega
      have habs : |m1| < 2 * (N : ℤ) := by
        rw [abs_lt]; constructor <;> simp [m1, N] <;> omega
      have hk0 : k ≠ 0 := by
        intro h0; subst h0; simp at hk; exact hne0 hk
      have h1 : 1 ≤ |k| := Int.one_le_abs hk0
      have h2 : |m1| = (2 * (N : ℤ)) * |k| := by
        rw [hk, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * (N : ℤ))]
      nlinarith
    rw [dec9_cos_sum N hN m1 hm1_ndvd]
    have hpar : Even m1 ↔ Even m2 := by
      have hdiff : m2 = m1 + 2 * ((v.val : ℤ) + 1) := by simp [m1, m2]; ring
      rw [hdiff]
      exact ⟨fun h => h.add (even_two_mul _), fun h => by
        have := h.sub (even_two_mul ((v.val : ℤ) + 1))
        simpa using this⟩
    by_cases he : Even m1
    · simp [he, hpar.mp he]
    · simp [he, mt hpar.mpr he]

private lemma dec9V_mul_self (n : ℕ) : dec9V n * dec9V n = 1 := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.one_apply, dec9V]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a : Fin 2, ∑ j : Fin n,
      ((dec9H p.1 a * dec9Q n p.2 j : ℝ) : ℂ) * ((dec9H a q.1 * dec9Q n j q.2 : ℝ) : ℂ) =
      ((dec9H p.1 a * dec9H a q.1 : ℝ) : ℂ) *
        ((∑ j : Fin n, dec9Q n p.2 j * dec9Q n q.2 j : ℝ) : ℂ) := by
    intro a
    rw [Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hqsym : dec9Q n j q.2 = dec9Q n q.2 j := by
      simp only [dec9Q]; congr 2; ring
    rw [hqsym]
    push_cast; ring
  simp_rw [h1, dec9Q_mul, ← Finset.sum_mul, ← Complex.ofReal_sum, dec9H_mul]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
  · have hpq : p = q := Prod.ext h1 h2
    simp [hpq]
  · have hpq : p ≠ q := fun h => h2 (congrArg Prod.snd h)
    simp [hpq, h2]
  · have hpq : p ≠ q := fun h => h1 (congrArg Prod.fst h)
    simp [hpq, h1]
  · have hpq : p ≠ q := fun h => h1 (congrArg Prod.fst h)
    simp [hpq, h1]

private lemma dec9_path_adj_mul_V (n : ℕ) :
    dec9A n * dec9V n = dec9V n * Matrix.diagonal (dec9Diag n) := by
  ext p q
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  dsimp only [dec9A, dec9V, dec9Diag]
  rw [Fintype.sum_prod_type]
  have hfactor : ∀ a : Fin 2, ∑ w : Fin n,
      (if p.2.val + 1 = w.val ∨ w.val + 1 = p.2.val then (1 : ℂ) else 0) *
      ((dec9H a q.1 * dec9Q n w q.2 : ℝ) : ℂ) =
      ((dec9H a q.1 : ℝ) : ℂ) *
        ((∑ w : Fin n,
          (if p.2.val + 1 = w.val ∨ w.val + 1 = p.2.val then (1 : ℝ) else 0) *
          dec9Q n w q.2 : ℝ) : ℂ) := by
    intro a
    rw [Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;> push_cast <;> ring
  simp_rw [hfactor, ← Finset.sum_mul, ← Complex.ofReal_sum, dec9H_sum_left]
  by_cases hq1 : q.1 = 0
  · simp only [hq1, ite_true]
    rw [dec9H_zero_right]
    set N : ℝ := (n : ℝ) + 1
    set α : ℝ := ((q.2.val : ℝ) + 1) * Real.pi / N
    have hpath : ∑ w : Fin n,
        (if p.2.val + 1 = w.val ∨ w.val + 1 = p.2.val then (1 : ℝ) else 0) *
        dec9Q n w q.2 = dec9Lam n q.2 * dec9Q n p.2 q.2 := by
      have hterm : ∑ w : Fin n,
          (if p.2.val + 1 = w.val ∨ w.val + 1 = p.2.val then (1 : ℝ) else 0) *
          dec9Q n w q.2 =
          Real.sqrt (2 / N) * (Real.sin ((p.2.val : ℝ) * α) +
            Real.sin (((p.2.val : ℝ) + 2) * α)) := by
        set f : Fin n → ℝ := fun w =>
          (if p.2.val + 1 = w.val ∨ w.val + 1 = p.2.val then (1 : ℝ) else 0) * dec9Q n w q.2
        have hleft : (if h : 0 < p.2.val then dec9Q n ⟨p.2.val - 1, by omega⟩ q.2 else 0) =
            Real.sqrt (2 / N) * Real.sin ((p.2.val : ℝ) * α) := by
          split_ifs with h
          · simp only [dec9Q, N, α]
            congr 2
            have : ((p.2.val - 1 : ℕ) : ℝ) + 1 = (p.2.val : ℝ) := by
              rw [Nat.cast_sub (by omega : 1 ≤ p.2.val)]; push_cast; ring
            rw [this]; ring
          · have hp0 : p.2.val = 0 := by omega
            simp [hp0]
        have hright : (if h : p.2.val + 1 < n then dec9Q n ⟨p.2.val + 1, h⟩ q.2 else 0) =
            Real.sqrt (2 / N) * Real.sin (((p.2.val : ℝ) + 2) * α) := by
          split_ifs with h
          · simp only [dec9Q, N, α]
            congr 2
            push_cast; ring
          · have hpn : p.2.val + 1 = n := by omega
            have harg : ((p.2.val : ℝ) + 2) * α = (((q.2.val + 1 : ℕ) : ℝ) * Real.pi) := by
              simp only [α, N]
              have hNne : (n : ℝ) + 1 ≠ 0 := by positivity
              have hcast : (p.2.val : ℝ) + 2 = (n : ℝ) + 1 := by
                have : (p.2.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hpn
                linarith
              rw [hcast]; push_cast; field_simp
            rw [harg, Real.sin_nat_mul_pi, mul_zero]
        rw [mul_add, ← hleft, ← hright]
        have hsplit : ∑ w : Fin n, f w =
            (∑ w : Fin n, if w.val + 1 = p.2.val then dec9Q n w q.2 else 0) +
            (∑ w : Fin n, if p.2.val + 1 = w.val then dec9Q n w q.2 else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro w _
          simp only [f]
          by_cases h1 : w.val + 1 = p.2.val <;> by_cases h2 : p.2.val + 1 = w.val
          · omega
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        rw [hsplit]
        congr 1
        · split_ifs with h
          · rw [Finset.sum_eq_single ⟨p.2.val - 1, by omega⟩]
            · simp [Nat.sub_add_cancel (by omega : 1 ≤ p.2.val)]
            · intro w _ hne
              simp only [ite_eq_right_iff]
              intro hw; exfalso; apply hne; apply Fin.ext; dsimp; omega
            · intro habs; exact absurd (Finset.mem_univ _) habs
          · apply Finset.sum_eq_zero
            intro w _
            simp only [ite_eq_right_iff]
            intro hw; omega
        · split_ifs with h
          · rw [Finset.sum_eq_single ⟨p.2.val + 1, h⟩]
            · simp
            · intro w _ hne
              simp only [ite_eq_right_iff]
              intro hw; exfalso; apply hne; apply Fin.ext; dsimp; omega
            · intro habs; exact absurd (Finset.mem_univ _) habs
          · apply Finset.sum_eq_zero
            intro w _
            simp only [ite_eq_right_iff]
            intro hw; omega
      rw [hterm]
      simp only [dec9Lam, dec9Q, N, α]
      have htrig : Real.sin ((p.2.val : ℝ) * (((q.2.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) +
          Real.sin (((p.2.val : ℝ) + 2) * (((q.2.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) =
          2 * Real.cos (((q.2.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) *
            Real.sin (((p.2.val : ℝ) + 1) * ((q.2.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
        set θ := ((p.2.val : ℝ) + 1) * ((q.2.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
        set β := ((q.2.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
        have h1 : (p.2.val : ℝ) * β = θ - β := by simp [θ, β]; ring
        have h2 : ((p.2.val : ℝ) + 2) * β = θ + β := by simp [θ, β]; ring
        rw [h1, h2, Real.sin_sub, Real.sin_add]
        ring
      rw [htrig]
      ring
    rw [hpath]
    push_cast
    have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    calc ((Real.sqrt 2 : ℝ) : ℂ) * (((dec9Lam n q.2 : ℝ) : ℂ) * ((dec9Q n p.2 q.2 : ℝ) : ℂ))
        = (1 / ((Real.sqrt 2 : ℝ) : ℂ)) * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) *
            (((dec9Lam n q.2 : ℝ) : ℂ) * ((dec9Q n p.2 q.2 : ℝ) : ℂ)) := by field_simp
      _ = (1 / ((Real.sqrt 2 : ℝ) : ℂ)) * 2 *
            (((dec9Lam n q.2 : ℝ) : ℂ) * ((dec9Q n p.2 q.2 : ℝ) : ℂ)) := by rw [hsq2]
      _ = 1 / ((Real.sqrt 2 : ℝ) : ℂ) * ((dec9Q n p.2 q.2 : ℝ) : ℂ) *
            (2 * ((dec9Lam n q.2 : ℝ) : ℂ)) := by ring
  · simp [hq1]

private lemma dec9_exp_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    letI := Matrix.instL2OpNormedRing (n := ι) (𝕜 := ℂ)
    letI := Matrix.instL2OpNormedAlgebra (n := ι) (𝕜 := ℂ)
    NormedSpace.exp (Matrix.diagonal d) = Matrix.diagonal (fun i => Complex.exp (d i)) := by
  letI := Matrix.instL2OpNormedRing (n := ι) (𝕜 := ℂ)
  letI := Matrix.instL2OpNormedAlgebra (n := ι) (𝕜 := ℂ)
  rw [NormedSpace.exp_eq_tsum_rat]
  let L : (ι → ℂ) →ₗ[ℂ] Matrix ι ι ℂ :=
    { toFun := Matrix.diagonal
      map_add' := fun x y => by ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
      map_smul' := fun r x => by ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h] }
  have hcont : Continuous L := L.continuous_of_finiteDimensional
  have hhs : HasSum (fun k : ℕ => fun i : ι => ((Nat.factorial k : ℚ)⁻¹) • (d i) ^ k)
      (fun i => Complex.exp (d i)) := by
    rw [Pi.hasSum]
    intro i
    have h1 := NormedSpace.expSeries_summable' (𝕂 := ℚ) (d i)
    have h2 : NormedSpace.exp (d i) = Complex.exp (d i) := (Complex.exp_eq_exp_ℂ).symm ▸ rfl
    rw [← h2, NormedSpace.exp_eq_tsum_rat]
    exact h1.hasSum
  have hmap := hhs.map L.toAddMonoidHom hcont
  have hterm : (fun k : ℕ => L.toAddMonoidHom (fun i : ι => ((Nat.factorial k : ℚ)⁻¹) • (d i) ^ k)) =
      (fun k : ℕ => ((Nat.factorial k : ℚ)⁻¹) • (Matrix.diagonal d) ^ k) := by
    funext k
    change Matrix.diagonal (fun i => ((Nat.factorial k : ℚ)⁻¹) • (d i) ^ k) =
      ((Nat.factorial k : ℚ)⁻¹) • (Matrix.diagonal d) ^ k
    rw [Matrix.diagonal_pow]
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, h, Rat.smul_def]
  have hmap' : HasSum (fun k : ℕ => ((Nat.factorial k : ℚ)⁻¹) • (Matrix.diagonal d) ^ k)
      (Matrix.diagonal (fun i => Complex.exp (d i))) := by
    have h1 : (fun k : ℕ => L.toAddMonoidHom (fun i : ι => ((Nat.factorial k : ℚ)⁻¹) • (d i) ^ k)) =
        (fun k : ℕ => ((Nat.factorial k : ℚ)⁻¹) • (Matrix.diagonal d) ^ k) := hterm
    change HasSum (fun k : ℕ => L.toAddMonoidHom (fun i : ι => ((Nat.factorial k : ℚ)⁻¹) • (d i) ^ k))
      (Matrix.diagonal (fun i => Complex.exp (d i))) at hmap
    rwa [h1] at hmap
  exact hmap'.tsum_eq

private lemma dec9_exp_entry {n : ℕ} (u : Fin n) (τ : ℝ) :
    letI := Matrix.instL2OpNormedRing (n := Fin 2 × Fin n) (𝕜 := ℂ)
    letI := Matrix.instL2OpNormedAlgebra (n := Fin 2 × Fin n) (𝕜 := ℂ)
    NormedSpace.exp ((-τ) • ((-Complex.I) • dec9A n)) (0, u) (1, u) =
      ((1 / 2 : ℝ) : ℂ) *
        ((∑ j : Fin n, ((dec9Q n u j ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((2 * τ * dec9Lam n j : ℝ) : ℂ))) - 1) := by
  letI := Matrix.instL2OpNormedRing (n := Fin 2 × Fin n) (𝕜 := ℂ)
  letI := Matrix.instL2OpNormedAlgebra (n := Fin 2 × Fin n) (𝕜 := ℂ)
  let V : (Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ)ˣ :=
    ⟨dec9V n, dec9V n, dec9V_mul_self n, dec9V_mul_self n⟩
  have hA : dec9A n = (V : Matrix _ _ ℂ) * Matrix.diagonal (dec9Diag n) * (↑V⁻¹ : Matrix _ _ ℂ) := by
    change dec9A n = dec9V n * Matrix.diagonal (dec9Diag n) * dec9V n
    rw [← dec9_path_adj_mul_V n, Matrix.mul_assoc, dec9V_mul_self n, Matrix.mul_one]
  have hconj : (-τ) • ((-Complex.I) • dec9A n) =
      (V : Matrix _ _ ℂ) *
        Matrix.diagonal (fun p => Complex.I * (τ : ℂ) * dec9Diag n p) *
        (↑V⁻¹ : Matrix _ _ ℂ) := by
    rw [hA]
    ext p q
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul,
      Complex.real_smul, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> push_cast <;> ring
  letI : NormedAlgebra ℚ (Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hexp := NormedSpace.exp_units_conj V
    (Matrix.diagonal (fun p => Complex.I * (τ : ℂ) * dec9Diag n p))
  rw [hconj, hexp, dec9_exp_diagonal]
  change (dec9V n * Matrix.diagonal (fun p => Complex.exp (Complex.I * (τ : ℂ) * dec9Diag n p)) *
    dec9V n) (0, u) (1, u) = _
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have h0 : ∑ j : Fin n,
      dec9V n (0, u) (0, j) * Complex.exp (Complex.I * (τ : ℂ) * dec9Diag n (0, j)) *
        dec9V n (0, j) (1, u) =
      ((1 / 2 : ℝ) : ℂ) * ∑ j : Fin n, ((dec9Q n u j ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * τ * dec9Lam n j : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [dec9V, dec9H, dec9Diag, ite_true]
    have hqsym : dec9Q n j u = dec9Q n u j := by simp only [dec9Q]; congr 2; ring
    rw [hqsym]
    have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      have : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      exact_mod_cast this
    have hexp2 : Complex.I * (τ : ℂ) * ((2 * dec9Lam n j : ℝ) : ℂ) =
        Complex.I * ((2 * τ * dec9Lam n j : ℝ) : ℂ) := by push_cast; ring
    rw [hexp2]
    calc (((1 / Real.sqrt 2 : ℝ) * dec9Q n u j : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((2 * τ * dec9Lam n j : ℝ) : ℂ)) *
          (((1 / Real.sqrt 2 : ℝ) * dec9Q n u j : ℝ) : ℂ)
        = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
          (((dec9Q n u j ^ 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((2 * τ * dec9Lam n j : ℝ) : ℂ))) := by push_cast; ring
      _ = ((1 / 2 : ℝ) : ℂ) * (((dec9Q n u j ^ 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((2 * τ * dec9Lam n j : ℝ) : ℂ))) := by rw [hsq]
  have h1 : ∑ j : Fin n,
      dec9V n (0, u) (1, j) * Complex.exp (Complex.I * (τ : ℂ) * dec9Diag n (1, j)) *
        dec9V n (1, j) (1, u) = -((1 / 2 : ℝ) : ℂ) := by
    have hterm : ∀ j : Fin n,
        dec9V n (0, u) (1, j) * Complex.exp (Complex.I * (τ : ℂ) * dec9Diag n (1, j)) *
          dec9V n (1, j) (1, u) = -((1 / 2 : ℝ) : ℂ) * ((dec9Q n u j * dec9Q n u j : ℝ) : ℂ) := by
      intro j
      simp only [dec9V, dec9H, dec9Diag, Fin.one_eq_zero_iff, Nat.succ_ne_self, ite_false,
        mul_zero, Complex.exp_zero, mul_one, and_true, ite_true]
      have hqsym : dec9Q n j u = dec9Q n u j := by simp only [dec9Q]; congr 2; ring
      rw [hqsym]
      have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-(1 / Real.sqrt 2 : ℝ) : ℂ) = -((1 / 2 : ℝ) : ℂ) := by
        have : (1 / Real.sqrt 2 : ℝ) * (-(1 / Real.sqrt 2 : ℝ)) = -(1 / 2) := by
          rw [mul_neg, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        exact_mod_cast this
      calc (((1 / Real.sqrt 2 : ℝ) * dec9Q n u j : ℝ) : ℂ) *
            ((-(1 / Real.sqrt 2 : ℝ) * dec9Q n u j : ℝ) : ℂ)
          = (((1 / Real.sqrt 2 : ℝ) : ℂ) * (-(1 / Real.sqrt 2 : ℝ) : ℂ)) *
            ((dec9Q n u j * dec9Q n u j : ℝ) : ℂ) := by push_cast; ring
        _ = -((1 / 2 : ℝ) : ℂ) * ((dec9Q n u j * dec9Q n u j : ℝ) : ℂ) := by rw [hsq]
    simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum, dec9Q_mul, ite_true,
      Complex.ofReal_one, mul_one]
  rw [h0, h1]
  ring

private lemma dec9_phase_tendsto_neg_one {n : ℕ} (u j0 : Fin n) (τ : ℕ → ℝ)
    (hw : 0 < dec9Q n u j0 ^ 2)
    (htend : Tendsto (fun k => ‖((1 / 2 : ℝ) : ℂ) *
      ((∑ j : Fin n, ((dec9Q n u j ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ))) - 1)‖) atTop (nhds 1)) :
    Tendsto (fun k => Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j0 : ℝ) : ℂ)))
      atTop (nhds (-1)) := by
  have hsumw : ∑ j : Fin n, dec9Q n u j ^ 2 = 1 := by
    have h := dec9Q_mul n u u
    simp only [ite_true] at h
    simpa [sq] using h
  have hnorm_sub : ∀ k : ℕ,
      dec9Q n u j0 ^ 2 *
        (2 - ‖Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j0 : ℝ) : ℂ)) - 1‖) ≤
      2 - ‖(∑ j : Fin n, ((dec9Q n u j ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ))) - 1‖ := by
    intro k
    have hrewrite : (∑ j : Fin n, ((dec9Q n u j ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ))) - 1 =
        ∑ j : Fin n, ((dec9Q n u j ^ 2 : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ)) - 1) := by
      have h1 : (1 : ℂ) = ∑ j : Fin n, ((dec9Q n u j ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sum, hsumw, Complex.ofReal_one]
      conv_lhs => rw [h1]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _; ring
    have htri : ‖(∑ j : Fin n, ((dec9Q n u j ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ))) - 1‖ ≤
        ∑ j : Fin n, dec9Q n u j ^ 2 *
          ‖Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ)) - 1‖ := by
      rw [hrewrite]
      calc ‖∑ j : Fin n, ((dec9Q n u j ^ 2 : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ)) - 1)‖
          ≤ ∑ j : Fin n, ‖((dec9Q n u j ^ 2 : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ)) - 1)‖ :=
            norm_sum_le _ _
        _ = ∑ j : Fin n, dec9Q n u j ^ 2 *
              ‖Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ)) - 1‖ := by
            apply Finset.sum_congr rfl
            intro j _
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hnonneg : ∀ j : Fin n,
        0 ≤ dec9Q n u j ^ 2 *
          (2 - ‖Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ)) - 1‖) := by
      intro j
      apply mul_nonneg (sq_nonneg _)
      have h1 : ‖Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ)) - 1‖ ≤ 2 := by
        calc ‖Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ)) - 1‖
            ≤ ‖Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ))‖ + ‖(1 : ℂ)‖ :=
              norm_sub_le _ _
          _ = 2 := by rw [h1, norm_one]; norm_num
      linarith
    have hsingle : dec9Q n u j0 ^ 2 *
        (2 - ‖Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j0 : ℝ) : ℂ)) - 1‖) ≤
        ∑ j : Fin n, dec9Q n u j ^ 2 *
          (2 - ‖Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ)) - 1‖) :=
      Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ j0)
    have hsum_eq : ∑ j : Fin n, dec9Q n u j ^ 2 *
        (2 - ‖Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ)) - 1‖) =
        2 - ∑ j : Fin n, dec9Q n u j ^ 2 *
          ‖Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ)) - 1‖ := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumw, one_mul]
    linarith
  have htend2 : Tendsto (fun k => 2 - ‖(∑ j : Fin n, ((dec9Q n u j ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ))) - 1‖) atTop (nhds 0) := by
    have hhalf : ∀ k, ‖((1 / 2 : ℝ) : ℂ) *
        ((∑ j : Fin n, ((dec9Q n u j ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ))) - 1)‖ =
        (1 / 2 : ℝ) * ‖(∑ j : Fin n, ((dec9Q n u j ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ))) - 1‖ := by
      intro k
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    simp_rw [hhalf] at htend
    have h2 := (tendsto_const_nhds (x := (2 : ℝ))).sub (htend.const_mul 2)
    simpa [mul_assoc] using h2
  have hdiff_tend : Tendsto (fun k =>
      2 - ‖Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j0 : ℝ) : ℂ)) - 1‖) atTop (nhds 0) := by
    refine squeeze_zero ?_ ?_ (by have h := htend2.div_const (dec9Q n u j0 ^ 2); rwa [zero_div] at h)
    · intro k
      have h1 : ‖Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j0 : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j0 : ℝ) : ℂ)) - 1‖ ≤ 2 := by
        calc _ ≤ ‖Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j0 : ℝ) : ℂ))‖ + ‖(1 : ℂ)‖ :=
              norm_sub_le _ _
          _ = 2 := by rw [h1, norm_one]; norm_num
      linarith
    · intro k
      have := hnorm_sub k
      rw [← le_div_iff₀' hw] at this
      exact this
  have hnorm_tend : Tendsto (fun k =>
      ‖Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j0 : ℝ) : ℂ)) - 1‖) atTop (nhds 2) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).sub hdiff_tend
    simpa using h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_tend : Tendsto (fun k =>
      ‖Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j0 : ℝ) : ℂ)) - (-1)‖ ^ 2) atTop (nhds 0) := by
    have hpar : ∀ k,
        ‖Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j0 : ℝ) : ℂ)) - (-1)‖ ^ 2 =
        4 - ‖Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j0 : ℝ) : ℂ)) - 1‖ ^ 2 := by
      intro k
      set w : ℂ := Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j0 : ℝ) : ℂ))
      have hw1 : ‖w‖ = 1 := by simp only [w]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = Complex.normSq z := fun z => Complex.sq_norm z
      rw [sub_neg_eq_add, hsq, hsq]
      have hns1 : Complex.normSq w = 1 := by rw [← Complex.sq_norm, hw1]; norm_num
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im] at hns1 ⊢
      nlinarith
    simp_rw [hpar]
    have h4 := (tendsto_const_nhds (x := (4 : ℝ))).sub (hnorm_tend.pow 2)
    simpa [show (4 : ℝ) - 2 ^ 2 = 0 by norm_num] using h4
  have hsqrt := hsq_tend.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

private lemma dec9_necessity (t r : ℕ) (ht : 2 ≤ t) (hr : r.Prime) (hodd : Odd r)
    (u : Fin (2 ^ t * r - 1)) (hdiv : 2 ^ (t - 1) ∣ u.val + 1)
    (hndiv : ¬ (2 ^ t ∣ u.val + 1)) :
    letI := Matrix.instL2OpNormedRing (n := Fin 2 × Fin (2 ^ t * r - 1)) (𝕜 := ℂ)
    letI := Matrix.instL2OpNormedAlgebra (n := Fin 2 × Fin (2 ^ t * r - 1)) (𝕜 := ℂ)
    ¬ ∃ τ : ℕ → ℝ, Tendsto
      (fun k => ‖NormedSpace.exp ((-τ k) • ((-Complex.I) • dec9A (2 ^ t * r - 1))) (0, u) (1, u)‖)
      atTop (nhds (1 : ℝ)) := by
  letI := Matrix.instL2OpNormedRing (n := Fin 2 × Fin (2 ^ t * r - 1)) (𝕜 := ℂ)
  letI := Matrix.instL2OpNormedAlgebra (n := Fin 2 × Fin (2 ^ t * r - 1)) (𝕜 := ℂ)
  rintro ⟨τ, hτ⟩
  let n : ℕ := 2 ^ t * r - 1
  let N : ℕ := 2 ^ t * r
  have hr2 : 2 ≤ r := hr.two_le
  have hNpos : 1 ≤ N := by
    have : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hNn : n + 1 = N := Nat.sub_add_cancel hNpos
  simp_rw [dec9_exp_entry] at hτ
  let m : Fin r → ℕ := fun k =>
    let a := 1 + 2 ^ (t + 1) * k.val
    if a < N then a else 2 * N - a
  have hm_bounds : ∀ k : Fin r, 1 ≤ m k ∧ m k < N := by
    intro k
    dsimp only [m]
    have ha_lt : 1 + 2 ^ (t + 1) * k.val < 2 * N := by
      have hk : k.val + 1 ≤ r := k.isLt
      have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
      have hNdef : 2 * N = 2 ^ (t + 1) * r := by simp only [N, h2]; ring
      have h2t : 2 ≤ 2 ^ (t + 1) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ t + 1)
        simpa using this
      nlinarith
    have ha_ne : 1 + 2 ^ (t + 1) * k.val ≠ N := by
      intro heq
      have heven_N : Even N := by
        refine ⟨2 ^ (t - 1) * r, ?_⟩
        have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
          conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
          ring
        simp only [N, hpow]; ring
      have hodd_a : Odd (1 + 2 ^ (t + 1) * k.val) := by
        refine ⟨2 ^ t * k.val, ?_⟩
        rw [pow_succ]; ring
      rw [heq] at hodd_a
      exact (Nat.not_even_iff_odd.mpr hodd_a) heven_N
    split_ifs with h
    · exact ⟨by omega, h⟩
    · omega
  let idx : Fin r → Fin n := fun k => ⟨m k - 1, by have := hm_bounds k; omega⟩
  have hcos_eq : ∀ k : Fin r,
      dec9Lam n (idx k) = 2 * Real.cos (Real.pi / (N : ℝ) + 2 * Real.pi * (k.val : ℝ) / (r : ℝ)) := by
    intro k
    simp only [dec9Lam, idx]
    have hm1 : ((m k - 1 : ℕ) : ℝ) + 1 = (m k : ℝ) := by
      rw [Nat.cast_sub (hm_bounds k).1]; push_cast; ring
    have hNcast : (n : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hNn
    rw [hm1, hNcast]
    congr 1
    dsimp only [m]
    have ha_angle : ((1 + 2 ^ (t + 1) * k.val : ℕ) : ℝ) * Real.pi / (N : ℝ) =
        Real.pi / (N : ℝ) + 2 * Real.pi * (k.val : ℝ) / (r : ℝ) := by
      have hNne : (N : ℝ) ≠ 0 := by positivity
      have hrne : (r : ℝ) ≠ 0 := by positivity
      have hNval : (N : ℝ) = (2 : ℝ) ^ t * (r : ℝ) := by simp [N]
      push_cast
      rw [hNval, pow_succ]
      field_simp
    split_ifs with h
    · exact congrArg Real.cos ha_angle
    · have hle : 1 + 2 ^ (t + 1) * k.val ≤ 2 * N := by
        have hk : k.val + 1 ≤ r := k.isLt
        have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
        have hNdef : 2 * N = 2 ^ (t + 1) * r := by simp only [N, h2]; ring
        nlinarith [Nat.one_le_pow (t + 1) 2 (by norm_num)]
      rw [Nat.cast_sub hle]
      have hangle : (((2 * N : ℕ) : ℝ) - ((1 + 2 ^ (t + 1) * k.val : ℕ) : ℝ)) * Real.pi / (N : ℝ) =
          2 * Real.pi - ((1 + 2 ^ (t + 1) * k.val : ℕ) : ℝ) * Real.pi / (N : ℝ) := by
        have hNne : (N : ℝ) ≠ 0 := by positivity
        push_cast; field_simp
      rw [hangle, Real.cos_two_pi_sub, ha_angle]
  have hsum_lam : ∑ k : Fin r, dec9Lam n (idx k) = 0 := by
    simp_rw [hcos_eq, ← Finset.mul_sum]
    suffices h0 : ∑ k : Fin r, Real.cos (Real.pi / (N : ℝ) + 2 * Real.pi * (k.val : ℝ) / (r : ℝ)) = 0 by
      rw [h0, mul_zero]
    set ω : ℂ := Complex.exp (Complex.I * (2 * Real.pi / (r : ℂ)))
    set c : ℂ := Complex.exp (Complex.I * (Real.pi / (N : ℂ)))
    have hω_ne : ω ≠ 1 := by
      intro h
      rw [Complex.exp_eq_one_iff] at h
      rcases h with ⟨k, hk⟩
      have h1 : ((2 * Real.pi / (r : ℝ) : ℝ) : ℂ) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
        apply mul_left_cancel₀ Complex.I_ne_zero
        calc Complex.I * ((2 * Real.pi / (r : ℝ) : ℝ) : ℂ)
            = Complex.I * (2 * ↑Real.pi / (r : ℂ)) := by push_cast; ring
          _ = ↑k * (2 * ↑Real.pi * Complex.I) := hk
          _ = Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
      have h2 : 2 * Real.pi / (r : ℝ) = (k : ℝ) * (2 * Real.pi) := Complex.ofReal_injective h1
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hrne : (r : ℝ) ≠ 0 := by positivity
      have h3 : (1 : ℝ) = (k : ℝ) * (r : ℝ) := by field_simp at h2; nlinarith
      have h4 : (1 : ℤ) = k * (r : ℤ) := by exact_mod_cast h3
      have hdvd : (r : ℤ) ∣ 1 := ⟨k, by linarith⟩
      have : r = 1 := Int.natCast_dvd_natCast.mp hdvd |> Nat.eq_one_of_dvd_one
      omega
    have hωr : ω ^ r = 1 := by
      rw [← Complex.exp_nat_mul]
      have hrne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (r : ℂ) * (Complex.I * (2 * ↑Real.pi / (r : ℂ))) = 2 * ↑Real.pi * Complex.I := by
        field_simp
      rw [harg, Complex.exp_two_pi_mul_I]
    have hgeom : ∑ k : Fin r, c * ω ^ k.val = 0 := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => ω ^ k) r,
          geom_sum_eq hω_ne r, hωr, sub_self, zero_div, mul_zero]
    have hre : (∑ k : Fin r, c * ω ^ k.val).re =
        ∑ k : Fin r, Real.cos (Real.pi / (N : ℝ) + 2 * Real.pi * (k.val : ℝ) / (r : ℝ)) := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      have harg : Complex.I * (↑Real.pi / ↑N) + ↑k.val * (Complex.I * (2 * ↑Real.pi / ↑r)) =
          ((Real.pi / (N : ℝ) + 2 * Real.pi * (k.val : ℝ) / (r : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    rw [← hre, hgeom, Complex.zero_re]
  have hw_pos : ∀ k : Fin r, 0 < dec9Q n u (idx k) ^ 2 := by
    intro k
    apply sq_pos_of_ne_zero
    simp only [dec9Q, idx]
    apply mul_ne_zero
    · exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    · intro hsin
      rw [Real.sin_eq_zero_iff] at hsin
      rcases hsin with ⟨q, hq⟩
      have hm1 : ((m k - 1 : ℕ) : ℝ) + 1 = (m k : ℝ) := by
        rw [Nat.cast_sub (hm_bounds k).1]; push_cast; ring
      have hNcast : (n : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hNn
      rw [hm1, hNcast] at hq
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hNne : (N : ℝ) ≠ 0 := by positivity
      have hmul : ((u.val + 1 : ℕ) : ℝ) * (m k : ℝ) = (q : ℝ) * (N : ℝ) := by
        push_cast at hq ⊢
        field_simp at hq
        nlinarith
      have hint : ((u.val + 1 : ℕ) : ℤ) * (m k : ℤ) = q * (N : ℤ) := by exact_mod_cast hmul
      have hdvd : N ∣ (u.val + 1) * m k := by
        have : (N : ℤ) ∣ ((u.val + 1) * m k : ℕ) := ⟨q, by push_cast at hint ⊢; linarith⟩
        exact Int.natCast_dvd_natCast.mp this
      rcases hdiv with ⟨s, hs⟩
      have hs_odd : Odd s := by
        by_contra hnot
        rw [Nat.not_odd_iff_even] at hnot
        rcases hnot with ⟨s', hs'⟩
        apply hndiv
        refine ⟨s', ?_⟩
        have hpow : 2 ^ t = 2 ^ (t - 1) * 2 := by
          conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
        rw [hs, hs', hpow]; ring
      have hm_odd : Odd (m k) := by
        dsimp only [m]
        have ha_odd : Odd (1 + 2 ^ (t + 1) * k.val) := ⟨2 ^ t * k.val, by rw [pow_succ]; ring⟩
        split_ifs with h
        · exact ha_odd
        · have hle : 1 + 2 ^ (t + 1) * k.val ≤ 2 * N := by
            have hk : k.val + 1 ≤ r := k.isLt
            have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
            have hNdef : 2 * N = 2 ^ (t + 1) * r := by simp only [N, h2]; ring
            nlinarith [Nat.one_le_pow (t + 1) 2 (by norm_num)]
          rcases ha_odd with ⟨c, hc⟩
          refine ⟨N - c - 1, ?_⟩
          omega
      have h2dvd : 2 ∣ s * m k := by
        have hpow : N = 2 ^ (t - 1) * (2 * r) := by
          have : 2 ^ t = 2 ^ (t - 1) * 2 := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
          simp only [N, this]; ring
        rw [hs, hpow, mul_assoc] at hdvd
        have hpos : 0 < 2 ^ (t - 1) := by positivity
        have hdvd2 : 2 * r ∣ s * m k := (Nat.mul_dvd_mul_iff_left hpos).mp hdvd
        exact dvd_trans (dvd_mul_right 2 r) hdvd2
      have hprod_odd : Odd (s * m k) := hs_odd.mul hm_odd
      exact (Nat.not_even_iff_odd.mpr hprod_odd) (even_iff_two_dvd.mpr h2dvd)
  have hprod_tend : Tendsto
      (fun j => ∏ k : Fin r, Complex.exp (Complex.I * ((2 * τ j * dec9Lam n (idx k) : ℝ) : ℂ)))
      atTop (nhds (∏ _k : Fin r, (-1 : ℂ))) :=
    tendsto_finsetProd Finset.univ (fun k _ => dec9_phase_tendsto_neg_one u (idx k) τ (hw_pos k) hτ)
  have hprod_one : ∀ j,
      ∏ k : Fin r, Complex.exp (Complex.I * ((2 * τ j * dec9Lam n (idx k) : ℝ) : ℂ)) = 1 := by
    intro j
    rw [← Complex.exp_sum]
    have hsum0 : ∑ k : Fin r, Complex.I * ((2 * τ j * dec9Lam n (idx k) : ℝ) : ℂ) = 0 := by
      have : ∀ k : Fin r, Complex.I * ((2 * τ j * dec9Lam n (idx k) : ℝ) : ℂ) =
          (Complex.I * ((2 * τ j : ℝ) : ℂ)) * ((dec9Lam n (idx k) : ℝ) : ℂ) := by
        intro k; push_cast; ring
      simp_rw [this, ← Finset.mul_sum, ← Complex.ofReal_sum, hsum_lam, Complex.ofReal_zero,
        mul_zero]
    rw [hsum0, Complex.exp_zero]
  simp_rw [hprod_one] at hprod_tend
  have hneg : ∏ _k : Fin r, (-1 : ℂ) = -1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hodd.neg_one_pow]
  rw [hneg] at hprod_tend
  have h1 : (1 : ℂ) = -1 := tendsto_nhds_unique tendsto_const_nhds hprod_tend
  norm_num at h1


private def dec9S (t r : ℕ) : Finset (Fin (2 ^ t * r - 1)) :=
  Finset.univ.filter (fun j => j.val + 1 < 2 ^ (t - 1) * r ∧ ¬ (r ∣ j.val + 1))

private lemma dec9_geom_alt_mul (d r : ℕ) (hodd : Odd r) :
    (Polynomial.X ^ d + (1 : Polynomial ℚ)) *
      (∑ k ∈ Finset.range r, Polynomial.C ((-1 : ℚ) ^ k) * Polynomial.X ^ (k * d)) =
    Polynomial.X ^ (r * d) + 1 := by
  rw [add_mul, one_mul, Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.range r, Polynomial.X ^ d * (Polynomial.C ((-1 : ℚ) ^ k) * Polynomial.X ^ (k * d)) =
      ∑ k ∈ Finset.range r, Polynomial.C ((-1 : ℚ) ^ k) * Polynomial.X ^ ((k + 1) * d) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [show (k + 1) * d = d + k * d by ring, pow_add]
    ring
  rw [h1]
  rcases hodd with ⟨m, rfl⟩
  have hsum : ∀ s : ℕ,
      (∑ k ∈ Finset.range (s + 1), Polynomial.C ((-1 : ℚ) ^ k) * Polynomial.X ^ ((k + 1) * d)) +
      (∑ k ∈ Finset.range (s + 1), Polynomial.C ((-1 : ℚ) ^ k) * Polynomial.X ^ (k * d)) =
      Polynomial.C ((-1 : ℚ) ^ s) * Polynomial.X ^ ((s + 1) * d) + 1 := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.sum_range_succ]
      conv_lhs => arg 2; rw [Finset.sum_range_succ]
      have hre : (∑ k ∈ Finset.range (s + 1), Polynomial.C ((-1 : ℚ) ^ k) * Polynomial.X ^ ((k + 1) * d) +
          Polynomial.C ((-1 : ℚ) ^ (s + 1)) * Polynomial.X ^ ((s + 1 + 1) * d)) +
          (∑ k ∈ Finset.range (s + 1), Polynomial.C ((-1 : ℚ) ^ k) * Polynomial.X ^ (k * d) +
          Polynomial.C ((-1 : ℚ) ^ (s + 1)) * Polynomial.X ^ ((s + 1) * d)) =
          ((∑ k ∈ Finset.range (s + 1), Polynomial.C ((-1 : ℚ) ^ k) * Polynomial.X ^ ((k + 1) * d)) +
          (∑ k ∈ Finset.range (s + 1), Polynomial.C ((-1 : ℚ) ^ k) * Polynomial.X ^ (k * d))) +
          Polynomial.C ((-1 : ℚ) ^ (s + 1)) * Polynomial.X ^ ((s + 1 + 1) * d) +
          Polynomial.C ((-1 : ℚ) ^ (s + 1)) * Polynomial.X ^ ((s + 1) * d) := by ring
      rw [hre, ih]
      have hneg : Polynomial.C ((-1 : ℚ) ^ (s + 1)) = -Polynomial.C ((-1 : ℚ) ^ s) := by
        rw [pow_succ, mul_neg_one, map_neg]
      rw [hneg]
      ring
  have h2m := hsum (2 * m)
  have heven : (-1 : ℚ) ^ (2 * m) = 1 := by simp [pow_mul]
  rw [heven, map_one, one_mul] at h2m
  exact h2m

private lemma dec9_lam_lin_indep (t r : ℕ) (ht : 2 ≤ t) (hr : r.Prime) (hodd : Odd r)
    (c : Fin (2 ^ t * r - 1) → ℤ)
    (hsum : ∑ j ∈ dec9S t r, (c j : ℝ) * dec9Lam (2 ^ t * r - 1) j = 0) :
    ∀ j ∈ dec9S t r, c j = 0 := by
  let n : ℕ := 2 ^ t * r - 1
  let N : ℕ := 2 ^ t * r
  let M : ℕ := 2 ^ (t + 1) * r
  have hr2 : 2 ≤ r := hr.two_le
  have hr3 : 3 ≤ r := by
    rcases hodd with ⟨m, hm⟩
    omega
  have hNpos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hMpos : 0 < M := by positivity
  have hNn : n + 1 = N := Nat.sub_add_cancel hNpos
  set ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / (M : ℂ))
  have hprim : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M (ne_of_gt hMpos)
  have hζ_arg : 2 * ↑Real.pi * Complex.I / (M : ℂ) = Complex.I * (↑Real.pi / (N : ℂ)) := by
    have hMcast : (M : ℂ) = 2 * (N : ℂ) := by
      have : M = 2 * N := by simp only [M, N, pow_succ]; ring
      exact_mod_cast this
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hMcast]
    field_simp
  have hζN : ζ ^ N = -1 := by
    simp only [ζ, hζ_arg]
    rw [← Complex.exp_nat_mul]
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (N : ℂ) * (Complex.I * (↑Real.pi / (N : ℂ))) = ↑Real.pi * Complex.I := by
      field_simp
    rw [h1, Complex.exp_pi_mul_I]
  have hlam_ζ : ∀ j : Fin n,
      ((dec9Lam n j : ℝ) : ℂ) = ζ ^ (j.val + 1) - ζ ^ (N - (j.val + 1)) := by
    intro j
    have hjlt : j.val + 1 < N := by omega
    have hNcast : (n : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hNn
    simp only [dec9Lam, hNcast]
    have h1 : ζ ^ (j.val + 1) =
        Complex.exp ((((j.val : ℝ) + 1) * Real.pi / (N : ℝ) : ℝ) * Complex.I) := by
      simp only [ζ, hζ_arg, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have h2 : ζ ^ (N - (j.val + 1)) =
        -Complex.exp (-((((j.val : ℝ) + 1) * Real.pi / (N : ℝ) : ℝ) * Complex.I)) := by
      have hmul : ζ ^ (N - (j.val + 1)) * ζ ^ (j.val + 1) = -1 := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hjlt), hζN]
      have hne : ζ ^ (j.val + 1) ≠ 0 := by rw [h1]; exact Complex.exp_ne_zero _
      apply mul_right_cancel₀ hne
      rw [hmul, h1, neg_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [h1, h2, sub_neg_eq_add]
    set θ : ℝ := ((j.val : ℝ) + 1) * Real.pi / (N : ℝ)
    rw [Complex.exp_mul_I, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.ofReal_neg,
      Complex.cos_neg, Complex.sin_neg]
    ring
  let f : Polynomial ℚ :=
    ∑ j ∈ dec9S t r, Polynomial.C (c j : ℚ) * (Polynomial.X ^ (j.val + 1) - Polynomial.X ^ (N - (j.val + 1)))
  have hf_root : Polynomial.aeval ζ f = 0 := by
    simp only [f, map_sum, map_mul, map_sub, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      eq_ratCast, Rat.cast_intCast]
    have hterm : ∀ j ∈ dec9S t r,
        ((c j : ℂ) * (ζ ^ (j.val + 1) - ζ ^ (N - (j.val + 1)))) =
        (((c j : ℝ) * dec9Lam n j : ℝ) : ℂ) := by
      intro j _
      rw [← hlam_ζ j]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, hsum, Complex.ofReal_zero]
  let g : Polynomial ℚ :=
    ∑ k ∈ Finset.range r, Polynomial.C ((-1 : ℚ) ^ k) * Polynomial.X ^ (k * 2 ^ t)
  have hg_mul : (Polynomial.X ^ (2 ^ t) + (1 : Polynomial ℚ)) * g = Polynomial.X ^ N + 1 := by
    have hNcomm : r * 2 ^ t = N := by simp only [N]; ring
    rw [← hNcomm]
    exact dec9_geom_alt_mul (2 ^ t) r hodd
  have hg_root : Polynomial.aeval ζ g = 0 := by
    have hprod : (ζ ^ (2 ^ t) + 1) * Polynomial.aeval ζ g = 0 := by
      have := congrArg (Polynomial.aeval ζ) hg_mul
      simp only [map_mul, map_add, map_pow, Polynomial.aeval_X, map_one] at this
      rw [this, hζN]; ring
    have hne : ζ ^ (2 ^ t) + 1 ≠ 0 := by
      intro h0
      have him : (ζ ^ (2 ^ t) + 1).im = 0 := by rw [h0, Complex.zero_im]
      have harg2 : ζ ^ (2 ^ t) = Complex.exp ((Real.pi / (r : ℝ) : ℝ) * Complex.I) := by
        simp only [ζ, hζ_arg, ← Complex.exp_nat_mul]
        congr 1
        have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hrne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hNval : (N : ℂ) = (2 : ℂ) ^ t * (r : ℂ) := by simp [N]
        push_cast; rw [hNval]; field_simp
      rw [harg2, Complex.add_im, Complex.one_im, add_zero, Complex.exp_ofReal_mul_I_im] at him
      have hpos : 0 < Real.sin (Real.pi / (r : ℝ)) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · positivity
        · exact div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < r))
      linarith
    exact (mul_eq_zero.mp hprod).resolve_left hne
  haveI : NeZero M := ⟨ne_of_gt hMpos⟩
  have hmin : minpoly ℚ ζ = Polynomial.cyclotomic M ℚ :=
    (hprim.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hMpos)).symm
  have hdvd_f : Polynomial.cyclotomic M ℚ ∣ f := by
    rw [← hmin]; exact minpoly.dvd ℚ ζ hf_root
  have hdvd_g : Polynomial.cyclotomic M ℚ ∣ g := by
    rw [← hmin]; exact minpoly.dvd ℚ ζ hg_root
  have hg_coeff : ∀ m : ℕ, g.coeff m =
      if 2 ^ t ∣ m ∧ m / 2 ^ t < r then (-1 : ℚ) ^ (m / 2 ^ t) else 0 := by
    intro m
    simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hcond : 2 ^ t ∣ m ∧ m / 2 ^ t < r
    · simp only [hcond, ite_true]
      rw [Finset.sum_eq_single (m / 2 ^ t)]
      · have heq : m / 2 ^ t * 2 ^ t = m := Nat.div_mul_cancel hcond.1
        simp [heq]
      · intro k _ hne
        have : m ≠ k * 2 ^ t := by
          intro hmk
          apply hne
          rw [hmk, Nat.mul_div_cancel _ (by positivity)]
        simp [this]
      · intro hnot; exact absurd (Finset.mem_range.mpr hcond.2) hnot
    · simp only [hcond, ite_false]
      apply Finset.sum_eq_zero
      intro k hk
      have hkr : k < r := Finset.mem_range.mp hk
      have hne : m ≠ k * 2 ^ t := by
        intro hmk
        apply hcond
        refine ⟨⟨k, by linarith⟩, ?_⟩
        rw [hmk, Nat.mul_div_cancel _ (by positivity)]
        exact hkr
      simp [hne]
  have hg_deg : g.natDegree = (r - 1) * 2 ^ t := by
    have hcoeff_top : g.coeff ((r - 1) * 2 ^ t) = 1 := by
      rw [hg_coeff]
      have hd : 2 ^ t ∣ (r - 1) * 2 ^ t := dvd_mul_left _ _
      have hdiv : (r - 1) * 2 ^ t / 2 ^ t = r - 1 := Nat.mul_div_cancel _ (by positivity)
      have hlt : r - 1 < r := by omega
      simp only [hd, hdiv, hlt, and_self, ite_true]
      rcases hodd with ⟨m, hm⟩
      have : r - 1 = 2 * m := by omega
      rw [this]; simp [pow_mul]
    have hg_ne : g ≠ 0 := by
      intro h0; rw [h0, Polynomial.coeff_zero] at hcoeff_top; norm_num at hcoeff_top
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [hg_coeff]
      split_ifs with hc
      · exfalso
        have h1 : m / 2 ^ t ≤ r - 1 := by omega
        have h2 : m = m / 2 ^ t * 2 ^ t := (Nat.div_mul_cancel hc.1).symm
        have h3 : m ≤ (r - 1) * 2 ^ t := by
          calc m = m / 2 ^ t * 2 ^ t := h2
            _ ≤ (r - 1) * 2 ^ t := Nat.mul_le_mul_right _ h1
        omega
      · rfl
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_top]; norm_num)
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hg_deg, hg_coeff]
    have hd : 2 ^ t ∣ (r - 1) * 2 ^ t := dvd_mul_left _ _
    have hdiv : (r - 1) * 2 ^ t / 2 ^ t = r - 1 := Nat.mul_div_cancel _ (by positivity)
    have hlt : r - 1 < r := by omega
    simp only [hd, hdiv, hlt, and_self, ite_true]
    rcases hodd with ⟨m, hm⟩
    have : r - 1 = 2 * m := by omega
    rw [this]; simp [pow_mul]
  have hcyc_deg : (Polynomial.cyclotomic M ℚ).natDegree = (r - 1) * 2 ^ t := by
    rw [Polynomial.natDegree_cyclotomic]
    have hcop : Nat.Coprime (2 ^ (t + 1)) r :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro h2r
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2r))).pow_left (t + 1)
    rw [show M = 2 ^ (t + 1) * r from rfl, Nat.totient_mul hcop,
        Nat.totient_prime_pow Nat.prime_two (by omega : 0 < t + 1),
        Nat.totient_prime hr]
    simp; ring
  have hcyc_eq_g : Polynomial.cyclotomic M ℚ = g := by
    rcases hdvd_g with ⟨u, hu⟩
    have hcyc_monic : (Polynomial.cyclotomic M ℚ).Monic := Polynomial.cyclotomic.monic M ℚ
    have hu_ne : u ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hu; exact hg_monic.ne_zero hu
    have hdeg_sum : g.natDegree = (Polynomial.cyclotomic M ℚ).natDegree + u.natDegree := by
      rw [hu, Polynomial.natDegree_mul hcyc_monic.ne_zero hu_ne]
    have hu_deg : u.natDegree = 0 := by omega
    have hu_lc : u.leadingCoeff = 1 := by
      have h1 : g.leadingCoeff = (Polynomial.cyclotomic M ℚ).leadingCoeff * u.leadingCoeff := by
        rw [hu, Polynomial.leadingCoeff_mul]
      rw [hg_monic.leadingCoeff, hcyc_monic.leadingCoeff, one_mul] at h1
      exact h1.symm
    have hu_one : u = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg]
      have : u.coeff 0 = 1 := by rw [← hu_deg]; exact hu_lc
      rw [this, map_one]
    rw [hu, hu_one, mul_one]
  rw [hcyc_eq_g] at hdvd_f
  rcases hdvd_f with ⟨q, hfq⟩
  have hf_coeff_zero_of_dvd : ∀ m : ℕ, r ∣ m → f.coeff m = 0 := by
    intro m hm
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow]
    apply Finset.sum_eq_zero
    intro j hj
    have hjS := (Finset.mem_filter.mp hj).2
    have hne1 : m ≠ j.val + 1 := by
      intro heq; subst heq; exact hjS.2 hm
    have hne2 : m ≠ N - (j.val + 1) := by
      intro heq
      apply hjS.2
      have h1 : r ∣ N := dvd_mul_left r (2 ^ t)
      have h2 : j.val + 1 + m = N := by omega
      exact (Nat.dvd_add_left hm).mp (h2.symm ▸ h1)
    simp [hne1, hne2]
  have hf_deg_lt : ∀ m : ℕ, N ≤ m → f.coeff m = 0 := by
    intro m hm
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow]
    apply Finset.sum_eq_zero
    intro j _
    have hne1 : m ≠ j.val + 1 := by omega
    have hne2 : m ≠ N - (j.val + 1) := by omega
    simp [hne1, hne2]
  have hq_zero : q = 0 := by
    by_contra hq_ne
    have hf_ne : f ≠ 0 := by
      rw [hfq]; exact mul_ne_zero hg_monic.ne_zero hq_ne
    have hf_deg : f.natDegree < N := by
      by_contra hge
      push Not at hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne (hf_deg_lt f.natDegree hge)
    have hq_deg : q.natDegree < 2 ^ t := by
      have hsum_deg : f.natDegree = g.natDegree + q.natDegree := by
        rw [hfq, Polynomial.natDegree_mul hg_monic.ne_zero hq_ne]
      rw [hg_deg] at hsum_deg
      have hNeq : (r - 1) * 2 ^ t + 2 ^ t = N := by
        have := Nat.sub_add_cancel (by omega : 1 ≤ r)
        calc (r - 1) * 2 ^ t + 2 ^ t = (r - 1 + 1) * 2 ^ t := by ring
          _ = r * 2 ^ t := by rw [this]
          _ = N := by simp only [N]; ring
      omega
    have hcoeff_block : ∀ k a : ℕ, k < r → a < 2 ^ t →
        f.coeff (k * 2 ^ t + a) = (-1 : ℚ) ^ k * q.coeff a := by
      intro k a hk ha
      rw [hfq, Polynomial.coeff_mul]
      rw [Finset.sum_eq_single (k * 2 ^ t, a)]
      · rw [hg_coeff]
        have hd : 2 ^ t ∣ k * 2 ^ t := dvd_mul_left _ _
        have hdiv : k * 2 ^ t / 2 ^ t = k := Nat.mul_div_cancel _ (by positivity)
        simp [hd, hdiv, hk]
      · intro p hp hne
        have hp_sum : p.1 + p.2 = k * 2 ^ t + a := by simpa using hp
        by_cases hp2 : 2 ^ t ≤ p.2
        · have hq0 : q.coeff p.2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hq0, mul_zero]
        · push Not at hp2
          rw [hg_coeff]
          split_ifs with hc
          · exfalso
            rcases hc.1 with ⟨k', hk'⟩
            have hk'eq : p.1 = k' * 2 ^ t := by linarith
            have hk_eq : k' = k := by
              have h1 : 2 ^ t * k' + p.2 = 2 ^ t * k + a := by linarith
              have hdiv1 := congrArg (· / 2 ^ t) h1
              rw [Nat.mul_add_div (by positivity), Nat.mul_add_div (by positivity),
                  Nat.div_eq_of_lt hp2, Nat.div_eq_of_lt ha] at hdiv1
              omega
            have hp1 : p.1 = k * 2 ^ t := by rw [hk'eq, hk_eq]
            apply hne
            ext
            · exact hp1
            · dsimp; omega
          · rw [zero_mul]
      · intro hnot
        exact absurd (by simp : (k * 2 ^ t, a) ∈ Finset.HasAntidiagonal.antidiagonal (k * 2 ^ t + a)) hnot
    have hq_all_zero : ∀ a : ℕ, q.coeff a = 0 := by
      intro a
      by_cases ha : a < 2 ^ t
      · haveI : Fact r.Prime := ⟨hr⟩
        have h2t_ne : ((2 ^ t : ℕ) : ZMod r) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hdvd
          have h2 : r ∣ 2 := hr.dvd_of_dvd_pow hdvd
          have := Nat.le_of_dvd (by norm_num) h2
          omega
        let k_z : ZMod r := -(a : ZMod r) * ((2 ^ t : ℕ) : ZMod r)⁻¹
        let k : ℕ := k_z.val
        have hk_lt : k < r := ZMod.val_lt k_z
        have hkdvd : r ∣ k * 2 ^ t + a := by
          rw [← ZMod.natCast_eq_zero_iff]
          push_cast
          have hval : (k : ZMod r) = k_z := ZMod.natCast_zmod_val k_z
          rw [hval]
          simp only [k_z, mul_assoc]
          rw [show (2 : ZMod r) ^ t = ((2 ^ t : ℕ) : ZMod r) by push_cast; rfl,
              inv_mul_cancel₀ h2t_ne, mul_one, neg_add_cancel]
        have hf0 := hf_coeff_zero_of_dvd (k * 2 ^ t + a) hkdvd
        rw [hcoeff_block k a hk_lt ha] at hf0
        have hpow_ne : (-1 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
        exact (mul_eq_zero.mp hf0).resolve_left hpow_ne
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    apply hq_ne
    ext a
    simp [hq_all_zero a]
  have hf_zero : f = 0 := by rw [hfq, hq_zero, mul_zero]
  intro j hj
  have hcoeff : f.coeff (j.val + 1) = (c j : ℚ) := by
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · have hjlt : j.val + 1 < 2 ^ (t - 1) * r := (Finset.mem_filter.mp hj).2.1
      have hNhalf : 2 * (2 ^ (t - 1) * r) = N := by
        have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
          conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
          ring
        simp only [N, hpow]; ring
      have hne : j.val + 1 ≠ N - (j.val + 1) := by omega
      simp [hne]
    · intro j' hj' hne
      have hjlt : j.val + 1 < 2 ^ (t - 1) * r := (Finset.mem_filter.mp hj).2.1
      have hj'lt : j'.val + 1 < 2 ^ (t - 1) * r := (Finset.mem_filter.mp hj').2.1
      have hNhalf : 2 * (2 ^ (t - 1) * r) = N := by
        have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
          conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
          ring
        simp only [N, hpow]; ring
      have h1 : j.val ≠ j'.val := fun heq => hne (Fin.ext heq.symm)
      have h2 : j.val + 1 ≠ N - (j'.val + 1) := by omega
      simp [h1, h2]
    · intro hnot; exact absurd hj hnot
  rw [hf_zero, Polynomial.coeff_zero] at hcoeff
  exact_mod_cast hcoeff.symm


private lemma dec9_exp_avg_tendsto_zero (α : ℝ) (hα : α ≠ 0) :
    Tendsto (fun R : ℝ =>
      (((2 * R : ℝ) : ℂ)⁻¹) * ∫ τ in (-R)..R, Complex.exp (Complex.I * ((τ * α : ℝ) : ℂ)))
      atTop (nhds 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  have hbound : ∀ R : ℝ, 0 < R →
      ‖(((2 * R : ℝ) : ℂ)⁻¹) * ∫ τ in (-R)..R, Complex.exp (Complex.I * ((τ * α : ℝ) : ℂ))‖ ≤
        (R * |α|)⁻¹ := by
    intro R hR
    have hfun : (fun τ : ℝ => Complex.exp (Complex.I * ((τ * α : ℝ) : ℂ))) =
        (fun τ : ℝ => Complex.exp ((Complex.I * (α : ℂ)) * (τ : ℂ))) := by
      funext τ; congr 1; push_cast; ring
    rw [hfun]
    have hc : Complex.I * (α : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hα)
    rw [integral_exp_mul_complex hc, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 2 * R), norm_div, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hnum : ‖Complex.exp (Complex.I * (α : ℂ) * (R : ℂ)) -
        Complex.exp (Complex.I * (α : ℂ) * ((-R : ℝ) : ℂ))‖ ≤ 2 := by
      have h1 : ‖Complex.exp (Complex.I * (α : ℂ) * (R : ℂ))‖ = 1 := by
        have : Complex.I * (α : ℂ) * (R : ℂ) = ((α * R : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖Complex.exp (Complex.I * (α : ℂ) * ((-R : ℝ) : ℂ))‖ = 1 := by
        have : Complex.I * (α : ℂ) * ((-R : ℝ) : ℂ) = ((α * (-R) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      calc _ ≤ ‖Complex.exp (Complex.I * (α : ℂ) * (R : ℂ))‖ +
              ‖Complex.exp (Complex.I * (α : ℂ) * ((-R : ℝ) : ℂ))‖ := norm_sub_le _ _
        _ = 2 := by rw [h1, h2]; norm_num
    have hαpos : 0 < |α| := abs_pos.mpr hα
    calc (2 * R)⁻¹ * (‖Complex.exp (Complex.I * ↑α * ↑R) - Complex.exp (Complex.I * ↑α * ↑(-R))‖ / |α|)
        ≤ (2 * R)⁻¹ * (2 / |α|) := by gcongr
      _ = (R * |α|)⁻¹ := by field_simp
  have htend0 : Tendsto (fun R : ℝ => (R * |α|)⁻¹) atTop (nhds 0) := by
    have hαpos : 0 < |α| := abs_pos.mpr hα
    exact tendsto_inv_atTop_zero.comp (Filter.Tendsto.atTop_mul_const hαpos tendsto_id)
  refine squeeze_zero' (Eventually.of_forall (fun R => norm_nonneg _)) ?_ htend0
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact hbound R hR

private lemma dec9_rpow_root_tendsto_one (d : ℕ) :
    Tendsto (fun m : ℕ =>
      (2 * ((m : ℝ) + 2) ^ (d + 1)) ^ (-(1 / (2 * ((m : ℝ) + 1))))) atTop (nhds 1) := by
  have hlog_div : Tendsto (fun m : ℕ =>
      Real.log (2 * ((m : ℝ) + 2) ^ (d + 1)) / (2 * ((m : ℝ) + 1))) atTop (nhds 0) := by
    have hlog_id : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
    have hshift : Tendsto (fun m : ℕ => ((m : ℝ) + 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hlog_m2 : Tendsto (fun m : ℕ => Real.log ((m : ℝ) + 2) / ((m : ℝ) + 2)) atTop (nhds 0) :=
      hlog_id.comp hshift
    have hratio : Tendsto (fun m : ℕ => ((m : ℝ) + 2) / (2 * ((m : ℝ) + 1))) atTop (nhds (1 / 2)) := by
      have h1 : ∀ m : ℕ, ((m : ℝ) + 2) / (2 * ((m : ℝ) + 1)) =
          1 / 2 + 1 / (2 * ((m : ℝ) + 1)) := by
        intro m
        have hne : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      simp_rw [h1]
      have hinv : Tendsto (fun m : ℕ => 1 / (2 * ((m : ℝ) + 1))) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      have hadd := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hinv
      simpa using hadd
    have hpart2 : Tendsto (fun m : ℕ =>
        ((d : ℝ) + 1) * (Real.log ((m : ℝ) + 2) / (2 * ((m : ℝ) + 1)))) atTop (nhds 0) := by
      have hmul : Tendsto (fun m : ℕ =>
          (Real.log ((m : ℝ) + 2) / ((m : ℝ) + 2)) * (((m : ℝ) + 2) / (2 * ((m : ℝ) + 1))))
          atTop (nhds (0 * (1 / 2))) := hlog_m2.mul hratio
      simp only [zero_mul] at hmul
      have heq : ∀ m : ℕ,
          (Real.log ((m : ℝ) + 2) / ((m : ℝ) + 2)) * (((m : ℝ) + 2) / (2 * ((m : ℝ) + 1))) =
          Real.log ((m : ℝ) + 2) / (2 * ((m : ℝ) + 1)) := by
        intro m
        have hne : (m : ℝ) + 2 ≠ 0 := by positivity
        field_simp
      simp_rw [heq] at hmul
      simpa using hmul.const_mul ((d : ℝ) + 1)
    have hpart1 : Tendsto (fun m : ℕ => Real.log 2 / (2 * ((m : ℝ) + 1))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have hsum := hpart1.add hpart2
    simp only [add_zero] at hsum
    refine hsum.congr (fun m => ?_)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  have hneg : Tendsto (fun m : ℕ =>
      -(Real.log (2 * ((m : ℝ) + 2) ^ (d + 1)) / (2 * ((m : ℝ) + 1)))) atTop (nhds 0) := by
    simpa using hlog_div.neg
  have hexp := (Real.continuous_exp.tendsto 0).comp hneg
  simp only [Real.exp_zero] at hexp
  refine hexp.congr (fun m => ?_)
  dsimp only [Function.comp_def]
  rw [Real.rpow_def_of_pos (by positivity)]
  congr 1; ring

private lemma dec9_bohr_exists_tau {ι : Type*} [DecidableEq ι] (S : Finset ι) (lam : ι → ℝ)
    (hind : ∀ a b : ι → ℕ, (∑ j ∈ S, (a j : ℝ) * lam j = ∑ j ∈ S, (b j : ℝ) * lam j) →
      ∀ j ∈ S, a j = b j) (m : ℕ) :
    ∃ τ : ℝ,
      ((S.card : ℝ) + 1) * (2 * ((m : ℝ) + 2) ^ (S.card + 1)) ^ (-(1 / (2 * ((m : ℝ) + 1)))) ≤
        ‖1 - ∑ j ∈ S, Complex.exp (Complex.I * ((2 * τ * lam j : ℝ) : ℂ))‖ := by
  let T := Option {j // j ∈ S}
  let ω : T → ℝ := fun x => match x with | none => 0 | some j => 2 * lam j.1
  let sgn : T → ℂ := fun x => match x with | none => 1 | some _ => -1
  let P : ℝ → ℂ := fun τ => ∑ x : T, sgn x * Complex.exp (Complex.I * ((τ * ω x : ℝ) : ℂ))
  have hTcard : Fintype.card T = S.card + 1 := by
    simp [T, Fintype.card_option, Fintype.card_coe]
  have hP_eq : ∀ τ : ℝ, P τ = 1 - ∑ j ∈ S, Complex.exp (Complex.I * ((2 * τ * lam j : ℝ) : ℂ)) := by
    intro τ
    dsimp only [P, T]
    rw [Fintype.sum_option]
    simp only [sgn, ω, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
      one_mul, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    congr 2
    rw [← Finset.sum_coe_sort S (fun j => Complex.exp (Complex.I * ((2 * τ * lam j : ℝ) : ℂ)))]
    apply Finset.sum_congr rfl
    intro j _
    congr 1; push_cast; ring
  let cnt : (Fin (m + 1) → T) → (T → ℕ) := fun f x => (Finset.univ.filter (fun k => f k = x)).card
  let C : Finset (T → ℕ) := Finset.univ.image cnt
  let N : (T → ℕ) → ℕ := fun c => (Finset.univ.filter (fun f : Fin (m + 1) → T => cnt f = c)).card
  let Ω : (T → ℕ) → ℝ := fun c => ∑ x : T, (c x : ℝ) * ω x
  let sgnc : (T → ℕ) → ℂ := fun c => ∏ x : T, sgn x ^ c x
  have hcnt_sum : ∀ f : Fin (m + 1) → T, ∑ x : T, cnt f x = m + 1 := by
    intro f
    have h1 := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [cnt] using h1.symm
  have hΩ_inj : ∀ c1 ∈ C, ∀ c2 ∈ C, Ω c1 = Ω c2 → c1 = c2 := by
    intro c1 hc1 c2 hc2 hΩ
    rcases Finset.mem_image.mp hc1 with ⟨f1, _, rfl⟩
    rcases Finset.mem_image.mp hc2 with ⟨f2, _, rfl⟩
    have hsum1 : ∑ x : T, cnt f1 x = m + 1 := hcnt_sum f1
    have hsum2 : ∑ x : T, cnt f2 x = m + 1 := hcnt_sum f2
    let a : ι → ℕ := fun j => if hj : j ∈ S then cnt f1 (some ⟨j, hj⟩) else 0
    let b : ι → ℕ := fun j => if hj : j ∈ S then cnt f2 (some ⟨j, hj⟩) else 0
    have hΩ_eq : ∑ j ∈ S, (a j : ℝ) * lam j = ∑ j ∈ S, (b j : ℝ) * lam j := by
      have h1 : Ω (cnt f1) = 2 * ∑ j ∈ S, (a j : ℝ) * lam j := by
        dsimp only [Ω, T]
        rw [Fintype.sum_option]
        simp only [ω, mul_zero, zero_add]
        rw [Finset.mul_sum, ← Finset.sum_coe_sort S (fun j => 2 * ((a j : ℝ) * lam j))]
        apply Finset.sum_congr rfl
        intro x _
        simp only [a, x.2, dif_pos]; ring
      have h2 : Ω (cnt f2) = 2 * ∑ j ∈ S, (b j : ℝ) * lam j := by
        dsimp only [Ω, T]
        rw [Fintype.sum_option]
        simp only [ω, mul_zero, zero_add]
        rw [Finset.mul_sum, ← Finset.sum_coe_sort S (fun j => 2 * ((b j : ℝ) * lam j))]
        apply Finset.sum_congr rfl
        intro x _
        simp only [b, x.2, dif_pos]; ring
      linarith
    have hab := hind a b hΩ_eq
    have hsome : ∀ x : {j // j ∈ S}, cnt f1 (some x) = cnt f2 (some x) := by
      intro x
      have := hab x.1 x.2
      simpa [a, b, x.2] using this
    have hnone : cnt f1 none = cnt f2 none := by
      rw [Fintype.sum_option] at hsum1 hsum2
      have hs : ∑ x : {j // j ∈ S}, cnt f1 (some x) = ∑ x : {j // j ∈ S}, cnt f2 (some x) :=
        Finset.sum_congr rfl (fun x _ => hsome x)
      omega
    funext x
    cases x with
    | none => exact hnone
    | some j => exact hsome j
  have hP_pow : ∀ τ : ℝ, P τ ^ (m + 1) =
      ∑ c ∈ C, (sgnc c * (N c : ℂ)) * Complex.exp (Complex.I * ((τ * Ω c : ℝ) : ℂ)) := by
    intro τ
    have hprod : P τ ^ (m + 1) =
        ∑ f : Fin (m + 1) → T, ∏ k : Fin (m + 1), sgn (f k) * Complex.exp (Complex.I * ((τ * ω (f k) : ℝ) : ℂ)) := by
      calc P τ ^ (m + 1) = ∏ _k : Fin (m + 1), ∑ x : T, sgn x * Complex.exp (Complex.I * ((τ * ω x : ℝ) : ℂ)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ∑ f : Fin (m + 1) → T, ∏ k : Fin (m + 1), sgn (f k) * Complex.exp (Complex.I * ((τ * ω (f k) : ℝ) : ℂ)) := by
            simpa using (Fintype.prod_sum (fun (_ : Fin (m + 1)) (x : T) =>
              sgn x * Complex.exp (Complex.I * ((τ * ω x : ℝ) : ℂ))))
    rw [hprod, ← Finset.sum_fiberwise_of_maps_to (g := cnt) (t := C) (fun f _ => Finset.mem_image_of_mem cnt (Finset.mem_univ f))]
    apply Finset.sum_congr rfl
    intro c _
    have hconst : ∀ f ∈ Finset.univ.filter (fun f : Fin (m + 1) → T => cnt f = c),
        ∏ k : Fin (m + 1), sgn (f k) * Complex.exp (Complex.I * ((τ * ω (f k) : ℝ) : ℂ)) =
        sgnc c * Complex.exp (Complex.I * ((τ * Ω c : ℝ) : ℂ)) := by
      intro f hf
      have hfc : cnt f = c := (Finset.mem_filter.mp hf).2
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
      congr 1
      · rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        apply Finset.prod_congr rfl
        intro x _
        rw [Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2]),
            Finset.prod_const, ← hfc]
      · congr 1
        rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        simp only [Ω, Complex.ofReal_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2]),
            Finset.sum_const, nsmul_eq_mul, ← hfc]
        push_cast; ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    simp only [N]; ring
  have hsgnc_sq : ∀ c : T → ℕ, sgnc c * star (sgnc c) = 1 := by
    intro c
    simp only [sgnc, star_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro x _
    rw [star_pow, ← mul_pow]
    cases x <;> simp [sgn]
  have hnorm_sq : ∀ τ : ℝ, ((‖P τ‖ ^ (2 * (m + 1)) : ℝ) : ℂ) =
      ∑ c1 ∈ C, ∑ c2 ∈ C,
        (sgnc c1 * star (sgnc c2) * (N c1 : ℂ) * (N c2 : ℂ)) *
          Complex.exp (Complex.I * ((τ * (Ω c1 - Ω c2) : ℝ) : ℂ)) := by
    intro τ
    have h1 : ((‖P τ‖ ^ (2 * (m + 1)) : ℝ) : ℂ) = P τ ^ (m + 1) * star (P τ ^ (m + 1)) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow]
      push_cast; ring
    rw [h1, hP_pow τ, star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c1 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c2 _
    have hstar_exp : star (Complex.exp (Complex.I * ((τ * Ω c2 : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((-(τ * Ω c2) : ℝ) : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1; simp [Complex.conj_ofReal]
    have hstar_N : star (N c2 : ℂ) = (N c2 : ℂ) := by
      rw [Complex.star_def, Complex.conj_natCast]
    rw [star_mul, star_mul, hstar_exp, hstar_N]
    calc sgnc c1 * ↑(N c1) * Complex.exp (Complex.I * ↑(τ * Ω c1)) *
          (Complex.exp (Complex.I * ↑(-(τ * Ω c2))) * (↑(N c2) * star (sgnc c2)))
        = sgnc c1 * star (sgnc c2) * ↑(N c1) * ↑(N c2) *
          (Complex.exp (Complex.I * ↑(τ * Ω c1)) * Complex.exp (Complex.I * ↑(-(τ * Ω c2)))) := by ring
      _ = sgnc c1 * star (sgnc c2) * ↑(N c1) * ↑(N c2) *
          Complex.exp (Complex.I * ↑(τ * (Ω c1 - Ω c2))) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  let L : ℝ := ∑ c ∈ C, (N c : ℝ) ^ 2
  have havg_tend : Tendsto (fun R : ℝ =>
      (2 * R)⁻¹ * ∫ τ in (-R)..R, ‖P τ‖ ^ (2 * (m + 1))) atTop (nhds L) := by
    have havg_C : Tendsto (fun R : ℝ =>
        (((2 * R : ℝ) : ℂ)⁻¹) * ∫ τ in (-R)..R, ((‖P τ‖ ^ (2 * (m + 1)) : ℝ) : ℂ))
        atTop (nhds (L : ℂ)) := by
      have hterm_tend : ∀ c1 ∈ C, ∀ c2 ∈ C,
          Tendsto (fun R : ℝ =>
            (((2 * R : ℝ) : ℂ)⁻¹) * ∫ τ in (-R)..R,
              (sgnc c1 * star (sgnc c2) * (N c1 : ℂ) * (N c2 : ℂ)) *
                Complex.exp (Complex.I * ((τ * (Ω c1 - Ω c2) : ℝ) : ℂ)))
            atTop (nhds (if c1 = c2 then ((N c1 : ℂ) ^ 2) else 0)) := by
        intro c1 hc1 c2 hc2
        have hpull : ∀ R : ℝ,
            (((2 * R : ℝ) : ℂ)⁻¹) * ∫ τ in (-R)..R,
              (sgnc c1 * star (sgnc c2) * (N c1 : ℂ) * (N c2 : ℂ)) *
                Complex.exp (Complex.I * ((τ * (Ω c1 - Ω c2) : ℝ) : ℂ)) =
            (sgnc c1 * star (sgnc c2) * (N c1 : ℂ) * (N c2 : ℂ)) *
              ((((2 * R : ℝ) : ℂ)⁻¹) * ∫ τ in (-R)..R,
                Complex.exp (Complex.I * ((τ * (Ω c1 - Ω c2) : ℝ) : ℂ))) := by
          intro R; rw [intervalIntegral.integral_const_mul]; ring
        simp_rw [hpull]
        by_cases h12 : c1 = c2
        · subst h12
          simp only [ite_true, sub_self, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
            intervalIntegral.integral_const, Complex.real_smul, mul_one]
          have hev : ∀ᶠ R : ℝ in atTop,
              (N c1 : ℂ) ^ 2 =
                sgnc c1 * star (sgnc c1) * (N c1 : ℂ) * (N c1 : ℂ) *
                  (((2 * R : ℝ) : ℂ)⁻¹ * ((R - -R : ℝ) : ℂ)) := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
            have hne : ((2 * R : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
            have h2R : ((R - -R : ℝ) : ℂ) = ((2 * R : ℝ) : ℂ) := by push_cast; ring
            rw [h2R, inv_mul_cancel₀ hne, mul_one, hsgnc_sq c1, one_mul, sq]
          exact tendsto_const_nhds.congr' hev
        · simp only [h12, ite_false]
          have hα : Ω c1 - Ω c2 ≠ 0 := sub_ne_zero.mpr (fun h => h12 (hΩ_inj c1 hc1 c2 hc2 h))
          simpa using (dec9_exp_avg_tendsto_zero (Ω c1 - Ω c2) hα).const_mul
            (sgnc c1 * star (sgnc c2) * (N c1 : ℂ) * (N c2 : ℂ))
      have hsum_tend : Tendsto (fun R : ℝ =>
          ∑ c1 ∈ C, ∑ c2 ∈ C, (((2 * R : ℝ) : ℂ)⁻¹) * ∫ τ in (-R)..R,
            (sgnc c1 * star (sgnc c2) * (N c1 : ℂ) * (N c2 : ℂ)) *
              Complex.exp (Complex.I * ((τ * (Ω c1 - Ω c2) : ℝ) : ℂ)))
          atTop (nhds (∑ c1 ∈ C, ∑ c2 ∈ C, if c1 = c2 then ((N c1 : ℂ) ^ 2) else 0)) :=
        tendsto_finsetSum C (fun c1 hc1 => tendsto_finsetSum C (fun c2 hc2 => hterm_tend c1 hc1 c2 hc2))
      have hL_eq : ∑ c1 ∈ C, ∑ c2 ∈ C, (if c1 = c2 then ((N c1 : ℂ) ^ 2) else 0) = (L : ℂ) := by
        simp only [L, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast]
        apply Finset.sum_congr rfl
        intro c1 hc1
        simp [hc1]
      rw [hL_eq] at hsum_tend
      refine hsum_tend.congr (fun R => ?_)
      simp_rw [hnorm_sq]
      rw [intervalIntegral.integral_finset_sum, Finset.mul_sum]
      · apply Finset.sum_congr rfl
        intro c1 _
        rw [intervalIntegral.integral_finset_sum, Finset.mul_sum]
        intro c2 _
        exact ((continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))))).intervalIntegrable _ _
      · intro c1 _
        exact (continuous_finsetSum C (fun c2 _ =>
          continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))))).intervalIntegrable _ _
    have hre := (Complex.continuous_re.tendsto (L : ℂ)).comp havg_C
    simp only [Complex.ofReal_re] at hre
    refine hre.congr (fun R => ?_)
    dsimp only [Function.comp_def]
    rw [intervalIntegral.integral_ofReal]
    have : (((2 * R : ℝ) : ℂ)⁻¹) * ((∫ τ in (-R)..R, ‖P τ‖ ^ (2 * (m + 1)) : ℝ) : ℂ) =
        (((2 * R)⁻¹ * ∫ τ in (-R)..R, ‖P τ‖ ^ (2 * (m + 1)) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  have hsumN : ∑ c ∈ C, (N c : ℝ) = ((S.card : ℝ) + 1) ^ (m + 1) := by
    have hnat : ∑ c ∈ C, N c = (Fintype.card T) ^ (m + 1) := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := cnt) (s := Finset.univ) (t := C)
        (fun f _ => Finset.mem_image_of_mem cnt (Finset.mem_univ f))
      simpa [N, Fintype.card_fun, Fintype.card_fin] using h1.symm
    have hcast : (∑ c ∈ C, (N c : ℝ)) = ((Fintype.card T : ℝ)) ^ (m + 1) := by exact_mod_cast hnat
    rw [hcast, hTcard]; push_cast; rfl
  have hCcard : C.card ≤ (m + 2) ^ (S.card + 1) := by
    have hinj : ∀ c ∈ C, ∀ x : T, c x < m + 2 := by
      intro c hc x
      rcases Finset.mem_image.mp hc with ⟨f, _, rfl⟩
      have h1 : cnt f x ≤ ∑ y : T, cnt f y :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
      rw [hcnt_sum f] at h1
      omega
    let emb : {c // c ∈ C} → (T → Fin (m + 2)) :=
      fun c x => ⟨c.1 x, hinj c.1 c.2 x⟩
    have hemb_inj : Function.Injective emb := by
      intro a b hab
      apply Subtype.ext
      funext x
      have := congrFun hab x
      exact congrArg Fin.val this
    have hle := Fintype.card_le_of_injective emb hemb_inj
    simpa [Fintype.card_coe, Fintype.card_fun, hTcard] using hle
  have hCpos : (0 : ℝ) < (C.card : ℝ) := by
    have hne : C.Nonempty := by
      refine ⟨cnt (fun _ => none), Finset.mem_image_of_mem cnt (Finset.mem_univ _)⟩
    exact_mod_cast Finset.card_pos.mpr hne
  have hL_lb : ((S.card : ℝ) + 1) ^ (2 * (m + 1)) / ((m : ℝ) + 2) ^ (S.card + 1) ≤ L := by
    have hcs : (∑ c ∈ C, (N c : ℝ)) ^ 2 ≤ (C.card : ℝ) * ∑ c ∈ C, (N c : ℝ) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq C (fun _ => (1 : ℝ)) (fun c => (N c : ℝ))
      simpa using h
    rw [hsumN, ← pow_mul, mul_comm (m + 1) 2] at hcs
    have hCcard_r : (C.card : ℝ) ≤ ((m : ℝ) + 2) ^ (S.card + 1) := by exact_mod_cast hCcard
    have h1 : ((S.card : ℝ) + 1) ^ (2 * (m + 1)) / (C.card : ℝ) ≤ L := by
      rw [div_le_iff₀ hCpos]; linarith
    calc ((S.card : ℝ) + 1) ^ (2 * (m + 1)) / ((m : ℝ) + 2) ^ (S.card + 1)
        ≤ ((S.card : ℝ) + 1) ^ (2 * (m + 1)) / (C.card : ℝ) := by gcongr
      _ ≤ L := h1
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_lb
  have hev_avg : ∀ᶠ R : ℝ in atTop,
      (1 / 2 : ℝ) * L < (2 * R)⁻¹ * ∫ τ in (-R)..R, ‖P τ‖ ^ (2 * (m + 1)) :=
    havg_tend.eventually (Ioi_mem_nhds (by linarith))
  rcases (hev_avg.and (eventually_gt_atTop (0 : ℝ))).exists with ⟨R, hRavg, hRpos⟩
  have hex_tau : ∃ τ ∈ Set.Icc (-R) R, (1 / 2 : ℝ) * L ≤ ‖P τ‖ ^ (2 * (m + 1)) := by
    by_contra hno
    push Not at hno
    have hcont : Continuous (fun τ : ℝ => ‖P τ‖ ^ (2 * (m + 1))) :=
      (continuous_finsetSum Finset.univ (fun x _ =>
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))))).norm.pow _
    have hint : ∫ τ in (-R)..R, ‖P τ‖ ^ (2 * (m + 1)) ≤ ∫ _τ in (-R)..R, (1 / 2 : ℝ) * L :=
      intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
        intervalIntegrable_const (fun τ hτ => le_of_lt (hno τ hτ))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    have h2R : R - -R = 2 * R := by ring
    rw [h2R] at hint
    have hmul : (2 * R)⁻¹ * ∫ τ in (-R)..R, ‖P τ‖ ^ (2 * (m + 1)) ≤ (1 / 2 : ℝ) * L := by
      calc (2 * R)⁻¹ * ∫ τ in (-R)..R, ‖P τ‖ ^ (2 * (m + 1))
          ≤ (2 * R)⁻¹ * ((2 * R) * ((1 / 2 : ℝ) * L)) := by gcongr
        _ = (1 / 2 : ℝ) * L := by field_simp
    linarith
  rcases hex_tau with ⟨τ, _, hτ⟩
  refine ⟨τ, ?_⟩
  rw [← hP_eq τ]
  have hpow_lb : ((S.card : ℝ) + 1) ^ (2 * (m + 1)) / (2 * ((m : ℝ) + 2) ^ (S.card + 1)) ≤
      ‖P τ‖ ^ (2 * (m + 1)) := by
    calc ((S.card : ℝ) + 1) ^ (2 * (m + 1)) / (2 * ((m : ℝ) + 2) ^ (S.card + 1))
        = (1 / 2 : ℝ) * (((S.card : ℝ) + 1) ^ (2 * (m + 1)) / ((m : ℝ) + 2) ^ (S.card + 1)) := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      _ ≤ (1 / 2 : ℝ) * L := by gcongr
      _ ≤ ‖P τ‖ ^ (2 * (m + 1)) := hτ
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hS1_pos : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
  have hden_pos : (0 : ℝ) < 2 * ((m : ℝ) + 2) ^ (S.card + 1) := by positivity
  have hexp_pos : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by positivity
  have hrpow := Real.rpow_le_rpow (div_nonneg (pow_nonneg (le_of_lt hS1_pos) _) (le_of_lt hden_pos)) hpow_lb (le_of_lt hexp_pos)
  have h1 : ((2 * (m + 1) : ℕ) : ℝ) * (1 / (2 * ((m : ℝ) + 1))) = 1 := by
    have hne : (2 : ℝ) * ((m : ℝ) + 1) ≠ 0 := by linarith
    push_cast; field_simp
  have hrhs : (‖P τ‖ ^ (2 * (m + 1))) ^ (1 / (2 * ((m : ℝ) + 1))) = ‖P τ‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), h1, Real.rpow_one]
  have hlhs : (((S.card : ℝ) + 1) ^ (2 * (m + 1)) / (2 * ((m : ℝ) + 2) ^ (S.card + 1))) ^
      (1 / (2 * ((m : ℝ) + 1))) =
      ((S.card : ℝ) + 1) * (2 * ((m : ℝ) + 2) ^ (S.card + 1)) ^ (-(1 / (2 * ((m : ℝ) + 1)))) := by
    rw [Real.div_rpow (pow_nonneg (le_of_lt hS1_pos) _) (le_of_lt hden_pos), ← Real.rpow_natCast,
        ← Real.rpow_mul (le_of_lt hS1_pos), h1, Real.rpow_one, div_eq_mul_inv,
        Real.rpow_neg (le_of_lt hden_pos)]
  rw [hrhs, hlhs] at hrpow
  exact hrpow

private lemma dec9_bohr_kronecker {ι : Type*} [DecidableEq ι] (S : Finset ι) (lam : ι → ℝ)
    (hind : ∀ a b : ι → ℕ, (∑ j ∈ S, (a j : ℝ) * lam j = ∑ j ∈ S, (b j : ℝ) * lam j) →
      ∀ j ∈ S, a j = b j) :
    ∃ τ : ℕ → ℝ, ∀ j ∈ S,
      Tendsto (fun m => Complex.exp (Complex.I * ((2 * τ m * lam j : ℝ) : ℂ))) atTop (nhds (-1)) := by
  let P : ℝ → ℂ := fun τ => 1 - ∑ j ∈ S, Complex.exp (Complex.I * ((2 * τ * lam j : ℝ) : ℂ))
  have hP_norm_le : ∀ τ : ℝ, ‖P τ‖ ≤ (S.card : ℝ) + 1 := by
    intro τ
    calc ‖1 - ∑ j ∈ S, Complex.exp (Complex.I * ((2 * τ * lam j : ℝ) : ℂ))‖
        ≤ ‖(1 : ℂ)‖ + ‖∑ j ∈ S, Complex.exp (Complex.I * ((2 * τ * lam j : ℝ) : ℂ))‖ := norm_sub_le _ _
      _ = 1 + ‖∑ j ∈ S, Complex.exp (Complex.I * ((2 * τ * lam j : ℝ) : ℂ))‖ := by rw [norm_one]
      _ ≤ 1 + ∑ j ∈ S, ‖Complex.exp (Complex.I * ((2 * τ * lam j : ℝ) : ℂ))‖ := by
          gcongr; exact norm_sum_le _ _
      _ = (S.card : ℝ) + 1 := by
          have h1 : ∀ j ∈ S, ‖Complex.exp (Complex.I * ((2 * τ * lam j : ℝ) : ℂ))‖ = 1 := by
            intro j _; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
  choose τ hτ using dec9_bohr_exists_tau S lam hind
  refine ⟨τ, ?_⟩
  have hP_tend : Tendsto (fun m => ‖P (τ m)‖) atTop (nhds ((S.card : ℝ) + 1)) := by
    have hlb : Tendsto (fun m : ℕ =>
        ((S.card : ℝ) + 1) * (2 * ((m : ℝ) + 2) ^ (S.card + 1)) ^ (-(1 / (2 * ((m : ℝ) + 1)))))
        atTop (nhds ((S.card : ℝ) + 1)) := by
      have h := (dec9_rpow_root_tendsto_one S.card).const_mul ((S.card : ℝ) + 1)
      rwa [mul_one] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlb tendsto_const_nhds hτ (fun m => hP_norm_le (τ m))
  intro j0 hj0
  have hsub_tend : Tendsto (fun m =>
      ‖1 - Complex.exp (Complex.I * ((2 * τ m * lam j0 : ℝ) : ℂ))‖) atTop (nhds 2) := by
    have hlb : ∀ m, ‖P (τ m)‖ - ((S.card : ℝ) - 1) ≤
        ‖1 - Complex.exp (Complex.I * ((2 * τ m * lam j0 : ℝ) : ℂ))‖ := by
      intro m
      have hsplit : P (τ m) = (1 - Complex.exp (Complex.I * ((2 * τ m * lam j0 : ℝ) : ℂ))) -
          ∑ j ∈ S.erase j0, Complex.exp (Complex.I * ((2 * τ m * lam j : ℝ) : ℂ)) := by
        simp only [P]; rw [← Finset.add_sum_erase S _ hj0]; ring
      have htri : ‖P (τ m)‖ ≤
          ‖1 - Complex.exp (Complex.I * ((2 * τ m * lam j0 : ℝ) : ℂ))‖ + ((S.card : ℝ) - 1) := by
        rw [hsplit]
        calc ‖(1 - Complex.exp (Complex.I * ((2 * τ m * lam j0 : ℝ) : ℂ))) -
                ∑ j ∈ S.erase j0, Complex.exp (Complex.I * ((2 * τ m * lam j : ℝ) : ℂ))‖
            ≤ ‖1 - Complex.exp (Complex.I * ((2 * τ m * lam j0 : ℝ) : ℂ))‖ +
                ‖∑ j ∈ S.erase j0, Complex.exp (Complex.I * ((2 * τ m * lam j : ℝ) : ℂ))‖ := norm_sub_le _ _
          _ ≤ ‖1 - Complex.exp (Complex.I * ((2 * τ m * lam j0 : ℝ) : ℂ))‖ +
                ∑ j ∈ S.erase j0, ‖Complex.exp (Complex.I * ((2 * τ m * lam j : ℝ) : ℂ))‖ := by
              gcongr; exact norm_sum_le _ _
          _ = ‖1 - Complex.exp (Complex.I * ((2 * τ m * lam j0 : ℝ) : ℂ))‖ + ((S.card : ℝ) - 1) := by
              have h1 : ∀ j ∈ S.erase j0, ‖Complex.exp (Complex.I * ((2 * τ m * lam j : ℝ) : ℂ))‖ = 1 := by
                intro j _; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
              rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
                  Finset.card_erase_of_mem hj0, Nat.cast_sub (Finset.one_le_card.mpr ⟨j0, hj0⟩), Nat.cast_one]
      linarith
    have hub : ∀ m, ‖1 - Complex.exp (Complex.I * ((2 * τ m * lam j0 : ℝ) : ℂ))‖ ≤ 2 := by
      intro m
      have h1 : ‖Complex.exp (Complex.I * ((2 * τ m * lam j0 : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      calc _ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (Complex.I * ((2 * τ m * lam j0 : ℝ) : ℂ))‖ := norm_sub_le _ _
        _ = 2 := by rw [h1, norm_one]; norm_num
    have htend_lb : Tendsto (fun m => ‖P (τ m)‖ - ((S.card : ℝ) - 1)) atTop (nhds 2) := by
      have h := hP_tend.sub (tendsto_const_nhds (x := (S.card : ℝ) - 1))
      simpa [show ((S.card : ℝ) + 1) - ((S.card : ℝ) - 1) = 2 by ring] using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le htend_lb tendsto_const_nhds hlb hub
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_tend : Tendsto (fun m =>
      ‖Complex.exp (Complex.I * ((2 * τ m * lam j0 : ℝ) : ℂ)) - (-1)‖ ^ 2) atTop (nhds 0) := by
    have hpar : ∀ m,
        ‖Complex.exp (Complex.I * ((2 * τ m * lam j0 : ℝ) : ℂ)) - (-1)‖ ^ 2 =
        4 - ‖1 - Complex.exp (Complex.I * ((2 * τ m * lam j0 : ℝ) : ℂ))‖ ^ 2 := by
      intro m
      set w : ℂ := Complex.exp (Complex.I * ((2 * τ m * lam j0 : ℝ) : ℂ))
      have hw1 : ‖w‖ = 1 := by simp only [w]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = Complex.normSq z := fun z => Complex.sq_norm z
      rw [sub_neg_eq_add, hsq, hsq]
      have hns1 : Complex.normSq w = 1 := by rw [← Complex.sq_norm, hw1]; norm_num
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im] at hns1 ⊢
      nlinarith
    simp_rw [hpar]
    have h4 := (tendsto_const_nhds (x := (4 : ℝ))).sub (hsub_tend.pow 2)
    simpa [show (4 : ℝ) - 2 ^ 2 = 0 by norm_num] using h4
  have hsqrt := hsq_tend.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

private lemma dec9_sufficiency (t r : ℕ) (ht : 2 ≤ t) (hr : r.Prime) (hodd : Odd r)
    (u : Fin (2 ^ t * r - 1)) (hdiv : 2 ^ t ∣ u.val + 1) :
    letI := Matrix.instL2OpNormedRing (n := Fin 2 × Fin (2 ^ t * r - 1)) (𝕜 := ℂ)
    letI := Matrix.instL2OpNormedAlgebra (n := Fin 2 × Fin (2 ^ t * r - 1)) (𝕜 := ℂ)
    ∃ τ : ℕ → ℝ, Tendsto
      (fun k => ‖NormedSpace.exp ((-τ k) • ((-Complex.I) • dec9A (2 ^ t * r - 1))) (0, u) (1, u)‖)
      atTop (nhds (1 : ℝ)) := by
  letI := Matrix.instL2OpNormedRing (n := Fin 2 × Fin (2 ^ t * r - 1)) (𝕜 := ℂ)
  letI := Matrix.instL2OpNormedAlgebra (n := Fin 2 × Fin (2 ^ t * r - 1)) (𝕜 := ℂ)
  let n : ℕ := 2 ^ t * r - 1
  let N : ℕ := 2 ^ t * r
  have hr2 : 2 ≤ r := hr.two_le
  have hNpos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hNn : n + 1 = N := Nat.sub_add_cancel hNpos
  have hind : ∀ a b : Fin n → ℕ,
      (∑ j ∈ dec9S t r, (a j : ℝ) * dec9Lam n j = ∑ j ∈ dec9S t r, (b j : ℝ) * dec9Lam n j) →
      ∀ j ∈ dec9S t r, a j = b j := by
    intro a b hab j hj
    let c : Fin n → ℤ := fun i => (a i : ℤ) - (b i : ℤ)
    have hsum0 : ∑ i ∈ dec9S t r, (c i : ℝ) * dec9Lam n i = 0 := by
      have : ∀ i ∈ dec9S t r, (c i : ℝ) * dec9Lam n i =
          (a i : ℝ) * dec9Lam n i - (b i : ℝ) * dec9Lam n i := by
        intro i _; simp only [c]; push_cast; ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, hab, sub_self]
    have hc0 := dec9_lam_lin_indep t r ht hr hodd c hsum0 j hj
    simp only [c] at hc0
    omega
  rcases dec9_bohr_kronecker (dec9S t r) (dec9Lam n) hind with ⟨τ, hτ⟩
  refine ⟨τ, ?_⟩
  simp_rw [dec9_exp_entry]
  have hterm : ∀ j : Fin n,
      Tendsto (fun k => ((dec9Q n u j ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ)))
        atTop (nhds (-((dec9Q n u j ^ 2 : ℝ) : ℂ))) := by
    intro j
    by_cases hrdvd : r ∣ j.val + 1
    · have hQ0 : dec9Q n u j = 0 := by
        rcases hdiv with ⟨s, hs⟩
        rcases hrdvd with ⟨k, hk⟩
        simp only [dec9Q]
        have harg : ((u.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) =
            ((s * k : ℕ) : ℝ) * Real.pi := by
          have hNcast : (n : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hNn
          have hNval : (N : ℝ) = (2 : ℝ) ^ t * (r : ℝ) := by simp [N]
          have hNne : (N : ℝ) ≠ 0 := by positivity
          have hu1 : (u.val : ℝ) + 1 = (2 : ℝ) ^ t * (s : ℝ) := by exact_mod_cast hs
          have hj1 : (j.val : ℝ) + 1 = (r : ℝ) * (k : ℝ) := by exact_mod_cast hk
          rw [hNcast, hu1, hj1, hNval]
          push_cast; field_simp
        rw [harg, Real.sin_nat_mul_pi, mul_zero]
      simp [hQ0]
    · by_cases hlt : j.val + 1 < 2 ^ (t - 1) * r
      · have hjS : j ∈ dec9S t r := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt, hrdvd⟩
        have hm := (hτ j hjS).const_mul ((dec9Q n u j ^ 2 : ℝ) : ℂ)
        rwa [mul_neg_one] at hm
      · have hNhalf : 2 * (2 ^ (t - 1) * r) = N := by
          have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
            ring
          simp only [N, hpow]; ring
        have hne_half : j.val + 1 ≠ 2 ^ (t - 1) * r := by
          intro heq
          exact hrdvd ⟨2 ^ (t - 1), by linarith⟩
        let j' : Fin n := ⟨n - 1 - j.val, by omega⟩
        have hj'val : j'.val + 1 = N - (j.val + 1) := by
          dsimp only [j']; omega
        have hj'S : j' ∈ dec9S t r := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ j', ?_, ?_⟩
          · omega
          · intro hdvd
            apply hrdvd
            have h1 : r ∣ N := dvd_mul_left r (2 ^ t)
            have h2 : j.val + 1 + (j'.val + 1) = N := by omega
            exact (Nat.dvd_add_left hdvd).mp (h2.symm ▸ h1)
        have hlam_neg : dec9Lam n j = -dec9Lam n j' := by
          simp only [dec9Lam]
          have hNcast : (n : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hNn
          rw [hNcast]
          have hangle : ((j.val : ℝ) + 1) * Real.pi / (N : ℝ) =
              Real.pi - ((j'.val : ℝ) + 1) * Real.pi / (N : ℝ) := by
            have hNne : (N : ℝ) ≠ 0 := by positivity
            have hsum : ((j.val : ℝ) + 1) + ((j'.val : ℝ) + 1) = (N : ℝ) := by
              have : j.val + 1 + (j'.val + 1) = N := by omega
              exact_mod_cast this
            field_simp; linarith
          rw [hangle, Real.cos_pi_sub]; ring
        have hexp_inv : ∀ k, Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ)) =
            (Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j' : ℝ) : ℂ)))⁻¹ := by
          intro k
          rw [← Complex.exp_neg, hlam_neg]
          congr 1; push_cast; ring
        simp_rw [hexp_inv]
        have hinv : Tendsto (fun k => (Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j' : ℝ) : ℂ)))⁻¹)
            atTop (nhds (-1)) := by
          simpa using (hτ j' hj'S).inv₀ (by norm_num : (-1 : ℂ) ≠ 0)
        have hm := hinv.const_mul ((dec9Q n u j ^ 2 : ℝ) : ℂ)
        rwa [mul_neg_one] at hm
  have hsum_tend := tendsto_finsetSum Finset.univ (fun j _ => hterm j)
  have hsumw : ∑ j : Fin n, -((dec9Q n u j ^ 2 : ℝ) : ℂ) = -1 := by
    rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum]
    have h := dec9Q_mul n u u
    simp only [ite_true] at h
    have hsq : ∑ j : Fin n, dec9Q n u j ^ 2 = 1 := by simpa [sq] using h
    rw [hsq, Complex.ofReal_one]
  rw [hsumw] at hsum_tend
  have hmain : Tendsto (fun k => ((1 / 2 : ℝ) : ℂ) *
      ((∑ j : Fin n, ((dec9Q n u j ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * τ k * dec9Lam n j : ℝ) : ℂ))) - 1))
      atTop (nhds (-1)) := by
    have h := (hsum_tend.sub (tendsto_const_nhds (x := (1 : ℂ)))).const_mul ((1 / 2 : ℝ) : ℂ)
    have hval : ((1 / 2 : ℝ) : ℂ) * (-1 - 1) = -1 := by push_cast; ring
    rwa [hval] at h
  have hnorm := hmain.norm
  simpa using hnorm

theorem wishpool_solution : wishpool_target_prop := by
  intro t r ht hr hodd n u hdiv
  constructor
  · intro hpgst
    by_contra hndiv
    exact dec9_necessity t r ht hr hodd u hdiv hndiv hpgst
  · intro hdiv2
    exact dec9_sufficiency t r ht hr hodd u hdiv2
