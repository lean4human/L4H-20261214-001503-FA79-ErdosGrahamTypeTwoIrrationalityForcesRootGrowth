import DyadicBlocks
import DenominatorGap

open Filter Topology
open scoped BigOperators

/-- Store the current exponent and the number of earlier terms. Twice the prefix budget
plus the index allowance makes the next block mass smaller than a reciprocal power of two. -/
private def scheduleState : ℕ → ℕ × ℕ
  | 0 => (8, 0)
  | k + 1 =>
    let current := scheduleState k
    let nextPrefix := current.2 + (current.1 + 1)
    (2 * ((current.1 + 2) * nextPrefix + k + 8), nextPrefix)

private def scheduleExp (k : ℕ) : ℕ := (scheduleState k).1

private theorem schedule_prefix (k : ℕ) :
    (scheduleState k).2 = dyadicPrefix scheduleExp k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (scheduleState k).2 + ((scheduleState k).1 + 1) =
      dyadicPrefix scheduleExp k + (scheduleExp k + 1)
    rw [ih]
    rfl

/-- This exponent bounds the product of doubled denominators through the current block. -/
private def scheduleBudget (k : ℕ) : ℕ :=
  (scheduleExp k + 2) * dyadicPrefix scheduleExp (k + 1)

private theorem schedule_exp_succ (k : ℕ) :
    scheduleExp (k + 1) = 2 * (scheduleBudget k + k + 8) := by
  unfold scheduleBudget
  rw [← schedule_prefix (k + 1)]
  rfl

private theorem schedule_exp_strictMono : StrictMono scheduleExp := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [schedule_exp_succ]
  have hN : 1 ≤ dyadicPrefix scheduleExp (k + 1) :=
    (by omega : 1 ≤ k + 1).trans (index_le_dyadicPrefix _ _)
  have hscale : scheduleExp k + 2 ≤ scheduleBudget k := by
    exact Nat.le_mul_of_pos_right _ (by omega)
  omega

private theorem schedule_budget_mono : Monotone scheduleBudget := by
  intro i j hij
  apply Nat.mul_le_mul
  · exact Nat.add_le_add_right (schedule_exp_strictMono.monotone hij) 2
  · exact (dyadicPrefix_strictMono scheduleExp).monotone (Nat.add_le_add_right hij 1)

private theorem two_mul_add_one_le_pow (d : ℕ) (hd : 3 ≤ d) : 2 * d + 1 ≤ 2 ^ d := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction c with
  | zero => decide
  | succ c ih =>
    rw [← Nat.add_assoc 3 c 1, pow_succ]
    omega

private theorem schedule_mass (k : ℕ) :
    ((scheduleExp (k + 1) : ℝ) + 1) / (2 : ℝ) ^ scheduleExp (k + 1) ≤
      1 / (2 : ℝ) ^ (scheduleBudget k + k + 8) := by
  let d := scheduleBudget k + k + 8
  have hd : 3 ≤ d := by dsimp [d]; omega
  have hsmall : (2 * d : ℝ) + 1 ≤ (2 : ℝ) ^ d := by
    exact_mod_cast two_mul_add_one_le_pow d hd
  change ((scheduleExp (k + 1) : ℝ) + 1) / (2 : ℝ) ^ scheduleExp (k + 1) ≤
    1 / (2 : ℝ) ^ d
  rw [schedule_exp_succ]
  change (((2 * d : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (2 * d) ≤ _
  rw [Nat.cast_mul, Nat.cast_ofNat, two_mul d, pow_add (2 : ℝ) d d]
  calc
    _ ≤ (2 : ℝ) ^ d / ((2 : ℝ) ^ d * (2 : ℝ) ^ d) :=
      div_le_div_of_nonneg_right hsmall (by positivity)
    _ = _ := by field_simp

private theorem schedule_tail (k : ℕ) :
    Summable (fun i => (1 : ℝ) / dyadicSequence scheduleExp (i + dyadicPrefix scheduleExp (k + 1))) ∧
    (∑' i : ℕ, (1 : ℝ) / dyadicSequence scheduleExp (i + dyadicPrefix scheduleExp (k + 1))) ≤
      2 / (2 : ℝ) ^ (scheduleBudget k + k + 8) := by
  let h : ℕ → ℝ := fun j =>
    (1 / (2 : ℝ) ^ (scheduleBudget k + k + 8)) * ((1 / 2 : ℝ) ^ j)
  have hsum : Summable h :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hMass (j : ℕ) :
      ((scheduleExp (k + 1 + j) : ℝ) + 1) / (2 : ℝ) ^ scheduleExp (k + 1 + j) ≤ h j := by
    rw [show k + 1 + j = (k + j) + 1 by omega]
    apply (schedule_mass (k + j)).trans
    have hbudget : scheduleBudget k ≤ scheduleBudget (k + j) :=
      schedule_budget_mono (by omega)
    calc
      _ ≤ 1 / (2 : ℝ) ^ (scheduleBudget k + k + 8 + j) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      _ = _ := by
        change 1 / (2 : ℝ) ^ (scheduleBudget k + k + 8 + j) =
          (1 / (2 : ℝ) ^ (scheduleBudget k + k + 8)) * ((1 / 2 : ℝ) ^ j)
        rw [pow_add (2 : ℝ) (scheduleBudget k + k + 8) j, div_pow, one_pow,
          one_div_mul_one_div]
  obtain ⟨hs, hb⟩ := dyadic_reciprocal_tail_bound scheduleExp (k + 1) h hsum hMass
  refine ⟨hs, hb.trans_eq ?_⟩
  dsimp [h]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)]
  norm_num
  ring

private theorem schedule_product_bound (k : ℕ) :
    (∏ i ∈ Finset.range (dyadicPrefix scheduleExp (k + 1)), (2 * dyadicSequence scheduleExp i : ℝ)) ≤
      (2 : ℝ) ^ scheduleBudget k := by
  calc
    _ ≤ ∏ _i ∈ Finset.range (dyadicPrefix scheduleExp (k + 1)), (2 : ℝ) ^ (scheduleExp k + 2) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hblock : dyadicBlock scheduleExp i ≤ k := by
        by_contra! hk
        have hn : dyadicPrefix scheduleExp (k + 1) ≤ dyadicPrefix scheduleExp (dyadicBlock scheduleExp i) :=
          (dyadicPrefix_strictMono scheduleExp).monotone (by omega)
        exact (not_le_of_gt hi') (hn.trans (dyadicBlock_bounds _ _).1)
      have exp_bound := schedule_exp_strictMono.monotone hblock
      have hpos : (2 : ℕ) ^ (scheduleExp (dyadicBlock scheduleExp i) + 1) ≤ 2 ^ (scheduleExp k + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hv : (dyadicSequence scheduleExp i : ℝ) ≤ (2 : ℝ) ^ (scheduleExp k + 1) := by
        exact_mod_cast (dyadicSequence_bounds scheduleExp i).2.le.trans hpos
      rw [show scheduleExp k + 2 = (scheduleExp k + 1) + 1 by omega, pow_succ]
      exact (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
        (mul_comm _ _)
    _ = _ := by simp [Finset.prod_const, ← pow_mul, scheduleBudget]

theorem dyadic_schedule_small_scaled_tails :
    ∀ (Q : ℕ), 0 < Q → ∀ M : ℕ, ∃ N ≥ M,
      (Q : ℝ) * (∏ i ∈ Finset.range N, (2 * dyadicSequence scheduleExp i : ℝ)) *
        (∑' j : ℕ, (1 : ℝ) / dyadicSequence scheduleExp (j + N)) < 1 := by
  intro Q _ M
  let k := max Q M
  let N := dyadicPrefix scheduleExp (k + 1)
  have hNM : M ≤ N := (le_max_right Q M).trans
    ((Nat.le_succ k).trans (index_le_dyadicPrefix _ _))
  refine ⟨N, hNM, ?_⟩
  have hkQ : Q ≤ k := le_max_left _ _
  have hQpow : (Q : ℝ) < (2 : ℝ) ^ (k + 7) := by
    exact_mod_cast (hkQ.trans_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))))
  calc
    _ ≤ (Q : ℝ) * (2 : ℝ) ^ scheduleBudget k *
        (2 / (2 : ℝ) ^ (scheduleBudget k + k + 8)) := by
      gcongr
      · exact schedule_product_bound k
      · exact (schedule_tail k).2
    _ = (Q : ℝ) / (2 : ℝ) ^ (k + 7) := by
      rw [show scheduleBudget k + k + 8 = scheduleBudget k + (k + 7) + 1 by omega, pow_succ, pow_add]
      field_simp
    _ < 1 := (div_lt_one (by positivity)).2 hQpow

theorem exists_dyadic_irrationality_counterexample :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 0 < a n) ∧
      (∀ b : ℕ → ℕ, (∀ n, 0 < b n) →
        Tendsto (fun n => (b n : ℝ) / (a n : ℝ)) atTop (nhds 1) →
        Summable (fun n => (1 : ℝ) / b n) ∧ Irrational (∑' n, (1 : ℝ) / b n)) ∧
      ¬ Tendsto (fun n => (a n : ℝ) ^ (1 / ((n : ℝ) + 1))) atTop atTop := by
  have hsum : Summable (fun n => (1 : ℝ) / dyadicSequence scheduleExp n) :=
    (summable_nat_add_iff (dyadicPrefix scheduleExp 1)).1 ((schedule_tail 0).1)
  refine ⟨dyadicSequence scheduleExp, dyadicSequence_strictMono _ schedule_exp_strictMono,
    dyadicSequence_positive _, ?_, dyadicSequence_root_not_tendsto _⟩
  exact robust_irrationality_of_scaled_tails _ (dyadicSequence_positive _) hsum
    dyadic_schedule_small_scaled_tails
