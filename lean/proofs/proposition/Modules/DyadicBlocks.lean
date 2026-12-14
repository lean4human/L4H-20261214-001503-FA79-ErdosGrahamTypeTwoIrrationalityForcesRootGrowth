import Mathlib

open Filter Topology
open scoped BigOperators

/-- The number of terms preceding a block whose length is one more than its exponent. -/
def dyadicPrefix (exponents : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => dyadicPrefix exponents k + (exponents k + 1)

theorem dyadicPrefix_strictMono (exponents : ℕ → ℕ) :
    StrictMono (dyadicPrefix exponents) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [dyadicPrefix]
  omega

theorem index_le_dyadicPrefix (exponents : ℕ → ℕ) (k : ℕ) : k ≤ dyadicPrefix exponents k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    change k + 1 ≤ dyadicPrefix exponents k + (exponents k + 1)
    omega

private theorem dyadic_block_exists (exponents : ℕ → ℕ) (n : ℕ) :
    ∃ k, n < dyadicPrefix exponents (k + 1) :=
  ⟨n, (Nat.lt_succ_self _).trans_le (index_le_dyadicPrefix exponents (n + 1))⟩

noncomputable def dyadicBlock (exponents : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (dyadic_block_exists exponents n)

theorem dyadicBlock_bounds (exponents : ℕ → ℕ) (n : ℕ) :
    dyadicPrefix exponents (dyadicBlock exponents n) ≤ n ∧
      n < dyadicPrefix exponents (dyadicBlock exponents n + 1) := by
  classical
  change dyadicPrefix exponents (Nat.find (dyadic_block_exists exponents n)) ≤ n ∧
    n < dyadicPrefix exponents (Nat.find (dyadic_block_exists exponents n) + 1)
  refine ⟨?_, Nat.find_spec (dyadic_block_exists exponents n)⟩
  generalize hk : Nat.find (dyadic_block_exists exponents n) = k
  cases k with
  | zero => simp [dyadicPrefix]
  | succ k =>
    have hklt : k < Nat.find (dyadic_block_exists exponents n) := by omega
    exact le_of_not_gt (Nat.find_min (dyadic_block_exists exponents n) hklt)

theorem dyadicBlock_eq_of_bounds {exponents : ℕ → ℕ} {n k : ℕ}
    (hl : dyadicPrefix exponents k ≤ n) (hu : n < dyadicPrefix exponents (k + 1)) :
    dyadicBlock exponents n = k := by
  let j := dyadicBlock exponents n
  have hj := dyadicBlock_bounds exponents n
  have mono := (dyadicPrefix_strictMono exponents).monotone
  rcases lt_trichotomy j k with h | h | h
  · exact False.elim (Nat.not_lt_of_ge ((mono (Nat.succ_le_of_lt h)).trans hl) hj.2)
  · exact h
  · exact False.elim (Nat.not_lt_of_ge ((mono (Nat.succ_le_of_lt h)).trans hj.1) hu)

noncomputable def dyadicSequence (exponents : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 ^ exponents (dyadicBlock exponents n) +
    (n - dyadicPrefix exponents (dyadicBlock exponents n))

theorem dyadicSequence_positive (exponents : ℕ → ℕ) (n : ℕ) :
    0 < dyadicSequence exponents n := by
  unfold dyadicSequence
  positivity

theorem dyadicSequence_bounds (exponents : ℕ → ℕ) (n : ℕ) :
    2 ^ exponents (dyadicBlock exponents n) ≤ dyadicSequence exponents n ∧
      dyadicSequence exponents n < 2 ^ (exponents (dyadicBlock exponents n) + 1) := by
  let k := dyadicBlock exponents n
  have hb := dyadicBlock_bounds exponents n
  change 2 ^ exponents k ≤ 2 ^ exponents k + (n - dyadicPrefix exponents k) ∧
    2 ^ exponents k + (n - dyadicPrefix exponents k) < 2 ^ (exponents k + 1)
  have hUpper : n < dyadicPrefix exponents k + (exponents k + 1) := hb.2
  have hPow : exponents k < 2 ^ exponents k := Nat.lt_two_pow_self
  rw [pow_succ]
  omega

theorem dyadicSequence_strictMono (exponents : ℕ → ℕ) (hexp : StrictMono exponents) :
    StrictMono (dyadicSequence exponents) := by
  intro i j hij
  let p := dyadicBlock exponents i
  let q := dyadicBlock exponents j
  have hi : dyadicPrefix exponents p ≤ i ∧ i < dyadicPrefix exponents (p + 1) :=
    dyadicBlock_bounds exponents i
  have hj : dyadicPrefix exponents q ≤ j ∧ j < dyadicPrefix exponents (q + 1) :=
    dyadicBlock_bounds exponents j
  have hpq : p ≤ q := by
    by_contra! hpq
    have hstep : q + 1 ≤ p := Nat.succ_le_of_lt hpq
    have hs : dyadicPrefix exponents (q + 1) ≤ dyadicPrefix exponents p :=
      (dyadicPrefix_strictMono exponents).monotone hstep
    omega
  rcases lt_or_eq_of_le hpq with hl | he
  · have hpow : 2 ^ (exponents p + 1) ≤ 2 ^ exponents q :=
      Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (hexp hl))
    exact (dyadicSequence_bounds exponents i).2.trans_le
      (hpow.trans (dyadicSequence_bounds exponents j).1)
  · change 2 ^ exponents p + (i - dyadicPrefix exponents p) <
      2 ^ exponents q + (j - dyadicPrefix exponents q)
    rw [← he]
    omega

/-- At the last term of each block, the number of terms so far is at least the block length. -/
theorem dyadicSequence_root_not_tendsto (exponents : ℕ → ℕ) :
    ¬ Tendsto (fun n => (dyadicSequence exponents n : ℝ) ^ (1 / ((n : ℝ) + 1))) atTop atTop := by
  intro h
  obtain ⟨k, hk⟩ := eventually_atTop.mp (h.eventually_gt_atTop (2 : ℝ))
  let n := dyadicPrefix exponents (k + 1) - 1
  have hnk : k ≤ n := by
    have := index_le_dyadicPrefix exponents (k + 1)
    dsimp [n]
    omega
  have hLast : n + 1 = dyadicPrefix exponents (k + 1) := by
    have := index_le_dyadicPrefix exponents (k + 1)
    dsimp [n]
    omega
  have hSucc : dyadicPrefix exponents (k + 1) =
      dyadicPrefix exponents k + (exponents k + 1) := rfl
  have hBlock : dyadicBlock exponents n = k :=
    dyadicBlock_eq_of_bounds (by omega) (by omega)
  have hUpper := (dyadicSequence_bounds exponents n).2
  rw [hBlock] at hUpper
  have hnR : 0 < (n : ℝ) + 1 := by positivity
  have hLen : (exponents k : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    exact_mod_cast (show exponents k + 1 ≤ n + 1 by omega)
  have hPow : (dyadicSequence exponents n : ℝ) ≤ (2 : ℝ) ^ (exponents k + 1) := by exact_mod_cast hUpper.le
  have hRpow :
      (dyadicSequence exponents n : ℝ) ^ (1 / ((n : ℝ) + 1)) ≤ (2 : ℝ) := by
    rw [← Real.rpow_one (2 : ℝ)]
    calc
      _ ≤ ((2 : ℝ) ^ (exponents k + 1)) ^ (1 / ((n : ℝ) + 1)) :=
        Real.rpow_le_rpow (by positivity) hPow (by positivity)
      _ = (2 : ℝ) ^ (((exponents k : ℝ) + 1) * (1 / ((n : ℝ) + 1))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast
        rfl
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        simpa only [mul_one_div, div_le_one hnR] using hLen
  exact (not_lt_of_ge hRpow) (hk n hnk)

private def tailBlockIndex (exponents : ℕ → ℕ) (k : ℕ)
    (s : Σ j, Fin (exponents (k + j) + 1)) : ℕ :=
  dyadicPrefix exponents (k + s.1) + s.2.val - dyadicPrefix exponents k

private theorem tailBlockIndex_add {exponents : ℕ → ℕ} {k : ℕ}
    (s : Σ j, Fin (exponents (k + j) + 1)) :
    tailBlockIndex exponents k s + dyadicPrefix exponents k =
      dyadicPrefix exponents (k + s.1) + s.2.val := by
  unfold tailBlockIndex
  have hpre := (dyadicPrefix_strictMono exponents).monotone (show k ≤ k + s.1 by omega)
  omega

private theorem tailBlockIndex_block {exponents : ℕ → ℕ} {k : ℕ}
    (s : Σ j, Fin (exponents (k + j) + 1)) :
    dyadicBlock exponents (tailBlockIndex exponents k s + dyadicPrefix exponents k) = k + s.1 := by
  rw [tailBlockIndex_add]
  apply dyadicBlock_eq_of_bounds
  · omega
  · rw [dyadicPrefix]
    have hs := s.2.isLt
    omega

private theorem tailBlockIndex_bijective (exponents : ℕ → ℕ) (k : ℕ) :
    Function.Bijective (tailBlockIndex exponents k) := by
  constructor
  · rintro ⟨i, vi⟩ ⟨j, vj⟩ h
    have hin := tailBlockIndex_block (exponents := exponents) (k := k) ⟨i, vi⟩
    have hjn := tailBlockIndex_block (exponents := exponents) (k := k) ⟨j, vj⟩
    have hij : i = j := by
      change dyadicBlock exponents
        (tailBlockIndex exponents k ⟨i, vi⟩ + dyadicPrefix exponents k) = k + i at hin
      rw [h, hjn] at hin
      change k + j = k + i at hin
      exact Nat.add_left_cancel hin.symm
    subst j
    have hi := tailBlockIndex_add (exponents := exponents) (k := k) ⟨i, vi⟩
    have hj := tailBlockIndex_add (exponents := exponents) (k := k) ⟨i, vj⟩
    have hv : vi.val = vj.val := by
      rw [h] at hi
      change tailBlockIndex exponents k ⟨i, vj⟩ + dyadicPrefix exponents k =
        dyadicPrefix exponents (k + i) + vi.val at hi
      change tailBlockIndex exponents k ⟨i, vj⟩ + dyadicPrefix exponents k =
        dyadicPrefix exponents (k + i) + vj.val at hj
      omega
    rw [Fin.ext hv]
  · intro n
    let j := dyadicBlock exponents (n + dyadicPrefix exponents k)
    have hlow : dyadicPrefix exponents j ≤ n + dyadicPrefix exponents k :=
      (dyadicBlock_bounds _ _).1
    have hhigh : n + dyadicPrefix exponents k < dyadicPrefix exponents (j + 1) :=
      (dyadicBlock_bounds _ _).2
    have hkj : k ≤ j := by
      by_contra! h
      have hx : dyadicPrefix exponents (j + 1) ≤ dyadicPrefix exponents k :=
        (dyadicPrefix_strictMono exponents).monotone (by omega)
      omega
    have hrel : k + (j - k) = j := by omega
    have hsize : n + dyadicPrefix exponents k - dyadicPrefix exponents j <
        exponents (k + (j - k)) + 1 := by
      rw [dyadicPrefix] at hhigh
      rw [hrel]
      omega
    refine ⟨⟨j - k, ⟨_, hsize⟩⟩, ?_⟩
    change dyadicPrefix exponents (k + (j - k)) +
      (n + dyadicPrefix exponents k - dyadicPrefix exponents j) - dyadicPrefix exponents k = n
    rw [hrel]
    omega

noncomputable def dyadicTailEquiv (exponents : ℕ → ℕ) (k : ℕ) :
    (Σ j, Fin (exponents (k + j) + 1)) ≃ ℕ :=
  Equiv.ofBijective _ (tailBlockIndex_bijective exponents k)

theorem dyadicTailEquiv_value (exponents : ℕ → ℕ) (k : ℕ)
    (s : Σ j, Fin (exponents (k + j) + 1)) :
    dyadicSequence exponents (dyadicTailEquiv exponents k s + dyadicPrefix exponents k) =
      2 ^ (exponents (k + s.1)) + s.2.val := by
  change dyadicSequence exponents (tailBlockIndex exponents k s + dyadicPrefix exponents k) = _
  unfold dyadicSequence
  rw [tailBlockIndex_block, tailBlockIndex_add, Nat.add_sub_cancel_left]

/-- Reindex the tail by its blocks to bound it using a summable series of block masses. -/
theorem dyadic_reciprocal_tail_bound (exponents : ℕ → ℕ) (k : ℕ) (g : ℕ → ℝ)
    (hSummable : Summable g)
    (hMass : ∀ j, ((exponents (k + j) : ℝ) + 1) / (2 : ℝ) ^ exponents (k + j) ≤ g j) :
    Summable (fun n => (1 : ℝ) / dyadicSequence exponents (n + dyadicPrefix exponents k)) ∧
    (∑' n : ℕ, (1 : ℝ) / dyadicSequence exponents (n + dyadicPrefix exponents k)) ≤ ∑' j, g j := by
  let E := dyadicTailEquiv exponents k
  let term (p : Σ j, Fin (exponents (k + j) + 1)) : ℝ :=
    (1 : ℝ) / dyadicSequence exponents (E p + dyadicPrefix exponents k)
  have hNonneg (p : Σ j, Fin (exponents (k + j) + 1)) : 0 ≤ term p := by positivity
  have hFiber (j : ℕ) : (∑' i : Fin (exponents (k + j) + 1), term ⟨j, i⟩) ≤ g j := by
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _i : Fin (exponents (k + j) + 1), (1 : ℝ) / (2 : ℝ) ^ exponents (k + j) := by
        apply Finset.sum_le_sum
        intro i _
        change (1 : ℝ) / dyadicSequence exponents
          (dyadicTailEquiv exponents k ⟨j, i⟩ + dyadicPrefix exponents k) ≤ _
        rw [dyadicTailEquiv_value]
        push_cast
        apply one_div_le_one_div_of_le (by positivity)
        exact le_add_of_nonneg_right (by positivity)
      _ = ((exponents (k + j) : ℝ) + 1) / (2 : ℝ) ^ exponents (k + j) := by
        simp [nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ _ := hMass j
  have hFinitelySummable (j : ℕ) : Summable (fun i => term ⟨j, i⟩) := (hasSum_fintype _).summable
  have hGrouped :
      Summable (fun j => ∑' i : Fin (exponents (k + j) + 1), term ⟨j, i⟩) :=
    hSummable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => hNonneg _) hFiber
  have hTerm : Summable term := (summable_sigma_of_nonneg hNonneg).mpr ⟨hFinitelySummable, hGrouped⟩
  refine ⟨E.summable_iff.mp hTerm, ?_⟩
  rw [← E.tsum_eq, hTerm.tsum_sigma' hFinitelySummable]
  exact hGrouped.tsum_le_tsum hFiber hSummable
