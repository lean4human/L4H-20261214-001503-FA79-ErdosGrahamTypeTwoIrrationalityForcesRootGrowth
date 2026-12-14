import Mathlib

open scoped BigOperators

/-- A rational sum would make each scaled tail an integer. A positive tail below one contradicts that. -/
theorem irrational_reciprocal_tsum_of_small_scaled_tails (b : ℕ → ℕ)
    (hb : ∀ n, 0 < b n)
    (hSum : Summable (fun n => (1 : ℝ) / b n))
    (hBound : ∀ q : ℕ, 0 < q → ∃ N : ℕ,
      (q : ℝ) * (∏ i ∈ Finset.range N, (b i : ℝ)) *
        (∑' j : ℕ, (1 : ℝ) / b (j + N)) < 1) :
    Irrational (∑' n : ℕ, (1 : ℝ) / b n) := by
  rintro ⟨z, hz⟩
  obtain ⟨N, hN⟩ := hBound z.den z.den_pos
  let D := ∏ i ∈ Finset.range N, b i
  let U := ∑ i ∈ Finset.range N, D / b i
  let tail : ℝ := ∑' j : ℕ, (1 : ℝ) / b (j + N)
  have hD : 0 < D := Finset.prod_pos (fun _ _ => hb _)
  have hScaled :
      (D : ℝ) * (∑ i ∈ Finset.range N, (1 : ℝ) / b i) = (U : ℝ) := by
    dsimp only [U]
    rw [Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hbi : (b i : ℝ) ≠ 0 := by exact_mod_cast (hb i).ne'
    have hDiv : b i ∣ D := Finset.dvd_prod_of_mem b hi
    rw [Nat.cast_div hDiv hbi]
    field_simp
  have hTail : 0 < tail := by
    have hTailSum := (summable_nat_add_iff N).2 hSum
    have hPositiveDenom : (0 : ℝ) < (b (0 + N) : ℝ) := by exact_mod_cast hb (0 + N)
    have hPos : (0 : ℝ) < (1 : ℝ) / b (0 + N) := one_div_pos.mpr hPositiveDenom
    exact hPos.trans_le (hTailSum.le_tsum 0 (fun _ _ => by positivity))
  have hSplit :
      (∑ i ∈ Finset.range N, (1 : ℝ) / b i) + tail = (z : ℝ) :=
    (hSum.sum_add_tsum_nat_add N).trans hz.symm
  have hDen : (z.den : ℝ) ≠ 0 := by exact_mod_cast z.den_ne_zero
  have hRat : (z.den : ℝ) * (z : ℝ) = (z.num : ℝ) := by
    rw [Rat.cast_def]
    field_simp
  let K : ℤ := z.num * (D : ℤ) - (z.den : ℤ) * (U : ℤ)
  have hK : (K : ℝ) = (z.den : ℝ) * (D : ℝ) * tail := by
    push_cast [K]
    linear_combination (z.den : ℝ) * hScaled -
      (D : ℝ) * (z.den : ℝ) * hSplit - (D : ℝ) * hRat
  have hIntPos : (0 : ℝ) < (K : ℝ) := by
    rw [hK]
    positivity
  have hIntLt : (K : ℝ) < 1 := by
    rw [hK]
    simpa only [D, tail, Nat.cast_prod] using hN
  have hPos : 0 < K := by exact_mod_cast hIntPos
  have hLt : K < 1 := by exact_mod_cast hIntLt
  omega

open Filter Topology

/-- A sequence with ratios tending to one has denominators within a factor of two in its tail. -/
theorem robust_irrationality_of_scaled_tails (a : ℕ → ℕ) (ha : ∀ n, 0 < a n)
    (hSum : Summable (fun n => (1 : ℝ) / a n))
    (hControl : ∀ Q : ℕ, 0 < Q → ∀ M : ℕ, ∃ N ≥ M,
      (Q : ℝ) * (∏ i ∈ Finset.range N, (2 * a i : ℝ)) *
        (∑' j : ℕ, (1 : ℝ) / a (j + N)) < 1)
    (b : ℕ → ℕ) (hb : ∀ n, 0 < b n)
    (hRatio : Tendsto (fun n => (b n : ℝ) / (a n : ℝ)) atTop (nhds 1)) :
    Summable (fun n => (1 : ℝ) / b n) ∧ Irrational (∑' n : ℕ, (1 : ℝ) / b n) := by
  have hWindow : Set.Ioo (1 / 2 : ℝ) 2 ∈ nhds (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hRatio.eventually hWindow)
  have hBounds (n : ℕ) (hn : M ≤ n) : (a n : ℝ) < 2 * b n ∧ (b n : ℝ) ≤ 2 * a n := by
    have h := hM n hn
    have hnpos : (0 : ℝ) < a n := by exact_mod_cast ha n
    have hlo := (lt_div_iff₀ hnpos).mp h.1
    have hhi := (div_lt_iff₀ hnpos).mp h.2
    exact ⟨by linarith, hhi.le⟩
  have reciprocal_le (n : ℕ) (hn : M ≤ n) :
      (1 : ℝ) / b n ≤ 2 * ((1 : ℝ) / a n) := by
    have hp : (0 : ℝ) < b n := by exact_mod_cast hb n
    have hq : (0 : ℝ) < a n := by exact_mod_cast ha n
    rw [mul_one_div, div_le_div_iff₀ hp hq]
    linarith [(hBounds n hn).1]
  have hbSum : Summable (fun n => (1 : ℝ) / b n) := by
    apply (summable_nat_add_iff M).1
    exact (((summable_nat_add_iff M).2 hSum).mul_left 2).of_nonneg_of_le
      (fun _ => by positivity) (fun j => reciprocal_le (j + M) (by omega))
  refine ⟨hbSum, irrational_reciprocal_tsum_of_small_scaled_tails b hb hbSum ?_⟩
  intro q hq
  let C := ∏ i ∈ Finset.range M, b i
  have hC : 0 < C := Finset.prod_pos (fun _ _ => hb _)
  obtain ⟨N, hNM, hN⟩ := hControl (q * C * 2) (by positivity) M
  refine ⟨N, ?_⟩
  have hProduct :
      (∏ i ∈ Finset.range N, (b i : ℝ)) ≤ (C : ℝ) * ∏ i ∈ Finset.range N, (2 * a i : ℝ) := by
    let K := N - M
    have hDecomp : N = M + K := by dsimp [K]; omega
    rw [hDecomp, Finset.prod_range_add, Finset.prod_range_add]
    have hInitial : (∏ i ∈ Finset.range M, (b i : ℝ)) = (C : ℝ) := by simp [C]
    rw [hInitial]
    have hTailFactor :
        (∏ i ∈ Finset.range K, (b (M + i) : ℝ)) ≤
          ∏ i ∈ Finset.range K, (2 * a (M + i) : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => (hBounds (M + i) (by omega)).2)
    have hStartFactor : (1 : ℝ) ≤ ∏ i ∈ Finset.range M, (2 * a i : ℝ) := by
      apply Finset.one_le_prod₀
      intro i _
      have hi : (1 : ℝ) ≤ a i := by exact_mod_cast ha i
      linarith
    gcongr
    exact hTailFactor.trans (le_mul_of_one_le_left (by positivity) hStartFactor)
  have hTail :
      (∑' j : ℕ, (1 : ℝ) / b (j + N)) ≤ 2 * (∑' j : ℕ, (1 : ℝ) / a (j + N)) := by
    rw [← tsum_mul_left]
    exact ((summable_nat_add_iff N).2 hbSum).tsum_le_tsum
      (fun j => reciprocal_le (j + N) (by omega)) (((summable_nat_add_iff N).2 hSum).mul_left 2)
  calc
    _ ≤ (q : ℝ) * ((C : ℝ) * ∏ i ∈ Finset.range N, (2 * a i : ℝ)) *
        (2 * (∑' j : ℕ, (1 : ℝ) / a (j + N))) := by gcongr
    _ < 1 := by
      push_cast at hN
      convert hN using 1; ring
