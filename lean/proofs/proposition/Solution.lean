import Target
import Schedule

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claim
  obtain ⟨a, hmono, hpos, hrobust, hnontendsto⟩ := exists_dyadic_irrationality_counterexample
  exact hnontendsto (claim a hmono hpos hrobust)
