section \<open>Summary: the results for the raw estimator without hypotheses\<close>

text \<open>
  The theory \<open>HLL_Corollaries\<close> proves Lemma 6 and Corollaries 1 and 2 of the
  paper under the hypothesis \<open>dyadic_sum_bounds\<close>, and the theory
  \<open>HLL_Lemma5\<close> proves that hypothesis. Here the two are combined: the
  statements below hold in the model of the theory \<open>HLL_Model\<close> with no
  further assumption.
\<close>

theory HLL_Main
  imports HLL_Corollaries HLL_Lemma5
begin

context hll
begin

text \<open>Lemma 6.\<close>

theorem moments_16:
  assumes "16 \<le> m" "5 * m \<le> n"
  shows "0.721113 - 0.77 / real n \<le> mu"
    and "mu \<le> 0.721355"
    and "1.078517 - 3.468 / real n \<le> measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (Y 0 \<omega>)^2)"
    and "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (Y 0 \<omega>)^2) \<le> 1.082119"
  by (rule moment_bounds[OF dyadic_sum_bounds_holds assms])+

text \<open>Corollary 1, first part.\<close>

theorem constants_64:
  assumes "64 \<le> m" "5 * m \<le> n"
  shows "0.7187 \<le> mu" and "mu \<le> 0.72136"
    and "0.5473 \<le> sigma2" and "sigma2 \<le> 0.5656"
    and "beta2 \<le> 1.095" and "kappa \<le> 2.605"
  by (rule constants_bounds[OF dyadic_sum_bounds_holds assms])+

theorem centre_ratio_64:
  assumes "m = 2^p" "64 \<le> m" "5 * m \<le> n"
  shows "1 - 1.08 / real m - 3 / 10^4 \<le> centre (alpha_std m) / real n"
    and "centre (alpha_std m) / real n \<le> 1 + 2.6 / 10^4"
  by (rule centre_ratio_bounds[OF dyadic_sum_bounds_holds assms])+

text \<open>Corollary 2: the raw estimator with the standard constant, about \<open>n\<close>.\<close>

theorem raw_estimator_about_n:
  fixes \<epsilon> b :: real
  assumes "m = 2^p" "64 \<le> m" "5 * m \<le> n"
    and "b = 1.08 / real m + 3 / 10^4"
    and "b \<le> \<epsilon>" "\<epsilon> < 1"
  shows "measure_pmf.prob \<Omega> {\<omega>. \<epsilon> * real n \<le> \<bar>raw_est (alpha_std m) \<omega> - real n\<bar>}
       \<le> 2 * exp (- (real m * (\<epsilon> - b)^2 / (2.2 * (1 + 1.2 * \<epsilon>)^2)))"
  by (rule raw_estimator_two_sided[OF dyadic_sum_bounds_holds assms])

text \<open>Corollary 2, second paragraph: the output of the original algorithm.\<close>

theorem original_estimator_about_n:
  fixes \<epsilon> b :: real
  assumes "m = 2^p" "64 \<le> m" "5 * m \<le> n"
    and "b = 1.08 / real m + 3 / 10^4"
    and "b \<le> \<epsilon>" "\<epsilon> \<le> 1/2"
  shows "measure_pmf.prob \<Omega> {\<omega>. \<epsilon> * real n \<le> \<bar>original_est (alpha_std m) \<omega> - real n\<bar>}
       \<le> 2 * exp (- (real m * (\<epsilon> - b)^2 / (2.2 * (1 + 1.2 * \<epsilon>)^2)))"
  by (rule original_estimator_two_sided[OF dyadic_sum_bounds_holds assms])

end

end
