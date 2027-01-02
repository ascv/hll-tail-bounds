section \<open>Summary: the main results\<close>

text \<open>
  This theory collects the main results in one place. Each statement
  holds in the model of the theory \<open>HLL_Model\<close> (\<open>n \<ge> 1\<close> distinct items, \<open>m \<ge> 1\<close>
  registers, an ideal hash function) under the assumptions written in
  it. These are those of the paper's statement, except where a heading
  below notes a stronger restriction (Corollary 3 (c) is proved for
  \<open>n \<ge> 8 m\<close> only); no auxiliary hypothesis remains.

  For the raw estimator, the theory \<open>HLL_Corollaries\<close> proves Lemma 6, the
  numerical part of Corollary 1 and Corollary 2 of the paper under the
  hypothesis \<open>dyadic_sum_bounds\<close>, and the theory \<open>HLL_Lemma5\<close> proves that
  hypothesis; here the two are combined. For Ertl's estimator the
  statements are those of the theories \<open>HLL_Ertl\<close> and \<open>HLL_Ertl_Bounds\<close>.
\<close>

theory HLL_Main
  imports HLL_Corollaries HLL_Lemma5 HLL_Ertl_Bounds
begin

context hll
begin

subsection \<open>The raw estimator\<close>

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


subsection \<open>Ertl's estimator\<close>

text \<open>
  Theorem 4 for \<open>t = 0\<close> and \<open>w = \<infinity>\<close> (no regression adjustment, half-line
  window): overestimation at every cardinality, about the centre
  \<open>n\<^sup>* = n / (F\<^sub>1(\<lambda>) ln 2)\<close>.
\<close>

theorem ertl_overestimation:
  fixes \<epsilon> :: real
  assumes "0 < \<epsilon>"
  shows "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>}
       \<le> 2 * exp (- (real m * \<epsilon>^2
            / (2 * (1 + \<epsilon>) * ((1 + \<epsilon>) * beta_E2 lam + kappa_E lam / 3 * \<epsilon>))))"
  by (rule ertl_upper_tail[OF assms])

theorem ertl_centre_ratio:
  "\<bar>real n / ertl_centre - 1\<bar> \<le> 9.9 / 10^6"
proof -
  have F: "0 < dyadic_F 1 lam" by (rule dyadic_F1_pos[OF lam_pos])
  have "real n / ertl_centre = dyadic_F 1 lam * ln 2"
    unfolding ertl_centre_eq using F n_pos by simp
  thus ?thesis
    using dyadic_sum_bounds_holds lam_pos unfolding dyadic_sum_bounds_def by simp
qed

text \<open>Corollary 3 (c), for \<open>n \<ge> 8 m\<close> (the paper has \<open>n \<ge> 5 m\<close>).\<close>

theorem ertl_overestimation_8:
  fixes \<epsilon> :: real
  assumes "8 * m \<le> n" "0 < \<epsilon>"
  shows "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>}
       \<le> 2 * exp (- (real m * \<epsilon>^2 / (2 * (1 + \<epsilon>) * (1.083 * (1 + \<epsilon>) + 0.334 * \<epsilon>))))"
  by (rule ertl_upper_tail_8[OF assms])

text \<open>Corollary 4.\<close>

theorem ertl_underestimation_8:
  fixes \<epsilon> \<eta> :: real
  assumes "8 * m \<le> n" "0 < \<epsilon>" "\<epsilon> < 1"
    and "\<eta> = \<epsilon> / (1 - \<epsilon>) - 2.35 / 10^4" "0 < \<eta>"
  shows "measure_pmf.prob \<Omega> {\<omega>. ertl_est \<omega> \<le> (1 - \<epsilon>) * ertl_centre}
       \<le> 2 * exp (- (real m * \<eta>^2 / (2 * (1.0851 + 3.145 * \<eta>))))
         + exp (- (real m * (lam - 3.78) / 16))"
  by (rule ertl_lower_tail_8[OF assms])

text \<open>Corollary 5: Ertl's estimator about \<open>n\<close>, for every \<open>m \<ge> 1\<close> and \<open>n \<ge> 8 m\<close>.\<close>

theorem ertl_estimator_about_n:
  fixes \<epsilon> b :: real
  assumes "8 * m \<le> n" "b = 2.5 / 10^4" "b \<le> \<epsilon>" "\<epsilon> < 1"
  shows "measure_pmf.prob \<Omega> {\<omega>. \<epsilon> * real n \<le> \<bar>ertl_est \<omega> - real n\<bar>}
       \<le> 5 * exp (- (real m * (\<epsilon> - b)^2 / (2.2 * (1 + 1.45 * \<epsilon>)^2)))"
  by (rule ertl_two_sided[OF assms])

end

end
