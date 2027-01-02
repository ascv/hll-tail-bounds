section \<open>Summary: the main results\<close>

text \<open>
  This theory collects the main results in one place. Each statement
  holds in the model of the theory \<open>HLL_Model\<close> (\<open>n \<ge> 1\<close> distinct items, \<open>m \<ge> 1\<close>
  registers, an ideal hash function) under the assumptions written in
  it. These are those of the paper's statement; no auxiliary hypothesis
  remains.

  For the raw estimator, the theory \<open>HLL_Corollaries\<close> proves Lemma 6, the
  numerical part of Corollary 1 and Corollary 2 of the paper under the
  hypothesis \<open>dyadic_sum_bounds\<close>, and the theory \<open>HLL_Lemma5\<close> proves that
  hypothesis; here the two are combined. For Ertl's estimator the
  statements are those of the theories \<open>HLL_Ertl\<close>, \<open>HLL_Ertl_Bounds\<close>,
  \<open>HLL_Window\<close>, \<open>HLL_Ertl_Adjusted\<close> and \<open>HLL_Ertl_Uniform\<close>.
\<close>

theory HLL_Main
  imports HLL_Corollaries HLL_Lemma5 HLL_Ertl_Uniform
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
  Lemma 7 (iii): the probability \<open>\<pi>\<^sup>+\<close> of a window to the right of \<open>n\<close>
  under the Poisson law with mean \<open>n\<close>, for the single point, the
  half-line, a window \<open>[n, n + w]\<close>, and a window with \<open>w + 1 \<ge> 2 \<surd>n\<close>.
\<close>

theorem window_probabilities:
  shows "1 / (exp 1 * sqrt (real n)) \<le> pmf (poisson_pmf (real n)) n"
    and "1 / 2 \<le> measure_pmf.prob (poisson_pmf (real n)) {n..}"
    and "1 / 2 - real n / (real n + (real w + 1)^2)
         \<le> measure_pmf.prob (poisson_pmf (real n)) {n..n + w}"
    and "4 * real n \<le> (real w + 1)^2
         \<Longrightarrow> 3 / 10 \<le> measure_pmf.prob (poisson_pmf (real n)) {n..n + w}"
  by (rule poisson_point[OF n_pos] poisson_ge_half[OF n_pos] poisson_window[OF n_pos]
        poisson_window_sqrt[OF n_pos])+

text \<open>
  Theorem 4: overestimation at every cardinality, about the centre
  \<open>n\<^sup>* = n / (F\<^sub>1(\<lambda>) ln 2)\<close>. First for an adjustment fraction \<open>t \<in> [0, 1]\<close>
  and a finite window \<open>[n, n + w]\<close>, with the constants
  \<open>\<beta>\<^sub>t\<^sup>2 = \<beta>\<^sub>E\<^sup>2 - t (2 - t) F\<^sub>2\<^sup>2 / (\<lambda> F\<^sub>1\<^sup>2)\<close> and
  \<open>\<kappa>\<^sub>t = \<kappa>\<^sub>E + t (F\<^sub>2 / F\<^sub>1) (1 - 1 / \<lambda>)\<close>; the divisor is \<open>\<pi>\<^sup>+\<close>.
\<close>

theorem ertl_overestimation_window:
  fixes \<epsilon> t ew :: real and w :: nat
  assumes "0 < \<epsilon>" "0 \<le> t" "t \<le> 1"
    and "ew = \<epsilon> / (1 + \<epsilon>) - t * (dyadic_F 2 lam / dyadic_F 1 lam) * (real w / real n)"
    and "0 < ew"
  shows "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>}
       \<le> exp (- (real m * ew^2 / (2 * (beta_t2 t lam + kappa_t t lam / 3 * ew))))
         / measure_pmf.prob (poisson_pmf (real n)) {n..n + w}"
  by (rule ertl_upper_tail_window[OF assms])

text \<open>
  Theorem 4 for \<open>t = 0\<close> and \<open>w = \<infinity>\<close> (no regression adjustment, half-line
  window), and the same with the bound \<open>1 / \<pi>\<^sup>+ \<le> 2\<close>.
\<close>

theorem ertl_overestimation_halfline:
  fixes \<epsilon> :: real
  assumes "0 < \<epsilon>"
  shows "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>}
       \<le> exp (- (real m * \<epsilon>^2
            / (2 * (1 + \<epsilon>) * ((1 + \<epsilon>) * beta_E2 lam + kappa_E lam / 3 * \<epsilon>))))
         / measure_pmf.prob (poisson_pmf (real n)) {n..}"
  by (rule ertl_upper_tail_halfline[OF assms])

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

text \<open>Corollary 3 (a): full adjustment, conditioning on exactly \<open>n\<close> items.\<close>

theorem ertl_overestimation_point:
  fixes \<epsilon> :: real
  assumes "0 < \<epsilon>"
  shows "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>}
       \<le> exp 1 * sqrt (real n)
         * exp (- (real m * \<epsilon>^2 / (2 * (1 + \<epsilon>) * (1.08 * (1 + \<epsilon>) + 0.667 * \<epsilon>))))"
  by (rule ertl_upper_tail_point[OF assms])

text \<open>Corollary 3 (b): full adjustment, window of width about \<open>2 \<surd>n\<close>.\<close>

theorem ertl_overestimation_sqrt:
  fixes \<epsilon> \<eta> :: real
  assumes "0 < \<epsilon>" "\<eta> = \<epsilon> / (1 + \<epsilon>) - 2.01 / sqrt (real n)" "0 < \<eta>"
  shows "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>}
       \<le> 10 / 3 * exp (- (real m * \<eta>^2 / (2 * (1.08 + 0.667 * \<eta>))))"
  by (rule ertl_upper_tail_sqrt[OF assms])

text \<open>Corollary 3 (c): no adjustment, half-line window, for \<open>n \<ge> 5 m\<close>.\<close>

theorem ertl_overestimation_5:
  fixes \<epsilon> :: real
  assumes "5 * m \<le> n" "0 < \<epsilon>"
  shows "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>}
       \<le> 2 * exp (- (real m * \<epsilon>^2 / (2 * (1 + \<epsilon>) * (1.083 * (1 + \<epsilon>) + 0.334 * \<epsilon>))))"
  by (rule ertl_upper_tail_5[OF assms])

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


subsection \<open>The constants of Ertl's estimator at every load\<close>

text \<open>
  Lemma 10 and the first sentence of Corollary 3: bounds on the constants
  of Theorem 4 as functions of a real load \<open>\<lambda>\<close>. The fully adjusted
  constants \<open>\<beta>\<^sub>f\<^sup>2\<close> and \<open>\<kappa>\<^sub>f\<close> are the case \<open>t = 1\<close>.
\<close>

theorem uniform_constants:
  fixes l :: real
  shows "0 < l \<Longrightarrow> beta_t2 1 l \<le> 1.08"
    and "0 < l \<Longrightarrow> kappa_t 1 l \<le> 1 + dyadic_F 2 l / dyadic_F 1 l"
    and "0 < l \<Longrightarrow> kappa_t 1 l \<le> 2.000101"
    and "5 \<le> l \<Longrightarrow> beta_E2 l \<le> 1.083"
    and "5 \<le> l \<Longrightarrow> kappa_E l \<le> 1.00063"
    and "8 \<le> l \<Longrightarrow> beta_E2 l \<le> 1.0798"
  by (rule beta_f2_le kappa_f_le_ratio kappa_f_le beta_E2_le_5 kappa_E_le_5 beta_E2_le_8,
      assumption)+

end
