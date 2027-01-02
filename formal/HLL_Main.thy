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
  hypothesis; here the two are combined. The second part of Corollary 1
  is that of the theory \<open>HLL_Constants_Limit\<close>. For Ertl's estimator the
  statements are those of the theories \<open>HLL_Ertl\<close>, \<open>HLL_Ertl_Bounds\<close>,
  \<open>HLL_Window\<close>, \<open>HLL_Ertl_Adjusted\<close>, \<open>HLL_Ertl_Identities\<close>,
  \<open>HLL_Ertl_Uniform\<close>, \<open>HLL_Ertl_Under\<close>, \<open>HLL_Ertl_Under8\<close> and
  \<open>HLL_Finite_Width\<close>, and for linear counting those of the theory
  \<open>HLL_Linear_Counting\<close>.
\<close>

theory HLL_Main
  imports HLL_Corollaries HLL_Lemma5 HLL_Constants_Limit HLL_Ertl_Identities
    HLL_Ertl_Uniform HLL_Ertl_Under HLL_Linear_Counting HLL_Ertl_Under8
    HLL_Finite_Width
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

text \<open>
  Corollary 1, second part, in an explicit form: the two inequalities
  hold at every load \<open>n / m \<ge> 2 \<cdot> 10\<^sup>7\<close> with \<open>m \<ge> 16\<close>. The statement with
  upper limits is \<open>raw_constants_at_large_loads\<close> at the end of this theory.
\<close>

theorem constants_at_large_load:
  assumes "16 \<le> m" "2 * 10^7 * m \<le> n"
  shows "\<bar>2 * ln 2 * mu - 1\<bar> \<le> 1 / 10^5"
    and "\<bar>beta2 / (3 * ln 2 - 1) - 1\<bar> \<le> 3 / 10^4"
  by (rule constants_large_load[OF assms])+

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


subsection \<open>Linear counting\<close>

text \<open>
  Lemma 11 (a): the number of empty registers, with \<open>p\<^sub>0 = (1 - 1/m)\<^sup>n\<close> and
  the relative entropy \<open>kl_bern q p = q ln (q / p) + (1 - q) ln ((1 - q) / (1 - p))\<close>.
\<close>

theorem empty_registers_entropy:
  fixes q :: real
  assumes "2 \<le> m"
  shows "p_empty \<le> q \<Longrightarrow> q \<le> 1 \<Longrightarrow>
           measure_pmf.prob \<Omega> {\<omega>. real m * q \<le> real (empty_registers \<omega>)}
             \<le> exp (- (real m * kl_bern q p_empty))"
    and "0 \<le> q \<Longrightarrow> q \<le> p_empty \<Longrightarrow>
           measure_pmf.prob \<Omega> {\<omega>. real (empty_registers \<omega>) \<le> real m * q}
             \<le> exp (- (real m * kl_bern q p_empty))"
  by (rule empty_registers_kl_upper[OF assms], assumption+)
     (rule empty_registers_kl_lower[OF assms], assumption+)

text \<open>
  Theorem 3. The estimate \<open>lc_est\<close> is \<open>m ln (m / C\<^sub>0)\<close>, and \<open>\<infinity>\<close> when no
  register is empty. The second bound needs only its condition, not
  \<open>0 < \<epsilon> \<le> 1\<close>.
\<close>

theorem linear_counting_underestimation:
  fixes \<epsilon> :: real
  assumes "2 \<le> m" "0 < \<epsilon>" "\<epsilon> \<le> 1"
  shows "measure_pmf.prob \<Omega> {\<omega>. lc_est \<omega> \<le> ereal ((1 - \<epsilon>) * real n)}
       \<le> exp (- (real m * kl_bern (exp (- ((1 - \<epsilon>) * lam))) p_empty))"
  by (rule linear_counting_lower_tail[OF assms])

theorem linear_counting_overestimation:
  fixes \<epsilon> :: real
  assumes "2 \<le> m" "exp (- ((1 + \<epsilon>) * lam)) < p_empty"
  shows "measure_pmf.prob \<Omega> {\<omega>. ereal ((1 + \<epsilon>) * real n) \<le> lc_est \<omega>}
       \<le> exp (- (real m * kl_bern (exp (- ((1 + \<epsilon>) * lam))) p_empty))"
  by (rule linear_counting_upper_tail[OF assms])

text \<open>
  The last two sentences of Theorem 3: the first event is empty for
  \<open>\<epsilon> > 1\<close>, and the condition of the second bound holds for
  \<open>\<epsilon> \<ge> 1 / (m - 1)\<close>.
\<close>

theorem linear_counting_remarks:
  fixes \<epsilon> :: real
  shows "1 < \<epsilon> \<Longrightarrow> {\<omega>. lc_est \<omega> \<le> ereal ((1 - \<epsilon>) * real n)} = {}"
    and "2 \<le> m \<Longrightarrow> 1 / (real m - 1) \<le> \<epsilon> \<Longrightarrow> exp (- ((1 + \<epsilon>) * lam)) < p_empty"
  by (rule linear_counting_lower_empty, assumption)
     (rule linear_counting_condition, assumption+)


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

text \<open>The same for the windows to the left of \<open>n\<close>; the subtraction is that of natural numbers.\<close>

theorem window_probabilities_left:
  shows "1 / 2 \<le> measure_pmf.prob (poisson_pmf (real n)) {..n}"
    and "1 / 2 - real n / (real n + (real w + 1)^2)
         \<le> measure_pmf.prob (poisson_pmf (real n)) {n - w..n}"
    and "4 * real n \<le> (real w + 1)^2
         \<Longrightarrow> 3 / 10 \<le> measure_pmf.prob (poisson_pmf (real n)) {n - w..n}"
  by (rule poisson_le_half[OF n_pos] poisson_window_left[OF n_pos]
        poisson_window_left_sqrt[OF n_pos])+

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

text \<open>
  Theorem 5 (i): underestimation at every cardinality, in the Chernoff
  form, for every \<open>s \<ge> 0\<close>. The chord of the correction function is taken
  over \<open>[a, x\<^sub>1]\<close>; \<open>chord_h\<close> is the function \<open>h\<close> of the paper and \<open>under_U\<close> the
  variable \<open>U = h(M\<^sub>1) + \<theta> (N\<^sub>1 - \<lambda>)\<close> for one register of the Poisson model
  with its number of items. The divisor is \<open>\<pi>\<^sup>-\<close>; for \<open>w = n\<close> the window is the
  half-line.
\<close>

theorem ertl_underestimation_chernoff:
  fixes a x1 \<theta> \<epsilon> s :: real and w :: nat
  assumes "0 \<le> a" "a < x1" "x1 < 1" "0 \<le> \<theta>" "0 < \<epsilon>" "\<epsilon> < 1" "0 \<le> s"
  shows "measure_pmf.prob \<Omega> {\<omega>. ertl_est \<omega> \<le> (1 - \<epsilon>) * ertl_centre}
       \<le> measure_pmf.prob \<Omega> {\<omega>. real m * x1 < real (empty_registers \<omega>)}
         + measure_pmf.prob \<Omega> {\<omega>. real (empty_registers \<omega>) < real m * a}
         + exp (- s * (real m * ertl_T / (1 - \<epsilon>) - \<theta> * real w))
           * (measure_pmf.expectation (pjoint lam) (\<lambda>y. exp (s * under_U a x1 \<theta> y)))^m
           / measure_pmf.prob (poisson_pmf (real n)) {n - w..n}"
  by (rule ertl_lower_tail_chernoff[OF assms])

text \<open>
  Theorem 5 (ii): the Bernstein form, under the moment condition of the
  paper with a constant \<open>c\<close>. Here \<open>dlt\<close> is the \<open>\<Delta>\<close> of the paper and \<open>v\<close> the
  variance of \<open>U\<close>. First as in the paper: the last term of form (i) is, for
  a suitable \<open>s\<close>, at most the Bernstein expression (both sides are to be
  divided by \<open>\<pi>\<^sup>-\<close>). Then the resulting bound for underestimation.
\<close>

theorem ertl_underestimation_chernoff_le_bernstein:
  fixes a x1 \<theta> \<epsilon> dlt v c ec :: real and w :: nat
  assumes "0 \<le> a" "a < x1" "x1 < 1" "0 < \<epsilon>" "\<epsilon> < 1"
    and "measure_pmf.expectation (pjoint lam) (under_U a x1 \<theta>) = ertl_T * (1 + dlt)"
    and "measure_pmf.expectation (pjoint lam)
        (\<lambda>y. (under_U a x1 \<theta> y - ertl_T * (1 + dlt))^2) = v"
    and "0 < c"
    and "\<And>q. 3 \<le> q \<Longrightarrow>
        measure_pmf.expectation (pjoint lam)
          (\<lambda>y. (max (under_U a x1 \<theta> y - ertl_T * (1 + dlt)) 0)^q)
        \<le> 1/2 * fact q * v * c^(q - 2)"
    and "ec = \<epsilon> / (1 - \<epsilon>) - dlt - \<theta> * real w / (real m * ertl_T)"
    and "0 < ec"
  shows "\<exists>s\<ge>0. exp (- s * (real m * ertl_T / (1 - \<epsilon>) - \<theta> * real w))
           * (measure_pmf.expectation (pjoint lam) (\<lambda>y. exp (s * under_U a x1 \<theta> y)))^m
         \<le> exp (- (real m * ec^2 / (2 * (v / ertl_T^2 + c / ertl_T * ec))))"
  by (rule ertl_chernoff_le_bernstein[OF assms])

theorem ertl_underestimation_bernstein:
  fixes a x1 \<theta> \<epsilon> dlt v c ec :: real and w :: nat
  assumes "0 \<le> a" "a < x1" "x1 < 1" "0 \<le> \<theta>" "0 < \<epsilon>" "\<epsilon> < 1"
    and "measure_pmf.expectation (pjoint lam) (under_U a x1 \<theta>) = ertl_T * (1 + dlt)"
    and "measure_pmf.expectation (pjoint lam)
        (\<lambda>y. (under_U a x1 \<theta> y - ertl_T * (1 + dlt))^2) = v"
    and "0 < c"
    and "\<And>q. 3 \<le> q \<Longrightarrow>
        measure_pmf.expectation (pjoint lam)
          (\<lambda>y. (max (under_U a x1 \<theta> y - ertl_T * (1 + dlt)) 0)^q)
        \<le> 1/2 * fact q * v * c^(q - 2)"
    and "ec = \<epsilon> / (1 - \<epsilon>) - dlt - \<theta> * real w / (real m * ertl_T)"
    and "0 < ec"
  shows "measure_pmf.prob \<Omega> {\<omega>. ertl_est \<omega> \<le> (1 - \<epsilon>) * ertl_centre}
       \<le> measure_pmf.prob \<Omega> {\<omega>. real m * x1 < real (empty_registers \<omega>)}
         + measure_pmf.prob \<Omega> {\<omega>. real (empty_registers \<omega>) < real m * a}
         + exp (- (real m * ec^2 / (2 * (v / ertl_T^2 + c / ertl_T * ec))))
           / measure_pmf.prob (poisson_pmf (real n)) {n - w..n}"
  by (rule ertl_lower_tail_bernstein[OF assms])

text \<open>
  Lemma 11 (b): the number of empty registers, for every \<open>s \<ge> 0\<close> and every
  real \<open>q\<close>; \<open>empty_mgf \<lambda> \<theta> \<sigma>\<close> is \<open>exp \<Lambda>\<^sub>0(\<sigma>)\<close>.
\<close>

theorem empty_registers_upper:
  fixes \<theta> s q :: real and w :: nat
  assumes "0 \<le> \<theta>" "0 \<le> s"
  shows "measure_pmf.prob \<Omega> {\<omega>. real m * q \<le> real (empty_registers \<omega>)}
       \<le> exp (- s * (real m * (q - exp (- lam)) - \<theta> * real w)) * (empty_mgf lam \<theta> s)^m
         / measure_pmf.prob (poisson_pmf (real n)) {n - w..n}"
  by (rule empty_upper_tail[OF assms])

theorem empty_registers_lower:
  fixes \<theta> s q :: real and w :: nat
  assumes "0 \<le> \<theta>" "0 \<le> s"
  shows "measure_pmf.prob \<Omega> {\<omega>. real (empty_registers \<omega>) \<le> real m * q}
       \<le> exp (s * (real m * (q - exp (- lam)) + \<theta> * real w)) * (empty_mgf lam \<theta> (- s))^m
         / measure_pmf.prob (poisson_pmf (real n)) {n..n + w}"
  by (rule empty_lower_tail[OF assms])

theorem empty_registers_lower_halfline:
  fixes s q :: real
  assumes "0 \<le> s"
  shows "measure_pmf.prob \<Omega> {\<omega>. real (empty_registers \<omega>) \<le> real m * q}
       \<le> exp (s * (real m * (q - exp (- lam)))) * (empty_mgf lam 0 (- s))^m
         / measure_pmf.prob (poisson_pmf (real n)) {n..}"
  by (rule empty_lower_tail_halfline[OF assms])

text \<open>
  Corollary 4. It is derived from Theorem 5 (i), with the chord over
  \<open>[0, 1/16]\<close>, no adjustment and the half-line window, and from
  Lemma 11 (a).
\<close>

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

text \<open>
  Proposition 1: registers of finite width. The capped registers hold
  \<open>min (M\<^sub>j, q + 1)\<close>; \<open>ertl_Dq q\<close> is the denominator of the estimator for
  them, \<open>ertl_rec_q q = D\<^sub>q / (\<alpha>\<^sub>\<infinity> m\<^sup>2)\<close> the reciprocal of the estimate, and
  \<open>ccount q (q + 1)\<close> the number of registers at the cap. The bound holds for
  every outcome \<open>\<omega>\<close>.
\<close>

theorem finite_width:
  shows "\<bar>ertl_Dq q \<omega> - ertl_D \<omega>\<bar> \<le> real (ccount q (Suc q) \<omega>) * (1/2)^(Suc q)"
    and "\<bar>ertl_rec_q q \<omega> - 1 / ertl_est \<omega>\<bar> \<le> 1 / (alpha_inf * real m * 2^(Suc q))"
  by (rule finite_width_denominator finite_width_reciprocal)+

text \<open>
  The denominator \<open>D\<^sub>q\<close> vanishes exactly when every register has reached
  the cap, and the two inclusions that follow the proposition in the
  paper, for the estimate \<open>ertl_est_q\<close> with values in the extended reals.
\<close>

theorem finite_width_thresholds:
  fixes y d :: real
  assumes "\<omega> \<in> set_pmf \<Omega>"
  shows "ertl_Dq q \<omega> = 0 \<longleftrightarrow> (\<forall>j<m. q < reg j \<omega>)"
    and "0 < y \<Longrightarrow> d = 1 / (alpha_inf * real m * 2^(Suc q)) \<Longrightarrow> ereal y \<le> ertl_est_q q \<omega>
           \<Longrightarrow> y / (1 + y * d) \<le> ertl_est \<omega>"
    and "0 < y \<Longrightarrow> d = 1 / (alpha_inf * real m * 2^(Suc q)) \<Longrightarrow> y * d < 1
           \<Longrightarrow> ertl_est_q q \<omega> \<le> ereal y \<Longrightarrow> ertl_est \<omega> \<le> y / (1 - y * d)"
  by (rule ertl_Dq_zero_iff[OF assms])
     (rule finite_width_ge[OF assms], assumption+,
      rule finite_width_le[OF assms], assumption+)

text \<open>
  Remark ``Finite hash width'': for every set \<open>E\<close> of register vectors, the
  capped registers \<open>creg q j = min (M\<^sub>j, q + 1)\<close> lie in \<open>E\<close> with probability
  at most that for the uncapped registers plus \<open>n 2\<^sup>-\<^sup>(\<^sup>q\<^sup>+\<^sup>1\<^sup>)\<close>. So each
  bound above for an estimator that is a function of the registers holds
  for capped registers after \<open>n 2\<^sup>-\<^sup>(\<^sup>q\<^sup>+\<^sup>1\<^sup>)\<close> is added.
\<close>

theorem finite_hash_width:
  fixes E :: "(nat \<Rightarrow> nat) set"
  shows "measure_pmf.prob \<Omega> {\<omega>. (\<lambda>j. creg q j \<omega>) \<in> E}
       \<le> measure_pmf.prob \<Omega> {\<omega>. (\<lambda>j. reg j \<omega>) \<in> E} + real n * (1/2)^(Suc q)"
  by (rule capped_event_bound)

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


subsection \<open>One register of the Poisson model\<close>

text \<open>
  Lemma 8 (b): at \<open>x\<^sub>0 = e\<^sup>-\<^sup>\<lambda>\<close> the correction function is \<open>H\<^sub>1 / (2 \<lambda>)\<close>, it is
  differentiable there, and \<open>\<lambda>\<^sup>2 x\<^sub>0 \<phi>'(x\<^sub>0) = H\<^sub>2 / 2\<close>. The constant
  \<open>ertl_slope \<lambda>\<close>, which the theorems above use as the slope of the tangent,
  is this derivative.
\<close>

theorem correction_at_x0:
  fixes l :: real
  assumes "0 < l"
  shows "l * ertl_phi (exp (- l)) = dyadic_H 1 l / 2"
    and "(ertl_phi has_real_derivative ertl_slope l) (at (exp (- l)))"
    and "l^2 * exp (- l) * deriv ertl_phi (exp (- l)) = dyadic_H 2 l / 2"
proof -
  show "l * ertl_phi (exp (- l)) = dyadic_H 1 l / 2"
    unfolding phi_exp[OF assms] using assms by simp
  show "(ertl_phi has_real_derivative ertl_slope l) (at (exp (- l)))"
    by (rule phi_has_derivative_exp[OF assms])
  show "l^2 * exp (- l) * deriv ertl_phi (exp (- l)) = dyadic_H 2 l / 2"
    by (rule phi_deriv_identity[OF assms])
qed

text \<open>
  Lemma 8 (c): for a bounded function \<open>g\<close>, the covariance of \<open>g(M\<^sub>1)\<close> with
  the number \<open>N\<^sub>1\<close> of items of the register, and the two cases that the
  paper states. The pair \<open>(N\<^sub>1, M\<^sub>1)\<close> has the law \<open>pjoint \<nu>\<close>, the register
  \<open>M\<^sub>1\<close> alone the law \<open>preg_pmf \<nu>\<close>, and \<open>R\<close> is a rank independent of \<open>M\<^sub>1\<close>;
  a covariance \<open>Cov(X, N\<^sub>1)\<close> is written \<open>E[X N\<^sub>1] - E[X] E[N\<^sub>1]\<close>.
\<close>

theorem register_covariance:
  fixes g :: "nat \<Rightarrow> real" and \<nu> C :: real
  assumes "0 < \<nu>" "\<And>k. \<bar>g k\<bar> \<le> C"
  shows "measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. g (snd x) * real (fst x))
         - measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. g (snd x))
           * measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. real (fst x))
       = \<nu> * (measure_pmf.expectation (pair_pmf (preg_pmf \<nu>) rank_pmf)
                (\<lambda>y. g (max (fst y) (snd y)))
             - measure_pmf.expectation (preg_pmf \<nu>) g)"
  by (rule pjoint_covariance[OF assms])

theorem register_covariance_cases:
  fixes \<nu> :: real
  assumes "0 < \<nu>"
  shows "measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. (1/2)^(snd x) * real (fst x))
         - measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. (1/2)^(snd x))
           * measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. real (fst x))
       = - dyadic_G 2 \<nu> / (2 * \<nu>)"
    and "measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. of_bool (snd x = 0) * real (fst x))
         - measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. of_bool (snd x = 0))
           * measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. real (fst x))
       = - (\<nu> * exp (- \<nu>))"
  by (rule pjoint_cov_half[OF assms] pjoint_cov_zero[OF assms])+


subsection \<open>The constants of the raw estimator at large loads\<close>

text \<open>
  Corollary 1, second part: along every sequence of pairs \<open>(n, m)\<close> with
  \<open>m \<ge> 16\<close> and \<open>n / m \<rightarrow> \<infinity>\<close>, the upper limits of \<open>\<bar>2 ln 2 \<cdot> \<mu> - 1\<bar>\<close> and of
  \<open>\<bar>\<beta>\<^sup>2 / (3 ln 2 - 1) - 1\<bar>\<close> are at most \<open>10\<^sup>-\<^sup>5\<close> and \<open>3 \<cdot> 10\<^sup>-\<^sup>4\<close>. Here
  \<open>hll.mu n m\<close> and \<open>hll.beta2 n m\<close> are the constants \<open>\<mu>\<close> and \<open>\<beta>\<^sup>2\<close> of the model
  with \<open>n\<close> items and \<open>m\<close> registers.
\<close>

theorem raw_constants_at_large_loads:
  fixes N M :: "nat \<Rightarrow> nat"
  assumes "\<And>k. 16 \<le> M k"
    and "filterlim (\<lambda>k. real (N k) / real (M k)) at_top sequentially"
  shows "limsup (\<lambda>k. ereal \<bar>2 * ln 2 * hll.mu (N k) (M k) - 1\<bar>) \<le> ereal (1 / 10^5)"
    and "limsup (\<lambda>k. ereal \<bar>hll.beta2 (N k) (M k) / (3 * ln 2 - 1) - 1\<bar>) \<le> ereal (3 / 10^4)"
  by (rule raw_constants_limsup[OF assms])+

end
