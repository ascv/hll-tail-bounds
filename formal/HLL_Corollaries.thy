section \<open>Explicit constants and the two-sided bound about \<open>n\<close>\<close>

text \<open>
  Corollaries 1 and 2 of the paper, for \<open>m \<ge> 64\<close> registers and \<open>n \<ge> 5 m\<close>
  items: numerical bounds on the constants of Theorem 2, and a closed
  two-sided bound for the raw estimator about the true cardinality \<open>n\<close>.

  Everything here depends on the numerical bounds for the dyadic sums
  (Lemma 5 of the paper). In this theory they enter as the hypothesis
  \<open>dyadic_sum_bounds\<close> of each result; the theory \<open>HLL_Lemma5\<close> proves
  that hypothesis, and the theory \<open>HLL_Main\<close> states the results without
  it. The asymptotic second part of Corollary 1 is proved in the theory
  \<open>HLL_Constants_Limit\<close>.
\<close>

theory HLL_Corollaries
  imports HLL_Raw HLL_Dyadic
begin

subsection \<open>The standard normalising constants\<close>

text \<open>
  The constants \<open>\<alpha>\<^sub>m\<close> of Flajolet, Fusy, Gandouet and Meunier for \<open>m\<close> a power
  of two, \<open>m \<ge> 16\<close>. The value at other \<open>m\<close> is not used.
\<close>

definition alpha_std :: "nat \<Rightarrow> real" where
  "alpha_std M = (if M = 16 then 0.673 else if M = 32 then 0.697 else if M = 64 then 0.709
     else 0.7213 / (1 + 1.079 / real M))"

lemma alpha_std_pos: "0 < alpha_std M"
proof -
  have "0 < 1 + 1.079 / real M" by (intro add_pos_nonneg) auto
  thus ?thesis by (simp add: alpha_std_def)
qed


subsection \<open>Elementary facts\<close>

text \<open>A power \<open>q\<^sup>M\<close> as a series over the levels \<open>k \<ge> M\<close> (summation by parts).\<close>

lemma geometric_tail_indicator:
  fixes q :: real
  assumes "0 < q" "q < 1"
  shows "summable (\<lambda>k. q^k * of_bool (M \<le> k))"
    and "q^M = (1 - q) * (\<Sum>k. q^k * of_bool (M \<le> k))"
proof -
  define f where "f = (\<lambda>k. q^k * (of_bool (M \<le> k) :: real))"
  have qn: "norm q < 1" using assms by simp
  have sq: "summable (\<lambda>k. q^k)" by (rule summable_geometric[OF qn])
  have sm: "summable f"
  proof (rule summable_comparison_test'[where N = 0])
    show "summable (\<lambda>k. q^k)" by (rule sq)
    fix k :: nat
    show "norm (f k) \<le> q^k" unfolding f_def using assms by (cases "M \<le> k") auto
  qed
  thus "summable (\<lambda>k. q^k * of_bool (M \<le> k))" by (simp only: f_def)
  have split: "suminf f = (\<Sum>k. f (k + M)) + (\<Sum>i<M. f i)"
    by (rule suminf_split_initial_segment[OF sm])
  have head: "(\<Sum>i<M. f i) = 0" by (rule sum.neutral) (simp add: f_def)
  have shift: "f (k + M) = q^M * q^k" for k by (simp add: f_def power_add)
  have t1: "(\<Sum>k. q^M * q^k) = q^M * (\<Sum>k. q^k)" by (rule suminf_mult[OF sq])
  have t2: "(\<Sum>k. q^k) = 1 / (1 - q)" by (rule suminf_geometric[OF qn])
  have "suminf f = q^M * (1 / (1 - q))" unfolding split head shift t1 t2 by simp
  hence "(1 - q) * suminf f = q^M" using assms by simp
  thus "q^M = (1 - q) * (\<Sum>k. q^k * of_bool (M \<le> k))" by (simp only: f_def)
qed

lemma quad_le:
  fixes x :: real
  assumes "0 \<le> x" "a0 \<le> b0" "a1 \<le> b1" "a2 \<le> b2"
  shows "a0 + a1 * x + a2 * x^2 \<le> b0 + b1 * x + b2 * x^2"
  using assms by (intro add_mono mult_right_mono) auto

text \<open>
  The two comparisons of exponents in the proof of Corollary 2. Here \<open>\<beta>\<close>
  stands for \<open>\<beta>\<^sup>2\<close> and \<open>\<kappa>\<close> for the scale constant.
\<close>

lemma upper_exponent:
  fixes \<epsilon> b \<beta> e0 :: real
  assumes \<beta>: "0 < \<beta>" "\<beta> \<le> 1.095" and b: "2.6 / 10^4 \<le> b" "b \<le> \<epsilon>"
    and e0: "e0 = (\<epsilon> - 2.6 / 10^4) / (1 + 2.6 / 10^4)"
  shows "(\<epsilon> - b)^2 / (2.2 * (1 + 1.2 * \<epsilon>)^2)
       \<le> e0^2 / (2 * (1 + e0) * ((1 + e0) * \<beta> + e0 / 3))"
proof -
  define bp :: real where "bp = 2.6 / 10^4"
  define Q where "Q = 2 * (1 + \<epsilon>) * ((1 + \<epsilon>) * 1.095 + \<epsilon> / 3)"
  define D where "D = 2 * (1 + e0) * ((1 + e0) * \<beta> + e0 / 3)"
  define P where "P = 2.19 + 5.05 * \<epsilon> + 2.86 * \<epsilon>^2"
  have bp_pos: "0 < bp" unfolding bp_def by simp
  have e0': "e0 = (\<epsilon> - bp) / (1 + bp)" by (simp add: e0 bp_def)
  have eps0: "0 \<le> \<epsilon>" using b bp_pos by (simp add: bp_def)
  have e0_nonneg: "0 \<le> e0" unfolding e0' using b bp_pos by (simp add: bp_def)
  have e0_le: "e0 \<le> \<epsilon>"
  proof -
    have "\<epsilon> - bp \<le> \<epsilon> * (1 + bp)" using eps0 bp_pos by (simp add: algebra_simps)
    thus ?thesis unfolding e0' using bp_pos by (simp add: pos_divide_le_eq)
  qed
  have num: "((\<epsilon> - b) / (1 + bp))^2 \<le> e0^2"
  proof (rule power_mono)
    show "(\<epsilon> - b) / (1 + bp) \<le> e0"
      unfolding e0' using b(1) bp_pos by (intro divide_right_mono) (auto simp: bp_def)
    show "0 \<le> (\<epsilon> - b) / (1 + bp)" using b(2) bp_pos by simp
  qed
  have D_pos: "0 < D"
    unfolding D_def using e0_nonneg \<beta>(1)
    by (intro mult_pos_pos add_pos_nonneg) auto
  have D_le: "D \<le> Q"
    unfolding D_def Q_def using e0_nonneg e0_le \<beta> eps0
    by (intro mult_mono add_mono) auto
  have Q_pos: "0 < Q" using D_pos D_le by simp
  have Q_eq: "Q = 2.19 + (4.38 + 2/3) * \<epsilon> + (2.19 + 2/3) * \<epsilon>^2"
    unfolding Q_def by (simp add: field_simps power2_eq_square)
  have Q_le: "Q \<le> P" unfolding Q_eq P_def by (rule quad_le[OF eps0]) simp_all
  have P_nonneg: "0 \<le> P" using Q_pos Q_le by simp
  have "(1 + bp)^2 * Q \<le> 1.0006 * P"
  proof (rule mult_mono)
    show "(1 + bp)^2 \<le> 1.0006" unfolding bp_def by (simp add: power2_eq_square)
    show "Q \<le> P" by (rule Q_le)
    show "0 \<le> Q" using Q_pos by simp
  qed simp
  also have "1.0006 * P = 2.191314 + 5.05303 * \<epsilon> + 2.861716 * \<epsilon>^2"
    unfolding P_def by (simp add: algebra_simps)
  also have "\<dots> \<le> 2.2 + 5.28 * \<epsilon> + 3.168 * \<epsilon>^2" by (rule quad_le[OF eps0]) simp_all
  also have "\<dots> = 2.2 * (1 + 1.2 * \<epsilon>)^2" by (simp add: field_simps power2_eq_square)
  finally have den: "(1 + bp)^2 * Q \<le> 2.2 * (1 + 1.2 * \<epsilon>)^2" .
  have den_pos: "0 < (1 + bp)^2 * Q" using bp_pos Q_pos by simp
  have "(\<epsilon> - b)^2 / (2.2 * (1 + 1.2 * \<epsilon>)^2) \<le> (\<epsilon> - b)^2 / ((1 + bp)^2 * Q)"
    by (rule frac_le[OF _ order_refl den_pos den]) simp
  also have "\<dots> = ((\<epsilon> - b) / (1 + bp))^2 / Q" by (simp add: power_divide)
  also have "\<dots> \<le> e0^2 / D" by (rule frac_le[OF _ num D_pos D_le]) simp
  finally show ?thesis by (simp only: D_def)
qed

lemma lower_exponent:
  fixes \<eta> \<epsilon> \<beta> \<kappa> :: real
  assumes "0 < \<beta>" "\<beta> \<le> 1.095" "0 < \<kappa>" "\<kappa> \<le> 2.605" "0 < \<eta>" "\<eta> < 1" "\<eta> \<le> \<epsilon>"
  shows "\<eta>^2 / (2.2 * (1 + 1.2 * \<epsilon>)^2) \<le> \<eta>^2 / (2 * (1 - \<eta>) * ((1 - \<eta>) * \<beta> + \<kappa> * \<eta>))"
proof -
  define D where "D = 2 * (1 - \<eta>) * ((1 - \<eta>) * \<beta> + \<kappa> * \<eta>)"
  define Q where "Q = 2 * (1 - \<eta>) * ((1 - \<eta>) * 1.095 + 2.605 * \<eta>)"
  have eta0: "0 \<le> \<eta>" using assms(5) by simp
  have D_pos: "0 < D"
    unfolding D_def using assms by (intro mult_pos_pos add_pos_pos) auto
  have D_le: "D \<le> Q"
    unfolding D_def Q_def using assms by (intro mult_left_mono add_mono mult_mono) auto
  have Q_eq: "Q = 2.19 + 0.83 * \<eta> + (- 3.02) * \<eta>^2"
    unfolding Q_def by (simp add: field_simps power2_eq_square)
  have "Q \<le> 2.2 + 5.28 * \<eta> + 3.168 * \<eta>^2" unfolding Q_eq by (rule quad_le[OF eta0]) simp_all
  also have "\<dots> = 2.2 * (1 + 1.2 * \<eta>)^2" by (simp add: field_simps power2_eq_square)
  also have "\<dots> \<le> 2.2 * (1 + 1.2 * \<epsilon>)^2"
    using assms(5,7) by (intro mult_left_mono power_mono) auto
  finally have "D \<le> 2.2 * (1 + 1.2 * \<epsilon>)^2" using D_le by simp
  hence "\<eta>^2 / (2.2 * (1 + 1.2 * \<epsilon>)^2) \<le> \<eta>^2 / D"
    by (intro frac_le[OF _ order_refl D_pos]) auto
  thus ?thesis by (simp only: D_def)
qed


context hll
begin

interpretation R: one_summand \<Omega> "Y 0" lam
  by (rule summand)

subsection \<open>Lemma 2: the moments of one register as series\<close>

lemma reg_prob_range:
  "0 \<le> 1 - (1/2)^k / real m" "1 - (1/2)^k / real m \<le> 1"
proof -
  have "(1/2 :: real)^k \<le> 1" by (simp add: power_le_one)
  moreover have "1 \<le> real m" using m_pos by simp
  ultimately have "(1/2)^k / real m \<le> 1 / 1" by (intro frac_le) auto
  thus "0 \<le> 1 - (1/2)^k / real m" by simp
  show "1 - (1/2)^k / real m \<le> 1" by simp
qed

lemma expectation_power_reg:
  fixes q :: real
  assumes "0 < q" "q < 1"
  shows "summable (\<lambda>k. q^k * (1 - (1/2)^k / real m)^n)"
    and "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. q^(reg 0 \<omega>))
       = (1 - q) * (\<Sum>k. q^k * (1 - (1/2)^k / real m)^n)"
proof -
  define P where "P k = (1 - (1/2)^k / real m)^n" for k :: nat
  define f where "f k \<omega> = q^k * (of_bool (reg 0 \<omega> \<le> k) :: real)" for k \<omega>
  have P0: "0 \<le> P k" for k unfolding P_def using reg_prob_range(1)[of k] by simp
  have P1: "P k \<le> 1" for k
    unfolding P_def using reg_prob_range[of k] by (intro power_le_one) auto
  have qk0: "0 \<le> q^k" and qk1: "q^k \<le> 1" for k
    using assms by (simp_all add: power_le_one)
  have f0: "0 \<le> f k \<omega>" for k \<omega> unfolding f_def using qk0[of k] by simp
  have f1: "f k \<omega> \<le> 1" for k \<omega>
    unfolding f_def using qk0[of k] qk1[of k] by (cases "reg 0 \<omega> \<le> k") auto
  have int_f: "integrable (measure_pmf \<Omega>) (f k)" for k
  proof (rule measure_pmf.integrable_const_bound[where B = 1])
    show "AE \<omega> in measure_pmf \<Omega>. norm (f k \<omega>) \<le> 1"
      using f0[of k] f1[of k] by (intro AE_I2) simp
  qed simp
  have ef: "measure_pmf.expectation \<Omega> (f k) = q^k * P k" for k
  proof -
    have "f k = (\<lambda>\<omega>. q^k * indicator {\<omega>. reg 0 \<omega> \<le> k} \<omega>)"
      by (rule ext) (simp add: f_def indicator_def)
    hence "measure_pmf.expectation \<Omega> (f k) = q^k * measure_pmf.prob \<Omega> {\<omega>. reg 0 \<omega> \<le> k}"
      by simp
    thus ?thesis by (simp add: prob_reg_le[OF m_pos] P_def)
  qed
  have qn: "norm q < 1" using assms by simp
  have smP: "summable (\<lambda>k. q^k * P k)"
  proof (rule summable_comparison_test'[where N = 0])
    show "summable (\<lambda>k. q^k)" by (rule summable_geometric[OF qn])
    fix k :: nat
    have "q^k * P k \<le> q^k * 1" using qk0[of k] P1[of k] by (intro mult_left_mono) auto
    thus "norm (q^k * P k) \<le> q^k" using qk0[of k] P0[of k] by simp
  qed
  thus "summable (\<lambda>k. q^k * (1 - (1/2)^k / real m)^n)" by (simp only: P_def)
  have pt: "q^(reg 0 \<omega>) = (1 - q) * (\<Sum>k. f k \<omega>)" for \<omega>
    unfolding f_def by (rule geometric_tail_indicator(2)[OF assms])
  have sm_pt: "summable (\<lambda>k. norm (f k \<omega>))" for \<omega>
  proof -
    have "summable (\<lambda>k. f k \<omega>)" unfolding f_def by (rule geometric_tail_indicator(1)[OF assms])
    moreover have "norm (f k \<omega>) = f k \<omega>" for k using f0[of k \<omega>] by simp
    ultimately show ?thesis by simp
  qed
  have norm_int: "(\<integral>\<omega>. norm (f k \<omega>) \<partial>measure_pmf \<Omega>) = q^k * P k" for k
  proof -
    have "(\<integral>\<omega>. norm (f k \<omega>) \<partial>measure_pmf \<Omega>) = (\<integral>\<omega>. f k \<omega> \<partial>measure_pmf \<Omega>)"
      by (intro Bochner_Integration.integral_cong refl) (use f0[of k] in simp)
    thus ?thesis by (simp only: ef)
  qed
  have sm_int: "summable (\<lambda>k. \<integral>\<omega>. norm (f k \<omega>) \<partial>measure_pmf \<Omega>)"
    using smP by (simp only: norm_int)
  have swap: "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. \<Sum>k. f k \<omega>)
      = (\<Sum>k. measure_pmf.expectation \<Omega> (f k))"
  proof (rule integral_suminf)
    show "integrable (measure_pmf \<Omega>) (f k)" for k by (rule int_f)
    show "AE \<omega> in measure_pmf \<Omega>. summable (\<lambda>k. norm (f k \<omega>))" by (rule AE_I2) (rule sm_pt)
    show "summable (\<lambda>k. \<integral>\<omega>. norm (f k \<omega>) \<partial>measure_pmf \<Omega>)" by (rule sm_int)
  qed
  have "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. q^(reg 0 \<omega>))
      = measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (1 - q) * (\<Sum>k. f k \<omega>))"
    by (intro Bochner_Integration.integral_cong refl pt)
  also have "\<dots> = (1 - q) * measure_pmf.expectation \<Omega> (\<lambda>\<omega>. \<Sum>k. f k \<omega>)" by simp
  also have "\<dots> = (1 - q) * (\<Sum>k. q^k * P k)" by (simp only: swap ef)
  finally show "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. q^(reg 0 \<omega>))
      = (1 - q) * (\<Sum>k. q^k * (1 - (1/2)^k / real m)^n)"
    by (simp only: P_def)
qed

text \<open>
  Lemma 2 of the paper, rescaled: \<open>E[Y\<^sup>r] = (1 - 2\<^sup>-\<^sup>r) \<Sum>\<^sub>k u\<^sub>k\<^sup>r (1 - 2\<^sup>-\<^sup>k / m)\<^sup>n\<close>.
\<close>

lemma moment_series:
  assumes "0 < r"
  shows "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (Y 0 \<omega>)^r) = (1 - (1/2)^r) * occ_sum r n m"
proof -
  define q where "q = (1/2 :: real)^r"
  define P where "P k = (1 - (1/2)^k / real m)^n" for k :: nat
  have q0: "0 < q" and q1: "q < 1"
    unfolding q_def using half_power_less_one[OF assms] by simp_all
  have sm: "summable (\<lambda>k. q^k * P k)"
    unfolding P_def by (rule expectation_power_reg(1)[OF q0 q1])
  have Yr: "(Y 0 \<omega>)^r = lam^r * q^(reg 0 \<omega>)" for \<omega>
    unfolding Y_def q_def by (rule scaled_power)
  have "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (Y 0 \<omega>)^r)
      = measure_pmf.expectation \<Omega> (\<lambda>\<omega>. lam^r * q^(reg 0 \<omega>))"
    by (simp only: Yr)
  also have "\<dots> = lam^r * measure_pmf.expectation \<Omega> (\<lambda>\<omega>. q^(reg 0 \<omega>))" by simp
  also have "\<dots> = lam^r * ((1 - q) * (\<Sum>k. q^k * P k))"
    unfolding P_def by (simp only: expectation_power_reg(2)[OF q0 q1])
  finally have e1: "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (Y 0 \<omega>)^r)
      = lam^r * ((1 - q) * (\<Sum>k. q^k * P k))" .
  have tm: "(real n / real m * (1/2)^k)^r * (1 - (1/2)^k / real m)^n = lam^r * (q^k * P k)" for k
    unfolding lam_def[symmetric] q_def P_def by (simp only: scaled_power mult.assoc)
  have "occ_sum r n m = (\<Sum>k. lam^r * (q^k * P k))" by (simp only: occ_sum_def tm)
  also have "\<dots> = lam^r * (\<Sum>k. q^k * P k)" by (rule suminf_mult[OF sm])
  finally have e2: "occ_sum r n m = lam^r * (\<Sum>k. q^k * P k)" .
  show ?thesis unfolding e1 e2 q_def by (simp add: mult_ac)
qed

lemma mu_series: "mu = (1/2) * occ_sum 1 n m"
  using moment_series[of 1] by (simp add: mu_def)

lemma second_moment_series:
  "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (Y 0 \<omega>)^2) = (3/4) * occ_sum 2 n m"
proof -
  have "(1 - (1/2)^2 :: real) = 3/4" by (simp add: power2_eq_square)
  thus ?thesis using moment_series[of 2] by simp
qed

lemma sigma2_eq_moments:
  "sigma2 = measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (Y 0 \<omega>)^2) - mu^2"
proof -
  have i2: "integrable (measure_pmf \<Omega>) (\<lambda>\<omega>. (Y 0 \<omega>)^2)"
    using R.integrable_poly[of 0 2] by simp
  have "measure_pmf.variance \<Omega> (Y 0)
      = measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (Y 0 \<omega>)^2) - (measure_pmf.expectation \<Omega> (Y 0))^2"
    by (rule measure_pmf.variance_eq[OF R.integrable_Y i2])
  thus ?thesis by (simp only: sigma2_def mu_def)
qed


subsection \<open>Lemma 6: the moments for \<open>m \<ge> 16\<close> and \<open>n \<ge> 5 m\<close>\<close>

lemma moment_bounds:
  assumes "dyadic_sum_bounds" "16 \<le> m" "5 * m \<le> n"
  shows "0.721113 - 0.77 / real n \<le> mu"
    and "mu \<le> 0.721355"
    and "1.078517 - 3.468 / real n \<le> measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (Y 0 \<omega>)^2)"
    and "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (Y 0 \<omega>)^2) \<le> 1.082119"
proof -
  note b1 = occ_sum_1_bounds[OF assms]
  note b2 = occ_sum_2_bounds[OF assms]
  have h1: "x \<le> (1/2) * y" if "2 * x \<le> y" for x y :: real using that by simp
  have h2: "(1/2) * y \<le> x" if "y \<le> 2 * x" for x y :: real using that by simp
  have h3: "x \<le> (3/4) * y" if "4/3 * x \<le> y" for x y :: real using that by simp
  have h4: "(3/4) * y \<le> x" if "y \<le> 4/3 * x" for x y :: real using that by simp
  show "0.721113 - 0.77 / real n \<le> mu" unfolding mu_series by (rule h1[OF b1(1)])
  show "mu \<le> 0.721355" unfolding mu_series by (rule h2[OF b1(2)])
  show "1.078517 - 3.468 / real n \<le> measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (Y 0 \<omega>)^2)"
    unfolding second_moment_series by (rule h3[OF b2(1)])
  show "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (Y 0 \<omega>)^2) \<le> 1.082119"
    unfolding second_moment_series by (rule h4[OF b2(2)])
qed


subsection \<open>Corollary 1: constants for \<open>m \<ge> 64\<close> and \<open>n \<ge> 5 m\<close>\<close>

lemma sharp_constants:
  assumes "dyadic_sum_bounds" "64 \<le> m" "5 * m \<le> n"
  shows "0.718706 \<le> mu" and "mu \<le> 0.721355"
    and "0.5473 \<le> sigma2" and "sigma2 \<le> 0.5656"
    and "beta2 \<le> 1.095" and "c \<le> 1.872" and "kappa \<le> 2.605"
proof -
  define E2 where "E2 = measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (Y 0 \<omega>)^2)"
  have m16: "16 \<le> m" using assms(2) by simp
  note M = moment_bounds[OF assms(1) m16 assms(3), folded E2_def]
  have "320 \<le> n" using assms(2,3) by simp
  hence n320: "320 \<le> real n" by simp
  have "0.77 / real n \<le> 0.77 / 320" by (rule frac_le) (use n320 in auto)
  thus mu_lo: "0.718706 \<le> mu" using M(1) by simp
  show mu_hi: "mu \<le> 0.721355" by (rule M(2))
  have "3.468 / real n \<le> 3.468 / 320" by (rule frac_le) (use n320 in auto)
  hence E2_lo: "1.067679 \<le> E2" using M(3) by simp
  have E2_hi: "E2 \<le> 1.082119" by (rule M(4))
  have mu0: "0 \<le> mu" using mu_lo by simp
  have sq_hi: "mu^2 \<le> 0.721355^2" by (rule power_mono[OF mu_hi mu0])
  have sq_lo: "(0.718706::real)^2 \<le> mu^2" by (rule power_mono[OF mu_lo]) simp
  have s_eq: "sigma2 = E2 - mu^2" unfolding E2_def by (rule sigma2_eq_moments)
  have n1: "(0.5473::real) \<le> 1.067679 - 0.721355^2" by (approximation 30)
  have n2: "(1.082119::real) - 0.718706^2 \<le> 0.5656" by (approximation 30)
  show s_lo: "0.5473 \<le> sigma2" unfolding s_eq using E2_lo sq_hi n1 by linarith
  show s_hi: "sigma2 \<le> 0.5656" unfolding s_eq using E2_hi sq_lo n2 by linarith
  have "beta2 \<le> 0.5656 / 0.718706^2"
    unfolding beta2_def by (rule frac_le[OF _ s_hi _ sq_lo]) (use s_lo in auto)
  also have "\<dots> \<le> (1.095::real)" by (approximation 30)
  finally show "beta2 \<le> 1.095" .
  have c1: "2 * exp (- mu) / sigma2 \<le> 2 * exp (- 0.718706) / 0.5473"
    by (rule frac_le[OF _ _ _ s_lo]) (use mu_lo in auto)
  have c2: "2 * exp (- 0.718706) / 0.5473 + 1/11 \<le> (1.872::real)" by (approximation 30)
  have "2 * exp (- mu) / sigma2 + 1/11 \<le> 2 * exp (- 0.718706) / 0.5473 + 1/11"
    by (intro add_right_mono c1)
  hence c3: "2 * exp (- mu) / sigma2 + 1/11 \<le> 1.872" using c2 by (rule order_trans)
  show c_hi: "c \<le> 1.872" unfolding c_def by (rule max.boundedI) (simp, rule c3)
  have "kappa \<le> 1.872 / 0.718706"
    unfolding kappa_def by (rule frac_le[OF _ c_hi _ mu_lo]) (use c_ge_1 in auto)
  also have "\<dots> \<le> (2.605::real)" by (approximation 30)
  finally show "kappa \<le> 2.605" .
qed

text \<open>The first part of Corollary 1, with the constants as stated in the paper.\<close>

theorem constants_bounds:
  assumes "dyadic_sum_bounds" "64 \<le> m" "5 * m \<le> n"
  shows "0.7187 \<le> mu" and "mu \<le> 0.72136"
    and "0.5473 \<le> sigma2" and "sigma2 \<le> 0.5656"
    and "beta2 \<le> 1.095" and "kappa \<le> 2.605"
  using sharp_constants[OF assms] by simp_all

lemma power_of_two_cases:
  assumes "m = 2^p" "64 \<le> m"
  shows "m = 64 \<or> 128 \<le> m"
proof (cases "p \<le> 5")
  case True
  hence "(2::nat)^p \<le> 2^5" by (intro power_increasing) auto
  thus ?thesis using assms by simp
next
  case False
  show ?thesis
  proof (cases "p = 6")
    case True
    thus ?thesis using assms(1) by simp
  next
    case False
    hence "7 \<le> p" using \<open>\<not> p \<le> 5\<close> by simp
    hence "(2::nat)^7 \<le> 2^p" by (intro power_increasing) auto
    thus ?thesis using assms(1) by simp
  qed
qed

text \<open>The centre \<open>\<alpha>\<^sub>m n / \<mu>\<close> relative to \<open>n\<close>, with the standard constants.\<close>

theorem centre_ratio_bounds:
  assumes "dyadic_sum_bounds" "m = 2^p" "64 \<le> m" "5 * m \<le> n"
  shows "1 - 1.08 / real m - 3 / 10^4 \<le> centre (alpha_std m) / real n"
    and "centre (alpha_std m) / real n \<le> 1 + 2.6 / 10^4"
proof -
  note C = sharp_constants[OF assms(1,3,4)]
  have m16: "16 \<le> m" using assms(3) by simp
  note M = moment_bounds[OF assms(1) m16 assms(4)]
  have npos: "0 < real n" using n_pos by simp
  have mu_pos': "0 < mu" by (rule mu_pos)
  have ratio: "centre \<alpha> / real n = \<alpha> / mu" for \<alpha>
    unfolding centre_def using npos by simp
  have "(1 - 1.08 / real m - 3 / 10^4 \<le> alpha_std m / mu) \<and> (alpha_std m / mu \<le> 1 + 2.6 / 10^4)"
  proof (cases "m = 64")
    case True
    have a: "alpha_std m = 0.709" using True by (simp add: alpha_std_def)
    have "(1 - 1.08 / 64 - 3 / 10^4) * mu \<le> (1 - 1.08 / 64 - 3 / 10^4) * 0.721355"
      by (intro mult_left_mono C(2)) simp
    also have "\<dots> \<le> (0.709::real)" by simp
    finally have lo: "1 - 1.08 / 64 - 3 / 10^4 \<le> 0.709 / mu"
      using mu_pos' by (simp add: pos_le_divide_eq)
    have "(0.709::real) \<le> (1 + 2.6 / 10^4) * 0.718706" by simp
    also have "\<dots> \<le> (1 + 2.6 / 10^4) * mu" by (intro mult_left_mono C(1)) simp
    finally have hi: "0.709 / mu \<le> 1 + 2.6 / 10^4"
      using mu_pos' by (simp add: pos_divide_le_eq)
    have m_eq: "real m = 64" using True by simp
    show ?thesis unfolding a m_eq by (rule conjI[OF lo hi])
  next
    case False
    hence m128: "128 \<le> m" using power_of_two_cases[OF assms(2,3)] by simp
    define t where "t = 1 / real m"
    have mpos: "0 < real m" using m_pos by simp
    have t0: "0 < t" unfolding t_def using mpos by simp
    have t1: "t \<le> 1" unfolding t_def using m128 by simp
    have a: "alpha_std m = 0.7213 / (1 + 1.079 * t)"
      using False m128 by (simp add: alpha_std_def t_def)
    define D where "D = (1 + 1.079 * t) * mu"
    have D_pos: "0 < D" unfolding D_def using t0 mu_pos' by (intro mult_pos_pos add_pos_pos) auto
    have am: "alpha_std m / mu = 0.7213 / D" by (simp add: a D_def)
    text \<open>Lower bound.\<close>
    have "(1 - 1.08 * t - 3 / 10^4) * (1 + 1.079 * t)
        = 0.9997 + (- 0.0013237) * t + (- 1.16532) * t^2"
      by (simp add: field_simps power2_eq_square)
    also have "\<dots> \<le> 0.9997 + 0 * t + 0 * t^2" using t0 by (intro quad_le) auto
    finally have X: "(1 - 1.08 * t - 3 / 10^4) * (1 + 1.079 * t) \<le> 0.9997" by simp
    have "(1 - 1.08 * t - 3 / 10^4) * D
        = ((1 - 1.08 * t - 3 / 10^4) * (1 + 1.079 * t)) * mu"
      by (simp add: D_def mult.assoc)
    also have "\<dots> \<le> 0.9997 * mu" using mu_pos' by (intro mult_right_mono X) simp
    also have "\<dots> \<le> 0.9997 * 0.721355" by (intro mult_left_mono C(2)) simp
    also have "\<dots> \<le> (0.7213::real)" by simp
    finally have "1 - 1.08 * t - 3 / 10^4 \<le> 0.7213 / D"
      using D_pos by (simp add: pos_le_divide_eq)
    hence lo: "1 - 1.08 / real m - 3 / 10^4 \<le> alpha_std m / mu"
      by (simp add: am t_def)
    text \<open>Upper bound.\<close>
    have "5 * real m \<le> real n" using assms(4) by (metis of_nat_mono of_nat_mult of_nat_numeral)
    hence "0.77 / real n \<le> 0.77 / (5 * real m)" using mpos by (intro frac_le) auto
    also have "\<dots> = 0.154 * t" by (simp add: t_def)
    finally have mu_t: "0.721113 - 0.154 * t \<le> mu" using M(1) by simp
    have "(1 + 1.079 * t) * (0.721113 - 0.154 * t)
        = 0.721113 + 0.624080927 * t + (- 0.166166) * t^2"
      by (simp add: field_simps power2_eq_square)
    moreover have "0 \<le> 0.624080927 * t + (- 0.166166) * t^2"
    proof -
      have "t^2 \<le> t" using t0 t1 by (simp add: power2_eq_square mult_left_le)
      thus ?thesis using t0 by simp
    qed
    ultimately have Y: "0.721113 \<le> (1 + 1.079 * t) * (0.721113 - 0.154 * t)" by simp
    have "(0.7213::real) \<le> (1 + 2.6 / 10^4) * 0.721113" by simp
    also have "\<dots> \<le> (1 + 2.6 / 10^4) * ((1 + 1.079 * t) * (0.721113 - 0.154 * t))"
      by (intro mult_left_mono Y) simp
    also have "\<dots> \<le> (1 + 2.6 / 10^4) * D"
      unfolding D_def using t0 by (intro mult_left_mono mu_t) auto
    finally have "0.7213 / D \<le> 1 + 2.6 / 10^4"
      using D_pos by (simp add: pos_divide_le_eq)
    hence hi: "alpha_std m / mu \<le> 1 + 2.6 / 10^4" by (simp add: am)
    show ?thesis using lo hi by simp
  qed
  thus "1 - 1.08 / real m - 3 / 10^4 \<le> centre (alpha_std m) / real n"
    and "centre (alpha_std m) / real n \<le> 1 + 2.6 / 10^4"
    by (simp_all only: ratio)
qed


subsection \<open>Corollary 2: a two-sided bound about \<open>n\<close>\<close>

theorem raw_estimator_two_sided:
  fixes \<epsilon> b :: real
  assumes L5: "dyadic_sum_bounds"
    and m2: "m = 2^p" and m64: "64 \<le> m" and n5: "5 * m \<le> n"
    and b: "b = 1.08 / real m + 3 / 10^4"
    and eps: "b \<le> \<epsilon>" "\<epsilon> < 1"
  shows "measure_pmf.prob \<Omega> {\<omega>. \<epsilon> * real n \<le> \<bar>raw_est (alpha_std m) \<omega> - real n\<bar>}
       \<le> 2 * exp (- (real m * (\<epsilon> - b)^2 / (2.2 * (1 + 1.2 * \<epsilon>)^2)))"
proof -
  define \<alpha> where "\<alpha> = alpha_std m"
  define bp :: real where "bp = 2.6 / 10^4"
  define B where "B = exp (- (real m * (\<epsilon> - b)^2 / (2.2 * (1 + 1.2 * \<epsilon>)^2)))"
  note C = sharp_constants[OF L5 m64 n5]
  note R = centre_ratio_bounds[OF L5 m2 m64 n5, folded \<alpha>_def]
  have npos: "0 < real n" using n_pos by simp
  have mpos: "0 < real m" using m_pos by simp
  have \<alpha>_pos: "0 < \<alpha>" unfolding \<alpha>_def by (rule alpha_std_pos)
  have b_gt: "bp < b" unfolding b bp_def using mpos by (simp add: add_pos_pos)
  have b_pos: "0 < b" using b_gt by (simp add: bp_def)
  have cen_lo: "(1 - b) * real n \<le> centre \<alpha>"
  proof -
    have "1 - b \<le> centre \<alpha> / real n" using R(1) by (simp add: b)
    thus ?thesis using npos by (simp add: pos_le_divide_eq)
  qed
  have cen_hi: "centre \<alpha> \<le> (1 + bp) * real n"
  proof -
    have "centre \<alpha> / real n \<le> 1 + bp" using R(2) by (simp add: bp_def)
    thus ?thesis using npos by (simp add: pos_divide_le_eq)
  qed

  text \<open>Overestimation.\<close>
  define e0 where "e0 = (\<epsilon> - bp) / (1 + bp)"
  have bp_pos: "0 < bp" unfolding bp_def by simp
  have e0_pos: "0 < e0" unfolding e0_def using b_gt eps(1) bp_pos by simp
  have e0_eq: "(1 + e0) * (1 + bp) = 1 + \<epsilon>"
    unfolding e0_def using bp_pos by (simp add: field_simps)
  have up_sub: "{\<omega>. (1 + \<epsilon>) * real n \<le> raw_est \<alpha> \<omega>} \<subseteq> {\<omega>. (1 + e0) * centre \<alpha> \<le> raw_est \<alpha> \<omega>}"
  proof
    fix \<omega> assume "\<omega> \<in> {\<omega>. (1 + \<epsilon>) * real n \<le> raw_est \<alpha> \<omega>}"
    hence h: "(1 + \<epsilon>) * real n \<le> raw_est \<alpha> \<omega>" by simp
    have "(1 + e0) * centre \<alpha> \<le> (1 + e0) * ((1 + bp) * real n)"
      using e0_pos by (intro mult_left_mono cen_hi) simp
    also have "\<dots> = (1 + \<epsilon>) * real n" by (simp only: mult.assoc[symmetric] e0_eq)
    finally show "\<omega> \<in> {\<omega>. (1 + e0) * centre \<alpha> \<le> raw_est \<alpha> \<omega>}" using h by simp
  qed
  have up: "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * real n \<le> raw_est \<alpha> \<omega>} \<le> B"
  proof -
    have "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * real n \<le> raw_est \<alpha> \<omega>}
        \<le> measure_pmf.prob \<Omega> {\<omega>. (1 + e0) * centre \<alpha> \<le> raw_est \<alpha> \<omega>}"
      by (intro measure_pmf.finite_measure_mono up_sub) simp
    also have "\<dots> \<le> exp (- (real m * e0^2 / (2 * (1 + e0) * ((1 + e0) * beta2 + e0 / 3))))"
      by (rule raw_estimator_upper_tail[OF \<alpha>_pos e0_pos])
    also have "\<dots> \<le> B"
    proof -
      have "(\<epsilon> - b)^2 / (2.2 * (1 + 1.2 * \<epsilon>)^2)
          \<le> e0^2 / (2 * (1 + e0) * ((1 + e0) * beta2 + e0 / 3))"
        by (rule upper_exponent[OF beta2_pos C(5) _ eps(1)])
           (use b_gt in \<open>simp_all add: bp_def e0_def\<close>)
      hence "real m * ((\<epsilon> - b)^2 / (2.2 * (1 + 1.2 * \<epsilon>)^2))
          \<le> real m * (e0^2 / (2 * (1 + e0) * ((1 + e0) * beta2 + e0 / 3)))"
        by (intro mult_left_mono) simp_all
      thus ?thesis unfolding B_def by simp
    qed
    finally show ?thesis .
  qed

  text \<open>Underestimation.\<close>
  define \<eta> where "\<eta> = \<epsilon> - b"
  have eta0: "0 \<le> \<eta>" unfolding \<eta>_def using eps(1) by simp
  have eta1: "\<eta> < 1" unfolding \<eta>_def using eps(2) b_pos by simp
  have low: "measure_pmf.prob \<Omega> {\<omega>. raw_est \<alpha> \<omega> \<le> (1 - \<epsilon>) * real n} \<le> B"
  proof (cases "\<eta> = 0")
    case True
    hence "\<epsilon> - b = 0" by (simp add: \<eta>_def)
    hence "B = 1" unfolding B_def by simp
    thus ?thesis by simp
  next
    case False
    hence eta_pos: "0 < \<eta>" using eta0 by simp
    have low_sub: "{\<omega>. raw_est \<alpha> \<omega> \<le> (1 - \<epsilon>) * real n} \<subseteq> {\<omega>. raw_est \<alpha> \<omega> \<le> (1 - \<eta>) * centre \<alpha>}"
    proof
      fix \<omega> assume "\<omega> \<in> {\<omega>. raw_est \<alpha> \<omega> \<le> (1 - \<epsilon>) * real n}"
      hence h: "raw_est \<alpha> \<omega> \<le> (1 - \<epsilon>) * real n" by simp
      have "1 - \<epsilon> \<le> (1 - \<eta>) * (1 - b)"
      proof -
        have "(1 - \<eta>) * (1 - b) = (1 - \<epsilon>) + \<eta> * b" by (simp add: \<eta>_def algebra_simps)
        moreover have "0 \<le> \<eta> * b" using eta0 b_pos by simp
        ultimately show ?thesis by simp
      qed
      hence "(1 - \<epsilon>) * real n \<le> (1 - \<eta>) * (1 - b) * real n"
        using npos by (intro mult_right_mono) simp_all
      also have "\<dots> = (1 - \<eta>) * ((1 - b) * real n)" by (simp only: mult.assoc)
      also have "\<dots> \<le> (1 - \<eta>) * centre \<alpha>"
        using eta1 by (intro mult_left_mono cen_lo) simp
      finally show "\<omega> \<in> {\<omega>. raw_est \<alpha> \<omega> \<le> (1 - \<eta>) * centre \<alpha>}" using h by simp
    qed
    have "measure_pmf.prob \<Omega> {\<omega>. raw_est \<alpha> \<omega> \<le> (1 - \<epsilon>) * real n}
        \<le> measure_pmf.prob \<Omega> {\<omega>. raw_est \<alpha> \<omega> \<le> (1 - \<eta>) * centre \<alpha>}"
      by (intro measure_pmf.finite_measure_mono low_sub) simp
    also have "\<dots> \<le> exp (- (real m * \<eta>^2 / (2 * (1 - \<eta>) * ((1 - \<eta>) * beta2 + kappa * \<eta>))))"
      by (rule raw_estimator_lower_tail[OF \<alpha>_pos eta_pos eta1])
    also have "\<dots> \<le> B"
    proof -
      have "\<eta> \<le> \<epsilon>" unfolding \<eta>_def using b_pos by simp
      hence "\<eta>^2 / (2.2 * (1 + 1.2 * \<epsilon>)^2)
          \<le> \<eta>^2 / (2 * (1 - \<eta>) * ((1 - \<eta>) * beta2 + kappa * \<eta>))"
        by (intro lower_exponent[OF beta2_pos C(5) kappa_pos C(7) eta_pos eta1])
      hence "real m * (\<eta>^2 / (2.2 * (1 + 1.2 * \<epsilon>)^2))
          \<le> real m * (\<eta>^2 / (2 * (1 - \<eta>) * ((1 - \<eta>) * beta2 + kappa * \<eta>)))"
        by (intro mult_left_mono) simp_all
      thus ?thesis unfolding B_def \<eta>_def by simp
    qed
    finally show ?thesis .
  qed

  text \<open>The union of the two events.\<close>
  have "{\<omega>. \<epsilon> * real n \<le> \<bar>raw_est \<alpha> \<omega> - real n\<bar>}
      \<subseteq> {\<omega>. (1 + \<epsilon>) * real n \<le> raw_est \<alpha> \<omega>} \<union> {\<omega>. raw_est \<alpha> \<omega> \<le> (1 - \<epsilon>) * real n}"
  proof
    fix \<omega> assume "\<omega> \<in> {\<omega>. \<epsilon> * real n \<le> \<bar>raw_est \<alpha> \<omega> - real n\<bar>}"
    hence "\<epsilon> * real n \<le> raw_est \<alpha> \<omega> - real n \<or> \<epsilon> * real n \<le> real n - raw_est \<alpha> \<omega>"
      by (auto simp: abs_if split: if_splits)
    thus "\<omega> \<in> {\<omega>. (1 + \<epsilon>) * real n \<le> raw_est \<alpha> \<omega>} \<union> {\<omega>. raw_est \<alpha> \<omega> \<le> (1 - \<epsilon>) * real n}"
      by (auto simp: algebra_simps)
  qed
  hence "measure_pmf.prob \<Omega> {\<omega>. \<epsilon> * real n \<le> \<bar>raw_est \<alpha> \<omega> - real n\<bar>}
      \<le> measure_pmf.prob \<Omega> ({\<omega>. (1 + \<epsilon>) * real n \<le> raw_est \<alpha> \<omega>}
          \<union> {\<omega>. raw_est \<alpha> \<omega> \<le> (1 - \<epsilon>) * real n})"
    by (intro measure_pmf.finite_measure_mono) simp_all
  also have "\<dots> \<le> measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * real n \<le> raw_est \<alpha> \<omega>}
      + measure_pmf.prob \<Omega> {\<omega>. raw_est \<alpha> \<omega> \<le> (1 - \<epsilon>) * real n}"
    by (rule measure_Un_le) simp_all
  also have "\<dots> \<le> B + B" by (intro add_mono up low)
  finally show ?thesis by (simp add: B_def \<alpha>_def)
qed


subsection \<open>The original algorithm\<close>

text \<open>
  The original HyperLogLog algorithm returns the linear-counting estimate
  \<open>m ln (m / C\<^sub>0)\<close> in place of the raw estimate when the raw estimate is at
  most \<open>5 m / 2\<close> and the number \<open>C\<^sub>0\<close> of empty registers is positive. (This
  is the algorithm without its correction for very large cardinalities.)
  For \<open>\<epsilon> \<le> 1/2\<close> the bound of Corollary 2 holds for its output as well.

  The paper sets the linear-counting estimate to \<open>+\<infinity>\<close> when no register is
  empty. Here \<open>linear_count\<close> is real-valued and its value in that case has
  no meaning; the algorithm never returns it, because it switches only when
  some register is empty.
\<close>

definition empty_registers :: "(nat \<Rightarrow> nat \<times> nat) \<Rightarrow> nat" where
  "empty_registers \<omega> = card {j. j < m \<and> reg j \<omega> = 0}"

definition linear_count :: "(nat \<Rightarrow> nat \<times> nat) \<Rightarrow> real" where
  "linear_count \<omega> = real m * ln (real m / real (empty_registers \<omega>))"

definition original_est :: "real \<Rightarrow> (nat \<Rightarrow> nat \<times> nat) \<Rightarrow> real" where
  "original_est \<alpha> \<omega> = (if raw_est \<alpha> \<omega> \<le> 5 * real m / 2 \<and> 0 < empty_registers \<omega>
     then linear_count \<omega> else raw_est \<alpha> \<omega>)"

theorem original_estimator_two_sided:
  fixes \<epsilon> b :: real
  assumes L5: "dyadic_sum_bounds"
    and m2: "m = 2^p" and m64: "64 \<le> m" and n5: "5 * m \<le> n"
    and b: "b = 1.08 / real m + 3 / 10^4"
    and eps: "b \<le> \<epsilon>" "\<epsilon> \<le> 1/2"
  shows "measure_pmf.prob \<Omega> {\<omega>. \<epsilon> * real n \<le> \<bar>original_est (alpha_std m) \<omega> - real n\<bar>}
       \<le> 2 * exp (- (real m * (\<epsilon> - b)^2 / (2.2 * (1 + 1.2 * \<epsilon>)^2)))"
proof -
  define \<alpha> where "\<alpha> = alpha_std m"
  have eps1: "\<epsilon> < 1" using eps(2) by simp
  have n5': "5 * real m \<le> real n" using n5 by (metis of_nat_mono of_nat_mult of_nat_numeral)
  have sub: "{\<omega>. \<epsilon> * real n \<le> \<bar>original_est \<alpha> \<omega> - real n\<bar>}
      \<subseteq> {\<omega>. \<epsilon> * real n \<le> \<bar>raw_est \<alpha> \<omega> - real n\<bar>}"
  proof
    fix \<omega> assume h: "\<omega> \<in> {\<omega>. \<epsilon> * real n \<le> \<bar>original_est \<alpha> \<omega> - real n\<bar>}"
    show "\<omega> \<in> {\<omega>. \<epsilon> * real n \<le> \<bar>raw_est \<alpha> \<omega> - real n\<bar>}"
    proof (cases "raw_est \<alpha> \<omega> \<le> 5 * real m / 2 \<and> 0 < empty_registers \<omega>")
      case True
      hence "raw_est \<alpha> \<omega> \<le> real n / 2" using n5' by simp
      moreover have "\<epsilon> * real n \<le> (1/2) * real n" by (intro mult_right_mono eps(2)) simp
      ultimately have "\<epsilon> * real n \<le> real n - raw_est \<alpha> \<omega>" by simp
      hence "\<epsilon> * real n \<le> \<bar>raw_est \<alpha> \<omega> - real n\<bar>" by linarith
      thus ?thesis by simp
    next
      case False
      hence "original_est \<alpha> \<omega> = raw_est \<alpha> \<omega>"
        unfolding original_est_def by (simp only: if_False)
      thus ?thesis using h by simp
    qed
  qed
  have "measure_pmf.prob \<Omega> {\<omega>. \<epsilon> * real n \<le> \<bar>original_est \<alpha> \<omega> - real n\<bar>}
      \<le> measure_pmf.prob \<Omega> {\<omega>. \<epsilon> * real n \<le> \<bar>raw_est \<alpha> \<omega> - real n\<bar>}"
    by (intro measure_pmf.finite_measure_mono sub) simp
  also have "\<dots> \<le> 2 * exp (- (real m * (\<epsilon> - b)^2 / (2.2 * (1 + 1.2 * \<epsilon>)^2)))"
    unfolding \<alpha>_def by (rule raw_estimator_two_sided[OF L5 m2 m64 n5 b eps(1) eps1])
  finally show ?thesis by (simp only: \<alpha>_def)
qed

end

end
