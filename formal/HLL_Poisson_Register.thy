section \<open>One register of the Poisson model, and sums of independent summands\<close>

text \<open>
  In the Poisson model the registers are independent, so a sum over the
  registers is a sum of independent identically distributed terms. This
  theory provides what the analysis of Ertl's estimator needs about such
  sums and about one term:

  \<^item> Bernstein bounds for both tails of a sum of independent copies of one
    summand, from the moment generating function bounds of Lemma 4;
  \<^item> the moments of \<open>2\<^sup>-\<^sup>M\<close> for one register \<open>M\<close> of the Poisson model in
    terms of the dyadic sums \<open>G\<^sub>r\<close>, the probability that the register is
    empty, and the exponential domination of its rescaled weight
    (Lemma 8 (a) of the paper).
\<close>

theory HLL_Poisson_Register
  imports HLL_Poisson HLL_Corollaries
begin

subsection \<open>Bernstein bounds for independent copies of one summand\<close>

context one_summand
begin

lemma exp_sum_centred:
  fixes m :: nat
  shows "exp (t * (\<Sum>j<m. (Y (v j) - mu))) = (\<Prod>j<m. exp (t * (Y (v j) - mu)))"
  by (simp add: sum_distrib_left exp_sum)

lemma integrable_exp_iid:
  fixes m :: nat
  shows "integrable (measure_pmf (prod_pmf {..<m} (\<lambda>_. p)))
     (\<lambda>v. exp (t * (\<Sum>j<m. (Y (v j) - mu))))"
  unfolding exp_sum_centred
  by (rule integrable_prod_Pi_pmf[of "{..<m}" "\<lambda>_. p" "\<lambda>_ \<omega>. exp (t * (Y \<omega> - mu))"]) auto

text \<open>By independence the moment generating function of the sum is a power.\<close>

lemma mgf_iid:
  fixes m :: nat
  shows "measure_pmf.expectation (prod_pmf {..<m} (\<lambda>_. p)) (\<lambda>v. exp (t * (\<Sum>j<m. (Y (v j) - mu))))
     = (measure_pmf.expectation p (\<lambda>\<omega>. exp (t * (Y \<omega> - mu))))^m"
proof -
  have "measure_pmf.expectation (prod_pmf {..<m} (\<lambda>_. p))
          (\<lambda>v. \<Prod>j\<in>{..<m}. exp (t * (Y (v j) - mu)))
      = (\<Prod>j\<in>{..<m}. measure_pmf.expectation p (\<lambda>\<omega>. exp (t * (Y \<omega> - mu))))"
    by (rule expectation_prod_Pi_pmf[of "{..<m}" "\<lambda>_. p" "\<lambda>_ \<omega>. exp (t * (Y \<omega> - mu))"])
       auto
  thus ?thesis unfolding exp_sum_centred by simp
qed

theorem iid_upper_tail:
  assumes dom: "exp_dominated p Y" and var_pos: "0 < var" and m: "0 < m" and x: "0 < x"
  shows "measure_pmf.prob (prod_pmf {..<m} (\<lambda>_. p)) {v. x \<le> (\<Sum>j<m. Y (v j)) - real m * mu}
       \<le> exp (- (x^2) / (2 * (real m * var + c * x)))"
proof -
  let ?P = "prod_pmf {..<m} (\<lambda>_. p)"
  define S where "S v = (\<Sum>j<m. (Y (v j) - mu))" for v :: "nat \<Rightarrow> 'a"
  have S_eq: "S v = (\<Sum>j<m. Y (v j)) - real m * mu" for v
    by (simp add: S_def sum_subtractf)
  have V: "0 < real m * var" using m var_pos by simp
  have c_pos: "0 < c" using c_ge_1 by simp
  have "measure_pmf.prob ?P {v. x \<le> S v} \<le> exp (- (x^2) / (2 * (real m * var + c * x)))"
  proof (rule bernstein_from_mgf[OF V c_pos x])
    fix s :: real
    show "integrable (measure_pmf ?P) (\<lambda>v. exp (s * S v))"
      unfolding S_def by (rule integrable_exp_iid)
    assume s: "0 \<le> s" "s < 1 / c"
    have "measure_pmf.expectation p (\<lambda>\<omega>. exp (s * (Y \<omega> - mu)))
        \<le> exp (var * s^2 / (2 * (1 - c * s)))"
      by (rule mgf_right[OF dom var_pos s])
    moreover have "0 \<le> measure_pmf.expectation p (\<lambda>\<omega>. exp (s * (Y \<omega> - mu)))"
      by (intro integral_nonneg_AE) simp
    ultimately have "(measure_pmf.expectation p (\<lambda>\<omega>. exp (s * (Y \<omega> - mu))))^m
        \<le> (exp (var * s^2 / (2 * (1 - c * s))))^m"
      by (intro power_mono)
    also have "\<dots> = exp (real m * var * s^2 / (2 * (1 - c * s)))"
      by (simp add: exp_of_nat_mult[symmetric] mult.assoc)
    finally show "measure_pmf.expectation ?P (\<lambda>v. exp (s * S v))
        \<le> exp (real m * var * s^2 / (2 * (1 - c * s)))"
      unfolding S_def mgf_iid .
  qed
  thus ?thesis by (simp only: S_eq)
qed

theorem iid_lower_tail:
  assumes mu_pos: "0 < mu" and var_pos: "0 < var" and m: "0 < m" and x: "0 < x"
  shows "measure_pmf.prob (prod_pmf {..<m} (\<lambda>_. p)) {v. (\<Sum>j<m. Y (v j)) - real m * mu \<le> - x}
       \<le> exp (- (x^2) / (2 * (real m * var + mu / 3 * x)))"
proof -
  let ?P = "prod_pmf {..<m} (\<lambda>_. p)"
  define S where "S v = (\<Sum>j<m. (Y (v j) - mu))" for v :: "nat \<Rightarrow> 'a"
  have S_eq: "S v = (\<Sum>j<m. Y (v j)) - real m * mu" for v
    by (simp add: S_def sum_subtractf)
  have V: "0 < real m * var" using m var_pos by simp
  have c3: "0 < mu / 3" using mu_pos by simp
  have "measure_pmf.prob ?P {v. x \<le> - S v} \<le> exp (- (x^2) / (2 * (real m * var + mu / 3 * x)))"
  proof (rule bernstein_from_mgf[OF V c3 x])
    fix s :: real
    have fe: "(\<lambda>v. exp (s * - S v)) = (\<lambda>v. exp ((- s) * (\<Sum>j<m. (Y (v j) - mu))))"
      by (simp add: S_def)
    show "integrable (measure_pmf ?P) (\<lambda>v. exp (s * - S v))"
      unfolding fe by (rule integrable_exp_iid)
    assume s: "0 \<le> s" "s < 1 / (mu / 3)"
    hence s3: "s * mu < 3" using mu_pos by (simp add: field_simps)
    have "measure_pmf.expectation p (\<lambda>\<omega>. exp (- s * (Y \<omega> - mu)))
        \<le> exp (var * s^2 / (2 * (1 - (mu / 3) * s)))"
      by (rule mgf_left[OF s(1) s3 mu_pos])
    moreover have "0 \<le> measure_pmf.expectation p (\<lambda>\<omega>. exp (- s * (Y \<omega> - mu)))"
      by (intro integral_nonneg_AE) simp
    ultimately have "(measure_pmf.expectation p (\<lambda>\<omega>. exp (- s * (Y \<omega> - mu))))^m
        \<le> (exp (var * s^2 / (2 * (1 - (mu / 3) * s))))^m"
      by (intro power_mono)
    also have "\<dots> = exp (real m * var * s^2 / (2 * (1 - mu / 3 * s)))"
      by (simp add: exp_of_nat_mult[symmetric] mult.assoc)
    finally show "measure_pmf.expectation ?P (\<lambda>v. exp (s * - S v))
        \<le> exp (real m * var * s^2 / (2 * (1 - mu / 3 * s)))"
      unfolding fe mgf_iid .
  qed
  moreover have "{v. (\<Sum>j<m. Y (v j)) - real m * mu \<le> - x} = {v. x \<le> - S v}"
    by (auto simp: S_eq)
  ultimately show ?thesis by simp
qed

text \<open>Positivity of the mean and of the variance.\<close>

lemma mu_pos_if:
  assumes "\<And>\<omega>. \<omega> \<in> set_pmf p \<Longrightarrow> 0 < Y \<omega>"
  shows "0 < mu"
proof (rule ccontr)
  assume "\<not> 0 < mu"
  hence "measure_pmf.expectation p Y = 0" using mu_nonneg by (simp add: mu_def)
  hence "AE \<omega> in measure_pmf p. Y \<omega> = 0"
    by (subst (asm) integral_nonneg_eq_0_iff_AE) (auto simp: AE_measure_pmf_iff Y_nonneg)
  moreover obtain \<omega> where "\<omega> \<in> set_pmf p" using set_pmf_not_empty by fast
  ultimately have "Y \<omega> = 0" "\<omega> \<in> set_pmf p" by (simp_all add: AE_measure_pmf_iff)
  thus False using assms[of \<omega>] by simp
qed

lemma var_pos_if:
  assumes "a \<in> set_pmf p" "b \<in> set_pmf p" "Y a \<noteq> Y b"
  shows "0 < var"
proof (rule ccontr)
  assume "\<not> 0 < var"
  hence "var = 0" using var_nonneg by linarith
  hence "measure_pmf.expectation p (\<lambda>\<omega>. (Y \<omega> - mu)^2) = 0"
    by (simp only: var_def)
  hence "AE \<omega> in measure_pmf p. (Y \<omega> - mu)^2 = 0"
    using integrable_poly[of mu 2] by (subst (asm) integral_nonneg_eq_0_iff_AE) auto
  hence "Y a = mu" "Y b = mu" using assms(1,2) by (simp_all add: AE_measure_pmf_iff)
  thus False using assms(3) by simp
qed

lemma var_eq: "var = measure_pmf.expectation p (\<lambda>\<omega>. (Y \<omega>)^2) - mu^2"
proof -
  have i2: "integrable (measure_pmf p) (\<lambda>\<omega>. (Y \<omega>)^2)"
    using integrable_poly[of 0 2] by simp
  have "measure_pmf.variance p Y
      = measure_pmf.expectation p (\<lambda>\<omega>. (Y \<omega>)^2) - (measure_pmf.expectation p Y)^2"
    by (rule measure_pmf.variance_eq[OF integrable_Y i2])
  thus ?thesis by (simp only: var_def mu_def)
qed

end

lemma exp_dominated_mono:
  assumes "exp_dominated p Y" "\<And>\<omega>. Y' \<omega> \<le> Y \<omega>"
  shows "exp_dominated p Y'"
  unfolding exp_dominated_def
proof (intro allI impI)
  fix u :: real assume u: "0 \<le> u"
  have "measure_pmf.prob p {\<omega>. u \<le> Y' \<omega>} \<le> measure_pmf.prob p {\<omega>. u \<le> Y \<omega>}"
  proof (intro measure_pmf.finite_measure_mono subsetI)
    fix \<omega> assume "\<omega> \<in> {\<omega>. u \<le> Y' \<omega>}"
    thus "\<omega> \<in> {\<omega>. u \<le> Y \<omega>}" using assms(2)[of \<omega>] by simp
  qed simp
  also have "\<dots> \<le> exp (- u)" using assms(1) u unfolding exp_dominated_def by blast
  finally show "measure_pmf.prob p {\<omega>. u \<le> Y' \<omega>} \<le> exp (- u)" .
qed


subsection \<open>The moments of a power of one half\<close>

text \<open>Summation by parts for a law on the natural numbers (as in Lemma 2).\<close>

lemma nat_pmf_power_expectation:
  fixes p :: "nat pmf" and q :: real
  assumes "0 < q" "q < 1"
  shows "summable (\<lambda>k. q^k * measure_pmf.prob p {..k})"
    and "measure_pmf.expectation p (\<lambda>M. q^M) = (1 - q) * (\<Sum>k. q^k * measure_pmf.prob p {..k})"
proof -
  define P where "P k = measure_pmf.prob p {..k}" for k :: nat
  define f where "f k M = q^k * (of_bool (M \<le> k) :: real)" for k M :: nat
  have P0: "0 \<le> P k" and P1: "P k \<le> 1" for k unfolding P_def by simp_all
  have qk0: "0 \<le> q^k" and qk1: "q^k \<le> 1" for k
    using assms by (simp_all add: power_le_one)
  have f0: "0 \<le> f k M" for k M unfolding f_def using qk0[of k] by simp
  have f1: "f k M \<le> 1" for k M
    unfolding f_def using qk0[of k] qk1[of k] by (cases "M \<le> k") auto
  have int_f: "integrable (measure_pmf p) (f k)" for k
  proof (rule measure_pmf.integrable_const_bound[where B = 1])
    show "AE M in measure_pmf p. norm (f k M) \<le> 1"
      using f0[of k] f1[of k] by (intro AE_I2) simp
  qed simp
  have ef: "measure_pmf.expectation p (f k) = q^k * P k" for k
  proof -
    have "f k = (\<lambda>M. q^k * indicator {..k} M)"
      by (rule ext) (simp add: f_def indicator_def)
    hence "measure_pmf.expectation p (f k) = q^k * measure_pmf.prob p {..k}" by simp
    thus ?thesis by (simp only: P_def)
  qed
  have qn: "norm q < 1" using assms by simp
  have smP: "summable (\<lambda>k. q^k * P k)"
  proof (rule summable_comparison_test'[where N = 0])
    show "summable (\<lambda>k. q^k)" by (rule summable_geometric[OF qn])
    fix k :: nat
    have "q^k * P k \<le> q^k * 1" using qk0[of k] P1[of k] by (intro mult_left_mono) auto
    thus "norm (q^k * P k) \<le> q^k" using qk0[of k] P0[of k] by simp
  qed
  thus "summable (\<lambda>k. q^k * measure_pmf.prob p {..k})" by (simp only: P_def)
  have pt: "q^M = (1 - q) * (\<Sum>k. f k M)" for M
    unfolding f_def by (rule geometric_tail_indicator(2)[OF assms])
  have sm_pt: "summable (\<lambda>k. norm (f k M))" for M
  proof -
    have "summable (\<lambda>k. f k M)" unfolding f_def by (rule geometric_tail_indicator(1)[OF assms])
    moreover have "norm (f k M) = f k M" for k using f0[of k M] by simp
    ultimately show ?thesis by simp
  qed
  have norm_int: "(\<integral>M. norm (f k M) \<partial>measure_pmf p) = q^k * P k" for k
  proof -
    have "(\<integral>M. norm (f k M) \<partial>measure_pmf p) = (\<integral>M. f k M \<partial>measure_pmf p)"
      by (intro Bochner_Integration.integral_cong refl) (use f0[of k] in simp)
    thus ?thesis by (simp only: ef)
  qed
  have sm_int: "summable (\<lambda>k. \<integral>M. norm (f k M) \<partial>measure_pmf p)"
    using smP by (simp only: norm_int)
  have swap: "measure_pmf.expectation p (\<lambda>M. \<Sum>k. f k M)
      = (\<Sum>k. measure_pmf.expectation p (f k))"
  proof (rule integral_suminf)
    show "integrable (measure_pmf p) (f k)" for k by (rule int_f)
    show "AE M in measure_pmf p. summable (\<lambda>k. norm (f k M))" by (rule AE_I2) (rule sm_pt)
    show "summable (\<lambda>k. \<integral>M. norm (f k M) \<partial>measure_pmf p)" by (rule sm_int)
  qed
  have "measure_pmf.expectation p (\<lambda>M. q^M)
      = measure_pmf.expectation p (\<lambda>M. (1 - q) * (\<Sum>k. f k M))"
    by (intro Bochner_Integration.integral_cong refl pt)
  also have "\<dots> = (1 - q) * measure_pmf.expectation p (\<lambda>M. \<Sum>k. f k M)" by simp
  also have "\<dots> = (1 - q) * (\<Sum>k. q^k * P k)" by (simp only: swap ef)
  finally show "measure_pmf.expectation p (\<lambda>M. q^M)
      = (1 - q) * (\<Sum>k. q^k * measure_pmf.prob p {..k})"
    by (simp only: P_def)
qed


subsection \<open>One register of the Poisson model\<close>

text \<open>
  Lemma 8 (a) of the paper: \<open>\<nu>\<^sup>r E[2\<^sup>-\<^sup>r\<^sup>M] = (1 - 2\<^sup>-\<^sup>r) G\<^sub>r(\<nu>)\<close> for one register
  \<open>M\<close> of the Poisson model with \<open>\<nu>\<close> items per register on average.
\<close>

lemma preg_power:
  assumes \<nu>: "0 < \<nu>" and r: "0 < r"
  shows "\<nu>^r * measure_pmf.expectation (preg_pmf \<nu>) (\<lambda>M. ((1/2)^r)^M)
       = (1 - (1/2)^r) * dyadic_G r \<nu>"
proof -
  define q where "q = (1/2 :: real)^r"
  define P where "P k = measure_pmf.prob (preg_pmf \<nu>) {..k}" for k :: nat
  have q0: "0 < q" and q1: "q < 1"
    unfolding q_def using half_power_less_one[OF r] by simp_all
  have sm: "summable (\<lambda>k. q^k * P k)"
    unfolding P_def by (rule nat_pmf_power_expectation(1)[OF q0 q1])
  have Pk: "P k = exp (- (\<nu> * (1/2)^k))" for k unfolding P_def by (rule preg_cdf[OF \<nu>])
  have tm: "dterm r (\<nu> * (1/2)^k) = \<nu>^r * (q^k * P k)" for k
    unfolding dterm_def Pk q_def by (simp only: scaled_power mult.assoc)
  have "dyadic_G r \<nu> = (\<Sum>k. \<nu>^r * (q^k * P k))" by (simp only: dyadic_G_def tm)
  also have "\<dots> = \<nu>^r * (\<Sum>k. q^k * P k)" by (rule suminf_mult[OF sm])
  finally have G: "dyadic_G r \<nu> = \<nu>^r * (\<Sum>k. q^k * P k)" .
  have e: "measure_pmf.expectation (preg_pmf \<nu>) (\<lambda>M. q^M) = (1 - q) * (\<Sum>k. q^k * P k)"
    unfolding P_def by (rule nat_pmf_power_expectation(2)[OF q0 q1])
  have "\<nu>^r * measure_pmf.expectation (preg_pmf \<nu>) (\<lambda>M. q^M) = (1 - q) * dyadic_G r \<nu>"
    unfolding e G by (simp add: mult_ac)
  thus ?thesis by (simp only: q_def)
qed

lemma preg_half:
  assumes "0 < \<nu>"
  shows "measure_pmf.expectation (preg_pmf \<nu>) (\<lambda>M. (1/2)^M) = dyadic_G 1 \<nu> / (2 * \<nu>)"
proof -
  have "\<nu>^1 * measure_pmf.expectation (preg_pmf \<nu>) (\<lambda>M. ((1/2)^1)^M)
      = (1 - (1/2)^1) * dyadic_G 1 \<nu>"
    by (rule preg_power[OF assms]) simp
  hence "\<nu> * measure_pmf.expectation (preg_pmf \<nu>) (\<lambda>M. (1/2)^M) = dyadic_G 1 \<nu> / 2"
    by simp
  thus ?thesis using assms by (simp add: field_simps)
qed

lemma preg_quarter:
  assumes "0 < \<nu>"
  shows "measure_pmf.expectation (preg_pmf \<nu>) (\<lambda>M. (1/4)^M) = 3 * dyadic_G 2 \<nu> / (4 * \<nu>^2)"
proof -
  have q: "((1/2 :: real)^2) = 1/4" by (simp add: power2_eq_square)
  have "\<nu>^2 * measure_pmf.expectation (preg_pmf \<nu>) (\<lambda>M. ((1/2)^2)^M)
      = (1 - (1/2)^2) * dyadic_G 2 \<nu>"
    by (rule preg_power[OF assms]) simp
  hence "\<nu>^2 * measure_pmf.expectation (preg_pmf \<nu>) (\<lambda>M. (1/4)^M) = 3 / 4 * dyadic_G 2 \<nu>"
    unfolding q by simp
  thus ?thesis using assms by (simp add: field_simps)
qed

text \<open>The register is empty with probability \<open>e\<^sup>-\<^sup>\<nu>\<close>.\<close>

lemma preg_zero:
  assumes "0 < \<nu>"
  shows "measure_pmf.prob (preg_pmf \<nu>) {0} = exp (- \<nu>)"
  using preg_cdf[OF assms, of 0] by simp

lemma preg_zero_expectation:
  assumes "0 < \<nu>"
  shows "measure_pmf.expectation (preg_pmf \<nu>) (\<lambda>M. of_bool (M = 0)) = exp (- \<nu>)"
proof -
  have "(\<lambda>M::nat. of_bool (M = 0) :: real) = (\<lambda>M. indicator {0} M)"
    by (rule ext) (simp add: indicator_def)
  hence "measure_pmf.expectation (preg_pmf \<nu>) (\<lambda>M. of_bool (M = 0))
      = measure_pmf.prob (preg_pmf \<nu>) {0}"
    by simp
  thus ?thesis by (simp only: preg_zero[OF assms])
qed

lemma preg_support:
  assumes "0 < \<nu>"
  shows "0 \<in> set_pmf (preg_pmf \<nu>)" "1 \<in> set_pmf (preg_pmf \<nu>)"
proof -
  let ?p = "preg_pmf \<nu>"
  have p0: "pmf ?p 0 = exp (- \<nu>)"
    using preg_zero[OF assms] by (simp add: measure_pmf_single)
  thus "0 \<in> set_pmf ?p" by (simp add: set_pmf_iff)
  have "{..1::nat} = {0, 1}" by auto
  hence "measure_pmf.prob ?p {..1} = pmf ?p 0 + pmf ?p 1"
    by (simp add: measure_measure_pmf_finite)
  moreover have "measure_pmf.prob ?p {..1} = exp (- (\<nu> * (1/2)^1))" by (rule preg_cdf[OF assms])
  ultimately have "pmf ?p 1 = exp (- (\<nu> / 2)) - exp (- \<nu>)" using p0 by simp
  moreover have "exp (- \<nu>) < exp (- (\<nu> / 2))" using assms by simp
  ultimately have "0 < pmf ?p 1" by simp
  thus "1 \<in> set_pmf ?p" by (simp add: set_pmf_iff)
qed

text \<open>
  The rescaled weight \<open>\<nu> 2\<^sup>-\<^sup>M\<close> is dominated by an exponential variable
  (Lemma 3 of the paper, for the Poisson model).
\<close>

lemma preg_exp_dominated:
  assumes "0 < \<nu>"
  shows "exp_dominated (preg_pmf \<nu>) (\<lambda>M. \<nu> * (1/2)^M)"
  unfolding exp_dominated_def
proof (intro allI impI)
  fix u :: real assume u: "0 \<le> u"
  let ?S = "{M::nat. u \<le> \<nu> * (1/2)^M}"
  show "measure_pmf.prob (preg_pmf \<nu>) ?S \<le> exp (- u)"
  proof (cases "u = 0")
    case True
    thus ?thesis by simp
  next
    case False
    hence up: "0 < u" using u by simp
    have "0 < u / \<nu>" using up assms by simp
    then obtain K0 where K0: "(1/2 :: real)^K0 < u / \<nu>"
      using arch_pow_inv[of "u / \<nu>" "1/2"] by auto
    have bound: "M < K0" if "M \<in> ?S" for M
    proof (rule ccontr)
      assume "\<not> M < K0"
      hence "(1/2 :: real)^M \<le> (1/2)^K0" by (intro power_decreasing) auto
      hence "\<nu> * (1/2)^M \<le> \<nu> * (1/2)^K0" using assms by simp
      also have "\<dots> < u" using K0 assms by (simp add: field_simps)
      finally show False using that by simp
    qed
    have "?S \<subseteq> {..<K0}" using bound by blast
    hence fin: "finite ?S" by (rule finite_subset) simp
    show ?thesis
    proof (cases "?S = {}")
      case True
      thus ?thesis by simp
    next
      case False
      define K where "K = Max ?S"
      have KS: "K \<in> ?S" unfolding K_def by (rule Max_in[OF fin False])
      have "?S \<subseteq> {..K}" unfolding K_def using Max_ge[OF fin] by blast
      hence "measure_pmf.prob (preg_pmf \<nu>) ?S \<le> measure_pmf.prob (preg_pmf \<nu>) {..K}"
        by (intro measure_pmf.finite_measure_mono) simp_all
      also have "\<dots> = exp (- (\<nu> * (1/2)^K))" by (rule preg_cdf[OF assms])
      also have "\<dots> \<le> exp (- u)" using KS by simp
      finally show ?thesis .
    qed
  qed
qed

end
