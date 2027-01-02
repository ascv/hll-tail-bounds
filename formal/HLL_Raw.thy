section \<open>Tail bounds for the raw estimator\<close>

text \<open>
  Theorems 1 and 2 of the paper: Bernstein-type bounds for the sum of the
  register weights, and the resulting bounds for the raw HyperLogLog
  estimator about its centre, for every number of items and of registers.
\<close>

theory HLL_Raw
  imports HLL_Model
begin

context hll
begin

subsection \<open>The statistic and the constants\<close>

text \<open>The sum of the register weights and the raw estimator with normalising constant \<open>\<alpha>\<close>.\<close>

definition Z :: "(nat \<Rightarrow> nat \<times> nat) \<Rightarrow> real" where
  "Z \<omega> = (\<Sum>j<m. (1/2)^(reg j \<omega>))"

definition raw_est :: "real \<Rightarrow> (nat \<Rightarrow> nat \<times> nat) \<Rightarrow> real" where
  "raw_est \<alpha> \<omega> = \<alpha> * (real m)^2 / Z \<omega>"

text \<open>
  The mean and the variance of the rescaled weight of one register, and the
  constants built from them (Section 2.2 of the paper).
\<close>

definition mu :: real where
  "mu = measure_pmf.expectation \<Omega> (Y 0)"

definition sigma2 :: real where
  "sigma2 = measure_pmf.variance \<Omega> (Y 0)"

definition beta2 :: real where
  "beta2 = sigma2 / mu^2"

definition c :: real where
  "c = max 1 (2 * exp (- mu) / sigma2 + 1/11)"

definition kappa :: real where
  "kappa = c / mu"

text \<open>The centre: the value of the estimator when \<open>Z\<close> is replaced by its mean.\<close>

definition centre :: "real \<Rightarrow> real" where
  "centre \<alpha> = \<alpha> * real n / mu"


subsection \<open>One register\<close>

lemma summand: "one_summand \<Omega> (Y j) lam"
  by unfold_locales (auto intro: less_imp_le[OF Y_pos] Y_le)

interpretation R: one_summand \<Omega> "Y 0" lam
  by (rule summand)

lemma mu_eq: "R.mu = mu" by (simp add: R.mu_def mu_def)
lemma sigma2_eq: "R.var = sigma2" by (simp add: R.var_def sigma2_def R.mu_def)
lemma c_eq: "R.c = c" by (simp add: R.c_def c_def mu_eq sigma2_eq)

text \<open>
  The second sentence of Lemma 3 of the paper: the rescaled weight of a
  register has mean at most \<open>1\<close> and second moment at most \<open>2\<close>.
\<close>

lemma Y_moment_bounds:
  assumes "j < m"
  shows "measure_pmf.expectation \<Omega> (Y j) \<le> 1"
    and "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (Y j \<omega>)^2) \<le> 2"
proof -
  interpret S: one_summand \<Omega> "Y j" lam by (rule summand)
  note d = Y_exp_dominated[OF assms]
  show "measure_pmf.expectation \<Omega> (Y j) \<le> 1" using S.mu_le_1[OF d] by (simp add: S.mu_def)
  show "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (Y j \<omega>)^2) \<le> 2" by (rule S.second_moment_le_2[OF d])
qed

lemma mu_pos: "0 < mu"
proof (rule ccontr)
  assume "\<not> 0 < mu"
  hence "measure_pmf.expectation \<Omega> (Y 0) = 0"
    using R.mu_nonneg by (simp add: mu_eq[symmetric] R.mu_def)
  hence "AE \<omega> in measure_pmf \<Omega>. Y 0 \<omega> = 0"
    by (subst (asm) integral_nonneg_eq_0_iff_AE)
       (auto simp: AE_measure_pmf_iff intro: less_imp_le[OF Y_pos])
  moreover obtain \<omega> where "\<omega> \<in> set_pmf \<Omega>" using set_pmf_not_empty by fast
  ultimately have "Y 0 \<omega> = 0" by (simp add: AE_measure_pmf_iff)
  thus False using Y_pos[of 0 \<omega>] by simp
qed

text \<open>The variance is positive, because a register is not almost surely constant.\<close>

lemma sigma2_pos: "0 < sigma2"
proof (rule ccontr)
  assume "\<not> 0 < sigma2"
  hence "sigma2 = 0"
    using R.var_nonneg[unfolded sigma2_eq] by simp
  hence "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (Y 0 \<omega> - mu)^2) = 0"
    by (simp add: sigma2_def mu_def)
  hence "AE \<omega> in measure_pmf \<Omega>. (Y 0 \<omega> - mu)^2 = 0"
    using R.integrable_poly[of mu 2] by (subst (asm) integral_nonneg_eq_0_iff_AE) (auto simp: mu_eq)
  hence const: "Y 0 \<omega> = mu" if "\<omega> \<in> set_pmf \<Omega>" for \<omega>
    using that by (simp add: AE_measure_pmf_iff)
  obtain \<omega>0 where \<omega>0: "\<omega>0 \<in> set_pmf \<Omega>" using set_pmf_not_empty by fast
  have reg_const: "reg 0 \<omega> = reg 0 \<omega>0" if "\<omega> \<in> set_pmf \<Omega>" for \<omega>
  proof -
    have "lam * (1/2)^(reg 0 \<omega>) = lam * (1/2)^(reg 0 \<omega>0)"
      using const[OF that] const[OF \<omega>0] by (simp add: Y_def)
    hence "(1/2 :: real)^(reg 0 \<omega>) = (1/2)^(reg 0 \<omega>0)" using lam_pos by simp
    thus ?thesis by (simp add: power_one_over)
  qed
  define q where "q = measure_pmf.prob \<Omega> {\<omega>. reg 0 \<omega> \<le> 1}"
  have q_val: "q = (1 - (1/2) / real m)^n"
    unfolding q_def using prob_reg_le[OF m_pos, of 1] by simp
  have base: "0 < 1 - (1/2) / real m" "1 - (1/2) / real m < 1"
    using m_pos by (auto simp: field_simps)
  have "0 < q" unfolding q_val using base by simp
  moreover have "q < 1" unfolding q_val using base n_pos
    by (metis less_imp_le power_strict_decreasing_iff power_0 zero_less_iff_neq_zero neq0_conv power_Suc_less_one power_one_right)
  moreover have "q = 0 \<or> q = 1"
  proof (cases "reg 0 \<omega>0 \<le> 1")
    case True
    hence "AE \<omega> in measure_pmf \<Omega>. \<omega> \<in> {\<omega>. reg 0 \<omega> \<le> 1}"
      by (auto simp: AE_measure_pmf_iff reg_const)
    hence "q = 1" unfolding q_def by (subst measure_pmf.prob_eq_1) auto
    thus ?thesis ..
  next
    case False
    hence "AE \<omega> in measure_pmf \<Omega>. \<omega> \<notin> {\<omega>. reg 0 \<omega> \<le> 1}"
      by (auto simp: AE_measure_pmf_iff reg_const)
    hence "q = 0" unfolding q_def by (subst measure_pmf.prob_eq_0) auto
    thus ?thesis ..
  qed
  ultimately show False by auto
qed

lemma c_ge_1: "1 \<le> c" by (simp add: c_def)

lemma beta2_pos: "0 < beta2"
  unfolding beta2_def using sigma2_pos mu_pos by simp

lemma kappa_pos: "0 < kappa"
  unfolding kappa_def using c_ge_1 mu_pos by simp


subsection \<open>The moment generating function of the centred sum\<close>

text \<open>\<open>S = \<lambda> Z - m \<mu>\<close> is the sum of the centred rescaled weights.\<close>

definition S :: "(nat \<Rightarrow> nat \<times> nat) \<Rightarrow> real" where
  "S \<omega> = (\<Sum>j<m. (Y j \<omega> - mu))"

lemma S_eq: "S \<omega> = lam * Z \<omega> - real m * mu"
  by (simp add: S_def Z_def Y_def sum_subtractf sum_distrib_left)

lemma S_bounded: "\<bar>S \<omega>\<bar> \<le> real m * (lam + mu)"
proof -
  have "\<bar>Y j \<omega> - mu\<bar> \<le> lam + mu" for j
    using Y_pos[of j \<omega>] Y_le[of j \<omega>] mu_pos by (simp add: abs_le_iff)
  hence "\<bar>S \<omega>\<bar> \<le> (\<Sum>j<m. lam + mu)"
    unfolding S_def by (intro order_trans[OF sum_abs] sum_mono)
  thus ?thesis by simp
qed

lemma integrable_exp_S: "integrable (measure_pmf \<Omega>) (\<lambda>\<omega>. exp (t * S \<omega>))"
proof (rule measure_pmf.integrable_const_bound[where B = "exp (\<bar>t\<bar> * (real m * (lam + mu)))"])
  show "AE \<omega> in measure_pmf \<Omega>. norm (exp (t * S \<omega>)) \<le> exp (\<bar>t\<bar> * (real m * (lam + mu)))"
  proof (rule AE_I2)
    fix \<omega>
    have "t * S \<omega> \<le> \<bar>t\<bar> * \<bar>S \<omega>\<bar>" by (metis abs_ge_self abs_mult)
    also have "\<dots> \<le> \<bar>t\<bar> * (real m * (lam + mu))"
      by (intro mult_left_mono S_bounded) simp
    finally show "norm (exp (t * S \<omega>)) \<le> exp (\<bar>t\<bar> * (real m * (lam + mu)))" by simp
  qed
qed simp

text \<open>
  Negative association bounds the moment generating function of \<open>S\<close> by the
  \<open>m\<close>-th power of that of one summand, for either sign of the argument.
\<close>

lemma mgf_S_le:
  "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp (t * S \<omega>))
     \<le> (measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp (t * (Y 0 \<omega> - mu))))^m"
proof -
  define \<eta> where "\<eta> = (if 0 \<le> t then Rev else Fwd)"
  define f where "f = (\<lambda>k::nat. exp (t * (lam * (1/2)^k - mu)))"
  have f_mono: "monotone (\<le>) (\<le>\<ge>\<^bsub>\<eta>\<^esub>) f"
  proof (cases "0 \<le> t")
    case True
    have "f l \<le> f k" if "k \<le> l" for k l
    proof -
      have "(1/2 :: real)^l \<le> (1/2)^k" using that by (intro power_decreasing) auto
      hence "lam * (1/2)^l - mu \<le> lam * (1/2)^k - mu" using lam_pos by simp
      thus ?thesis unfolding f_def using True by (simp add: mult_left_mono)
    qed
    thus ?thesis using True by (simp add: \<eta>_def monotone_def)
  next
    case False
    have "f k \<le> f l" if "k \<le> l" for k l
    proof -
      have "(1/2 :: real)^l \<le> (1/2)^k" using that by (intro power_decreasing) auto
      hence "lam * (1/2)^l - mu \<le> lam * (1/2)^k - mu" using lam_pos by simp
      thus ?thesis unfolding f_def using False by (simp add: mult_left_mono_neg)
    qed
    thus ?thesis using False by (simp add: \<eta>_def monotone_def)
  qed
  have f_meas: "f \<in> borel_measurable borel"
  proof -
    have "f \<in> measurable (count_space UNIV) borel" by simp
    thus ?thesis using measurable_cong_sets sets_borel_eq_count_space by blast
  qed
  have f_Y: "f (reg j \<omega>) = exp (t * (Y j \<omega> - mu))" for j \<omega>
    by (simp add: f_def Y_def)
  have int_f: "integrable (measure_pmf \<Omega>) (\<lambda>\<omega>. f (reg j \<omega>))" for j
    unfolding f_Y by (rule one_summand.integrable_exp[OF summand])
  have "exp (t * S \<omega>) = (\<Prod>j<m. f (reg j \<omega>))" for \<omega>
    by (simp add: S_def f_Y sum_distrib_left exp_sum)
  hence "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp (t * S \<omega>))
       = measure_pmf.expectation \<Omega> (\<lambda>\<omega>. \<Prod>j<m. f (reg j \<omega>))"
    by simp
  also have "\<dots> \<le> (\<Prod>j<m. measure_pmf.expectation \<Omega> (\<lambda>\<omega>. f (reg j \<omega>)))"
    by (intro has_int_thatD(2)[OF measure_pmf.neg_assoc_imp_prod_mono[OF _ reg_neg_assoc, where \<eta> = \<eta>]]
          int_f f_mono f_meas)
       (auto simp: f_def)
  also have "\<dots> = (\<Prod>j<m. measure_pmf.expectation \<Omega> (\<lambda>\<omega>. f (reg 0 \<omega>)))"
    by (intro prod.cong refl expectation_reg_eq) simp
  also have "\<dots> = (measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp (t * (Y 0 \<omega> - mu))))^m"
    by (simp add: f_Y)
  finally show ?thesis .
qed


subsection \<open>Theorem 1: the sum of the register weights\<close>

theorem sum_upper_tail:
  assumes "0 < x"
  shows "measure_pmf.prob \<Omega> {\<omega>. x \<le> lam * Z \<omega> - real m * mu}
       \<le> exp (- (x^2) / (2 * (real m * sigma2 + c * x)))"
proof -
  have V: "0 < real m * sigma2" using m_pos sigma2_pos by simp
  have c_pos: "0 < c" using c_ge_1 by simp
  have "measure_pmf.prob \<Omega> {\<omega>. x \<le> S \<omega>} \<le> exp (- (x^2) / (2 * (real m * sigma2 + c * x)))"
  proof (rule bernstein_from_mgf[OF V c_pos assms])
    fix s :: real
    show "integrable (measure_pmf \<Omega>) (\<lambda>\<omega>. exp (s * S \<omega>))" by (rule integrable_exp_S)
    assume s: "0 \<le> s" "s < 1 / c"
    have "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp (s * (Y 0 \<omega> - mu)))
        \<le> exp (sigma2 * s^2 / (2 * (1 - c * s)))"
      using R.mgf_right[OF Y_exp_dominated[OF m_pos], of s] sigma2_pos s
      by (simp add: mu_eq sigma2_eq c_eq)
    moreover have "0 \<le> measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp (s * (Y 0 \<omega> - mu)))"
      by (intro integral_nonneg_AE) simp
    ultimately have "(measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp (s * (Y 0 \<omega> - mu))))^m
        \<le> (exp (sigma2 * s^2 / (2 * (1 - c * s))))^m"
      by (intro power_mono)
    also have "\<dots> = exp (real m * sigma2 * s^2 / (2 * (1 - c * s)))"
      by (simp add: exp_of_nat_mult[symmetric] mult.assoc)
    finally show "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp (s * S \<omega>))
        \<le> exp (real m * sigma2 * s^2 / (2 * (1 - c * s)))"
      using mgf_S_le[of s] by simp
  qed
  thus ?thesis by (simp add: S_eq)
qed

theorem sum_lower_tail:
  assumes "0 < x"
  shows "measure_pmf.prob \<Omega> {\<omega>. lam * Z \<omega> - real m * mu \<le> - x}
       \<le> exp (- (x^2) / (2 * (real m * sigma2 + mu * x / 3)))"
proof -
  have V: "0 < real m * sigma2" using m_pos sigma2_pos by simp
  have c3: "0 < mu / 3" using mu_pos by simp
  have "measure_pmf.prob \<Omega> {\<omega>. x \<le> - S \<omega>} \<le> exp (- (x^2) / (2 * (real m * sigma2 + mu / 3 * x)))"
  proof (rule bernstein_from_mgf[OF V c3 assms])
    fix s :: real
    have "integrable (measure_pmf \<Omega>) (\<lambda>\<omega>. exp ((- s) * S \<omega>))" by (rule integrable_exp_S)
    thus "integrable (measure_pmf \<Omega>) (\<lambda>\<omega>. exp (s * - S \<omega>))" by simp
    assume s: "0 \<le> s" "s < 1 / (mu / 3)"
    hence s3: "s * mu < 3" using mu_pos by (simp add: field_simps)
    have "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp (- s * (Y 0 \<omega> - mu)))
        \<le> exp (sigma2 * s^2 / (2 * (1 - (mu / 3) * s)))"
      using R.mgf_left[of s] s(1) s3 mu_pos by (simp add: mu_eq sigma2_eq)
    moreover have "0 \<le> measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp (- s * (Y 0 \<omega> - mu)))"
      by (intro integral_nonneg_AE) simp
    ultimately have "(measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp (- s * (Y 0 \<omega> - mu))))^m
        \<le> (exp (sigma2 * s^2 / (2 * (1 - (mu / 3) * s))))^m"
      by (intro power_mono)
    also have "\<dots> = exp (real m * sigma2 * s^2 / (2 * (1 - mu / 3 * s)))"
      by (simp add: exp_of_nat_mult[symmetric] mult.assoc)
    finally show "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp (s * - S \<omega>))
        \<le> exp (real m * sigma2 * s^2 / (2 * (1 - mu / 3 * s)))"
      using mgf_S_le[of "- s"] by simp
  qed
  moreover have "{\<omega>. lam * Z \<omega> - real m * mu \<le> - x} = {\<omega>. x \<le> - S \<omega>}"
    by (auto simp: S_eq)
  ultimately show ?thesis by (simp add: mult.commute)
qed


subsection \<open>Theorem 2: the raw estimator\<close>

lemma Z_pos: "0 < Z \<omega>"
  unfolding Z_def using m_pos by (intro sum_pos) auto

text \<open>The algebra that turns the exponent of Theorem 1 into that of Theorem 2.\<close>

lemma exponent_rewrite:
  fixes M mu' v d e k :: real
  assumes "0 < M" "0 < mu'" "0 < v" "0 < d" "0 < e" "0 \<le> k"
  defines "x \<equiv> M * mu' * e / d"
  shows "x^2 / (2 * (M * v + k * mu' * x)) = M * e^2 / (2 * d * (d * (v / mu'^2) + k * e))"
proof -
  have eq_den: "M * v + k * mu' * x = M * mu'^2 * (d * (v / mu'^2) + k * e) / d"
    unfolding x_def using assms by (simp add: field_simps power2_eq_square)
  have eq_x2: "x^2 = M^2 * mu'^2 * e^2 / d^2"
    unfolding x_def by (simp add: power_mult_distrib power_divide)
  have B_pos: "0 < d * (v / mu'^2) + k * e"
    using assms by (intro add_pos_nonneg mult_pos_pos divide_pos_pos) auto
  have q_pos: "0 < mu'^2" using assms by simp
  have gen: "(M^2 * q * e2 / d^2) / (2 * (M * q * B / d)) = M * e2 / (2 * d * B)"
    if "0 < q" "0 < B" for q e2 B :: real
    using that assms(1,4) by (simp add: field_simps power2_eq_square)
  show ?thesis unfolding eq_den eq_x2 by (rule gen[OF q_pos B_pos])
qed

theorem raw_estimator_upper_tail:
  assumes "0 < \<alpha>" "0 < \<epsilon>"
  shows "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * centre \<alpha> \<le> raw_est \<alpha> \<omega>}
       \<le> exp (- (real m * \<epsilon>^2 / (2 * (1 + \<epsilon>) * ((1 + \<epsilon>) * beta2 + \<epsilon> / 3))))"
proof -
  define x where "x = real m * mu * \<epsilon> / (1 + \<epsilon>)"
  have x_pos: "0 < x" unfolding x_def using assms m_pos mu_pos by simp
  have sub: "{\<omega>. (1 + \<epsilon>) * centre \<alpha> \<le> raw_est \<alpha> \<omega>} \<subseteq> {\<omega>. lam * Z \<omega> - real m * mu \<le> - x}"
  proof
    fix \<omega> assume "\<omega> \<in> {\<omega>. (1 + \<epsilon>) * centre \<alpha> \<le> raw_est \<alpha> \<omega>}"
    hence "\<alpha> * ((1 + \<epsilon>) * real n / mu) \<le> \<alpha> * ((real m)^2 / Z \<omega>)"
      by (simp add: centre_def raw_est_def mult_ac)
    hence "(1 + \<epsilon>) * real n / mu \<le> (real m)^2 / Z \<omega>"
      using assms(1) by (simp only: mult_le_cancel_left_pos)
    hence "(1 + \<epsilon>) * real n * Z \<omega> \<le> (real m)^2 * mu"
      using mu_pos Z_pos[of \<omega>] by (simp add: field_simps)
    hence "(1 + \<epsilon>) * (lam * Z \<omega>) \<le> real m * mu"
      using m_pos by (simp add: lam_def field_simps power2_eq_square)
    hence "lam * Z \<omega> \<le> real m * mu / (1 + \<epsilon>)"
      using assms(2) by (simp add: field_simps)
    also have "\<dots> = real m * mu - x"
      unfolding x_def using assms(2) by (simp add: field_simps)
    finally show "\<omega> \<in> {\<omega>. lam * Z \<omega> - real m * mu \<le> - x}" by simp
  qed
  have "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * centre \<alpha> \<le> raw_est \<alpha> \<omega>}
      \<le> measure_pmf.prob \<Omega> {\<omega>. lam * Z \<omega> - real m * mu \<le> - x}"
    by (intro measure_pmf.finite_measure_mono sub) simp
  also have "\<dots> \<le> exp (- (x^2) / (2 * (real m * sigma2 + mu * x / 3)))"
    by (rule sum_lower_tail[OF x_pos])
  also have "exp (- (x^2) / (2 * (real m * sigma2 + mu * x / 3)))
           = exp (- (real m * \<epsilon>^2 / (2 * (1 + \<epsilon>) * ((1 + \<epsilon>) * beta2 + \<epsilon> / 3))))"
  proof -
    have e: "x^2 / (2 * (real m * sigma2 + mu * x / 3))
           = real m * \<epsilon>^2 / (2 * (1 + \<epsilon>) * ((1 + \<epsilon>) * beta2 + \<epsilon> / 3))"
      using exponent_rewrite[of "real m" mu sigma2 "1 + \<epsilon>" \<epsilon> "1/3"] assms m_pos mu_pos sigma2_pos
      by (simp add: x_def beta2_def mult.commute)
    show ?thesis by (simp only: minus_divide_left[symmetric] e)
  qed
  finally show ?thesis .
qed

theorem raw_estimator_lower_tail:
  assumes "0 < \<alpha>" "0 < \<epsilon>" "\<epsilon> < 1"
  shows "measure_pmf.prob \<Omega> {\<omega>. raw_est \<alpha> \<omega> \<le> (1 - \<epsilon>) * centre \<alpha>}
       \<le> exp (- (real m * \<epsilon>^2 / (2 * (1 - \<epsilon>) * ((1 - \<epsilon>) * beta2 + kappa * \<epsilon>))))"
proof -
  define x where "x = real m * mu * \<epsilon> / (1 - \<epsilon>)"
  have x_pos: "0 < x" unfolding x_def using assms m_pos mu_pos by simp
  have sub: "{\<omega>. raw_est \<alpha> \<omega> \<le> (1 - \<epsilon>) * centre \<alpha>} \<subseteq> {\<omega>. x \<le> lam * Z \<omega> - real m * mu}"
  proof
    fix \<omega> assume "\<omega> \<in> {\<omega>. raw_est \<alpha> \<omega> \<le> (1 - \<epsilon>) * centre \<alpha>}"
    hence "\<alpha> * ((real m)^2 / Z \<omega>) \<le> \<alpha> * ((1 - \<epsilon>) * real n / mu)"
      by (simp add: centre_def raw_est_def mult_ac)
    hence "(real m)^2 / Z \<omega> \<le> (1 - \<epsilon>) * real n / mu"
      using assms(1) by (simp only: mult_le_cancel_left_pos)
    hence "(real m)^2 * mu \<le> (1 - \<epsilon>) * real n * Z \<omega>"
      using mu_pos Z_pos[of \<omega>] by (simp add: field_simps)
    hence "real m * mu \<le> (1 - \<epsilon>) * (lam * Z \<omega>)"
      using m_pos by (simp add: lam_def field_simps power2_eq_square)
    hence "real m * mu / (1 - \<epsilon>) \<le> lam * Z \<omega>"
      using assms(3) by (simp add: field_simps)
    moreover have "real m * mu / (1 - \<epsilon>) = real m * mu + x"
      unfolding x_def using assms(3) by (simp add: field_simps)
    ultimately show "\<omega> \<in> {\<omega>. x \<le> lam * Z \<omega> - real m * mu}" by simp
  qed
  have "measure_pmf.prob \<Omega> {\<omega>. raw_est \<alpha> \<omega> \<le> (1 - \<epsilon>) * centre \<alpha>}
      \<le> measure_pmf.prob \<Omega> {\<omega>. x \<le> lam * Z \<omega> - real m * mu}"
    by (intro measure_pmf.finite_measure_mono sub) simp
  also have "\<dots> \<le> exp (- (x^2) / (2 * (real m * sigma2 + c * x)))"
    by (rule sum_upper_tail[OF x_pos])
  also have "exp (- (x^2) / (2 * (real m * sigma2 + c * x)))
           = exp (- (real m * \<epsilon>^2 / (2 * (1 - \<epsilon>) * ((1 - \<epsilon>) * beta2 + kappa * \<epsilon>))))"
  proof -
    have "c = kappa * mu" unfolding kappa_def using mu_pos by simp
    hence e: "x^2 / (2 * (real m * sigma2 + c * x))
           = real m * \<epsilon>^2 / (2 * (1 - \<epsilon>) * ((1 - \<epsilon>) * beta2 + kappa * \<epsilon>))"
      using exponent_rewrite[of "real m" mu sigma2 "1 - \<epsilon>" \<epsilon> kappa] assms m_pos mu_pos sigma2_pos kappa_pos
      by (simp add: x_def beta2_def)
    show ?thesis by (simp only: minus_divide_left[symmetric] e)
  qed
  finally show ?thesis .
qed

end

end
