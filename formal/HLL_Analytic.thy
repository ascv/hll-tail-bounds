section \<open>Analytic lemmas: moment generating functions and Bernstein's bound\<close>

text \<open>
  This theory contains the parts of the proof that do not depend on the
  HyperLogLog model: elementary inequalities for the exponential function,
  the two bounds on the moment generating function of one summand
  (Lemma 4 of the paper), and the optimisation of the Chernoff bound that
  turns either of them into an inequality of Bernstein type (the
  computation in the proof of Theorem 1).
\<close>

theory HLL_Analytic
  imports "HOL-Probability.Probability"
begin

subsection \<open>Elementary inequalities for the exponential function\<close>

lemma exp_le_taylor2_nonpos:
  fixes x :: real
  assumes "x \<le> 0"
  shows "exp x \<le> 1 + x + x^2/2"
proof -
  define f where "f = (\<lambda>x::real. 1 + x + x^2/2 - exp x)"
  have "f 0 \<le> f x"
  proof (rule DERIV_nonpos_imp_nonincreasing[OF assms])
    fix y :: real
    have "(f has_real_derivative (1 + y - exp y)) (at y)"
      unfolding f_def by (auto intro!: derivative_eq_intros)
    moreover have "1 + y - exp y \<le> 0"
      using exp_ge_add_one_self[of y] by simp
    ultimately show "\<exists>d. (f has_real_derivative d) (at y) \<and> d \<le> 0"
      by blast
  qed
  thus ?thesis by (simp add: f_def)
qed

lemma exp_ge_taylor3_nonpos:
  fixes x :: real
  assumes "x \<le> 0"
  shows "1 + x + x^2/2 + x^3/6 \<le> exp x"
proof -
  define f where "f = (\<lambda>x::real. exp x - (1 + x + x^2/2 + x^3/6))"
  have "f 0 \<le> f x"
  proof (rule DERIV_nonpos_imp_nonincreasing[OF assms])
    fix y :: real
    assume "x \<le> y" "y \<le> 0"
    have "(f has_real_derivative (exp y - (1 + y + y^2/2))) (at y)"
      unfolding f_def by (auto intro!: derivative_eq_intros simp: field_simps power2_eq_square power3_eq_cube)
    moreover have "exp y - (1 + y + y^2/2) \<le> 0"
      using exp_le_taylor2_nonpos[OF \<open>y \<le> 0\<close>] by simp
    ultimately show "\<exists>d. (f has_real_derivative d) (at y) \<and> d \<le> 0"
      by blast
  qed
  thus ?thesis by (simp add: f_def)
qed

lemma exp_le_taylor4_nonpos:
  fixes x :: real
  assumes "x \<le> 0"
  shows "exp x \<le> 1 + x + x^2/2 + x^3/6 + x^4/24"
proof -
  define f where "f = (\<lambda>x::real. 1 + x + x^2/2 + x^3/6 + x^4/24 - exp x)"
  have "f 0 \<le> f x"
  proof (rule DERIV_nonpos_imp_nonincreasing[OF assms])
    fix y :: real
    assume "x \<le> y" "y \<le> 0"
    have "(f has_real_derivative (1 + y + y^2/2 + y^3/6 - exp y)) (at y)"
      unfolding f_def
      by (auto intro!: derivative_eq_intros simp: field_simps power2_eq_square power3_eq_cube power4_eq_xxxx)
    moreover have "1 + y + y^2/2 + y^3/6 - exp y \<le> 0"
      using exp_ge_taylor3_nonpos[OF \<open>y \<le> 0\<close>] by simp
    ultimately show "\<exists>d. (f has_real_derivative d) (at y) \<and> d \<le> 0"
      by blast
  qed
  thus ?thesis by (simp add: f_def)
qed

text \<open>The inequality used for the negative part in the proof of Lemma 4 (right).\<close>

lemma exp_le_quartic_nonpos:
  fixes x :: real
  assumes "x \<le> 0"
  shows "exp x \<le> 1 + x + x^2/2 + x^4/24"
proof -
  have "x * x^2 \<le> 0"
    using assms by (intro mult_nonpos_nonneg) auto
  hence "x^3 \<le> 0"
    by (simp add: power3_eq_cube power2_eq_square)
  hence "x^3 / 6 \<le> 0" by linarith
  with exp_le_taylor4_nonpos[OF assms] show ?thesis by linarith
qed

text \<open>The function \<open>\<psi>(x) = (e\<^sup>x - 1 - x) / x\<^sup>2\<close> as a power series.\<close>

lemma psi_sums:
  fixes x :: real
  assumes "x \<noteq> 0"
  shows "(\<lambda>k. x^k / fact (k+2)) sums ((exp x - 1 - x) / x^2)"
proof -
  have "(\<lambda>k. x^k /\<^sub>R fact k) sums exp x"
    by (rule exp_converges)
  hence "(\<lambda>k. x^(k+2) /\<^sub>R fact (k+2)) sums (exp x - (\<Sum>i<2. x^i /\<^sub>R fact i))"
    by (rule sums_split_initial_segment)
  hence "(\<lambda>k. x^(k+2) / fact (k+2)) sums (exp x - 1 - x)"
    by (simp add: numeral_2_eq_2 divide_inverse mult.commute diff_diff_eq)
  hence "(\<lambda>k. x^(k+2) / fact (k+2) / x^2) sums ((exp x - 1 - x) / x^2)"
    by (rule sums_divide)
  moreover have "x^(k+2) / fact (k+2) / x^2 = x^k / fact (k+2)" for k
  proof -
    have aux: "a * b / F / b = a / F" if "b \<noteq> 0" for a b F :: real
      using that by simp
    have "x^2 \<noteq> 0" using assms by simp
    show ?thesis by (simp only: power_add aux[OF \<open>x^2 \<noteq> 0\<close>])
  qed
  ultimately show ?thesis by simp
qed

lemma psi_mono:
  fixes x b :: real
  assumes "0 < x" "x \<le> b"
  shows "(exp x - 1 - x) / x^2 \<le> (exp b - 1 - b) / b^2"
proof (rule sums_le[OF _ psi_sums psi_sums])
  show "x \<noteq> 0" "b \<noteq> 0" using assms by auto
  show "x^k / fact (k+2) \<le> b^k / fact (k+2)" for k
    using assms by (intro divide_right_mono power_mono) auto
qed

text \<open>The pointwise inequality behind Bennett's bound.\<close>

lemma bennett_pointwise:
  fixes x b :: real
  assumes "0 < b" "x \<le> b"
  shows "exp x \<le> 1 + x + x^2 * ((exp b - 1 - b) / b^2)"
proof (cases "x \<le> 0")
  case True
  have "1/2 \<le> (exp b - 1 - b) / b^2"
    using exp_lower_Taylor_quadratic[of b] assms by (simp add: field_simps)
  hence "x^2 * (1/2) \<le> x^2 * ((exp b - 1 - b) / b^2)"
    by (intro mult_left_mono) auto
  moreover have "exp x \<le> 1 + x + x^2 * (1/2)"
    using exp_le_taylor2_nonpos[OF True] by simp
  ultimately show ?thesis by linarith
next
  case False
  hence "0 < x" by simp
  have "exp x = 1 + x + x^2 * ((exp x - 1 - x) / x^2)"
    using \<open>0 < x\<close> by simp
  also have "\<dots> \<le> 1 + x + x^2 * ((exp b - 1 - b) / b^2)"
    using psi_mono[OF \<open>0 < x\<close> assms(2)] by (intro add_left_mono mult_left_mono) auto
  finally show ?thesis .
qed

text \<open>The bound that turns Bennett's exponent into Bernstein's.\<close>

lemma fact_ge_2_3_pow: "2 * 3^k \<le> (fact (k+2) :: real)"
proof (induction k)
  case 0
  show ?case by (simp add: numeral_2_eq_2)
next
  case (Suc k)
  have e: "(fact (Suc k + 2) :: real) = real (k + 3) * fact (k + 2)"
    by (simp add: algebra_simps)
  have "2 * 3^(Suc k) = 3 * (2 * 3^k :: real)" by simp
  also have "\<dots> \<le> 3 * fact (k+2)" by (intro mult_left_mono Suc) simp
  also have "\<dots> \<le> real (k+3) * fact (k+2)" by (intro mult_right_mono) auto
  finally show ?case by (simp only: e)
qed

lemma exp_bernstein_bound:
  fixes t :: real
  assumes "0 \<le> t" "t < 3"
  shows "exp t - 1 - t \<le> t^2 / (2 * (1 - t/3))"
proof (cases "t = 0")
  case True
  thus ?thesis by simp
next
  case False
  hence "0 < t" using assms by simp
  have geo: "(\<lambda>k. (t/3)^k / 2) sums (1 / (1 - t/3) / 2)"
    using assms by (intro sums_divide geometric_sums) auto
  have "(exp t - 1 - t) / t^2 \<le> 1 / (1 - t/3) / 2"
  proof (rule sums_le[OF _ psi_sums geo])
    show "t \<noteq> 0" by fact
    fix k
    have "t^k / fact (k+2) \<le> t^k / (2 * 3^k)"
    proof (rule divide_left_mono)
      show "2 * 3^k \<le> (fact (k+2) :: real)" by (rule fact_ge_2_3_pow)
      show "0 \<le> t^k" using assms by simp
      show "0 < fact (k+2) * (2 * 3^k :: real)"
        by (intro mult_pos_pos fact_gt_zero) simp_all
    qed
    also have "t^k / (2 * 3^k) = (t/3)^k / 2"
      by (simp add: power_divide)
    finally show "t^k / fact (k+2) \<le> (t/3)^k / 2" .
  qed
  hence "exp t - 1 - t \<le> 1 / (1 - t/3) / 2 * t^2"
    using \<open>0 < t\<close> by (simp add: pos_divide_le_eq)
  also have "\<dots> = t^2 / (2 * (1 - t/3))"
  proof -
    have "1 / B / 2 * T = T / (2 * B)" for B T :: real by simp
    thus ?thesis .
  qed
  finally show ?thesis .
qed


subsection \<open>Expectations of functions of a tail-dominated variable\<close>

text \<open>
  The ``layer cake'' formula in the form we need: the expectation of an
  integral up to \<open>X\<close> is the integral of the integrand times the tail
  probability of \<open>X\<close>.
\<close>

lemma (in prob_space) nn_integral_layer_cake:
  fixes X :: "'a \<Rightarrow> real" and g :: "real \<Rightarrow> real"
  assumes [measurable]: "X \<in> borel_measurable M" "g \<in> borel_measurable borel"
  shows "(\<integral>\<^sup>+\<omega>. (\<integral>\<^sup>+u. ennreal (g u) * indicator {0..X \<omega>} u \<partial>lborel) \<partial>M)
       = (\<integral>\<^sup>+u. ennreal (g u) * indicator {0..} u * emeasure M {\<omega>\<in>space M. u \<le> X \<omega>} \<partial>lborel)"
proof -
  interpret P: pair_sigma_finite M lborel ..
  define h where "h = (\<lambda>p. ennreal (g (snd p)) * indicator {0..} (snd p)
      * indicator {p \<in> space (M \<Otimes>\<^sub>M lborel). snd p \<le> X (fst p)} p)"
  have h_meas: "h \<in> borel_measurable (M \<Otimes>\<^sub>M lborel)"
    unfolding h_def by measurable
  have "(\<integral>\<^sup>+\<omega>. (\<integral>\<^sup>+u. ennreal (g u) * indicator {0..X \<omega>} u \<partial>lborel) \<partial>M)
      = (\<integral>\<^sup>+\<omega>. (\<integral>\<^sup>+u. h (\<omega>, u) \<partial>lborel) \<partial>M)"
    by (intro nn_integral_cong) (auto simp: h_def indicator_def space_pair_measure)
  also have "\<dots> = (\<integral>\<^sup>+u. (\<integral>\<^sup>+\<omega>. h (\<omega>, u) \<partial>M) \<partial>lborel)"
    by (rule P.Fubini'[symmetric]) (simp add: h_meas)
  also have "\<dots> = (\<integral>\<^sup>+u. ennreal (g u) * indicator {0..} u * emeasure M {\<omega>\<in>space M. u \<le> X \<omega>} \<partial>lborel)"
  proof (intro nn_integral_cong)
    fix u :: real
    have "(\<integral>\<^sup>+\<omega>. h (\<omega>, u) \<partial>M)
        = (\<integral>\<^sup>+\<omega>. (ennreal (g u) * indicator {0..} u) * indicator {\<omega>\<in>space M. u \<le> X \<omega>} \<omega> \<partial>M)"
      by (intro nn_integral_cong) (auto simp: h_def indicator_def space_pair_measure)
    also have "\<dots> = (ennreal (g u) * indicator {0..} u) * emeasure M {\<omega>\<in>space M. u \<le> X \<omega>}"
      by (rule nn_integral_cmult_indicator) measurable
    finally show "(\<integral>\<^sup>+\<omega>. h (\<omega>, u) \<partial>M)
        = ennreal (g u) * indicator {0..} u * emeasure M {\<omega>\<in>space M. u \<le> X \<omega>}" .
  qed
  finally show ?thesis .
qed

text \<open>
  A variable is \<^emph>\<open>exponentially dominated\<close> if its tail is at most that of a
  standard exponential variable (Lemma 3 of the paper states this for the
  rescaled register weight).
\<close>

definition exp_dominated :: "'a pmf \<Rightarrow> ('a \<Rightarrow> real) \<Rightarrow> bool" where
  "exp_dominated p Y \<longleftrightarrow> (\<forall>u\<ge>0. measure_pmf.prob p {\<omega>. u \<le> Y \<omega>} \<le> exp (-u))"

text \<open>
  The remainder \<open>R(x) = e\<^sup>x - 1 - x - x\<^sup>2/2\<close> of the exponential series, evaluated
  at the positive part of \<open>s (Y - a)\<close>, has expectation at most
  \<open>e\<^sup>-\<^sup>a s\<^sup>3 / (1 - s)\<close>. In the paper this is obtained by summing the bounds
  \<open>E (Y - \<mu>)\<^sub>+\<^sup>q \<le> e\<^sup>-\<^sup>\<mu> q!\<close> over \<open>q \<ge> 3\<close>.
\<close>

lemma exp_dominated_remainder:
  fixes Y :: "'a \<Rightarrow> real"
  assumes dom: "exp_dominated p Y"
    and a: "0 \<le> a" and s: "0 \<le> s" "s < 1"
  defines "R \<equiv> (\<lambda>x::real. exp x - 1 - x - x^2/2)"
  shows "(\<integral>\<^sup>+\<omega>. ennreal (R (s * max (Y \<omega> - a) 0)) \<partial>measure_pmf p) \<le> ennreal (exp (-a) * s^3 / (1 - s))"
proof -
  define g where "g = (\<lambda>u::real. s * (exp (s * u) - 1 - s * u))"
  have g_nonneg: "0 \<le> g u" for u
  proof -
    have "1 + s * u \<le> exp (s * u)" by (rule exp_ge_add_one_self)
    hence "0 \<le> exp (s * u) - 1 - s * u" by linarith
    thus ?thesis unfolding g_def using s by (intro mult_nonneg_nonneg) auto
  qed
  have g_meas[measurable]: "g \<in> borel_measurable borel"
    unfolding g_def by measurable
  have R_deriv: "((\<lambda>u. R (s * u)) has_real_derivative g u) (at u)" for u
    unfolding R_def g_def
    by (auto intro!: derivative_eq_intros simp: field_simps power2_eq_square)
  have R0: "R 0 = 0" by (simp add: R_def)
  \<comment> \<open>Step 1: write \<open>R\<close> as an integral of its derivative.\<close>
  have ftc: "ennreal (R (s * max x 0)) = (\<integral>\<^sup>+u. ennreal (g u) * indicator {0..x} u \<partial>lborel)" for x :: real
  proof (cases "0 \<le> x")
    case True
    have "(\<integral>\<^sup>+u. ennreal (g u) * indicator {0..x} u \<partial>lborel) = ennreal (R (s * x) - R (s * 0))"
      by (rule nn_integral_FTC_Icc[where F = "\<lambda>u. R (s * u)"])
         (use True g_nonneg in \<open>auto intro!: R_deriv\<close>)
    thus ?thesis using True R0 by (simp add: max_def)
  next
    case False
    hence "{0..x} = {}" by auto
    thus ?thesis using False R0 by (simp add: max_def)
  qed
  \<comment> \<open>Step 2: exchange the two integrals.\<close>
  have "(\<integral>\<^sup>+\<omega>. ennreal (R (s * max (Y \<omega> - a) 0)) \<partial>measure_pmf p)
      = (\<integral>\<^sup>+\<omega>. (\<integral>\<^sup>+u. ennreal (g u) * indicator {0..Y \<omega> - a} u \<partial>lborel) \<partial>measure_pmf p)"
    by (simp add: ftc)
  also have "\<dots> = (\<integral>\<^sup>+u. ennreal (g u) * indicator {0..} u
                    * emeasure (measure_pmf p) {\<omega>\<in>space (measure_pmf p). u \<le> Y \<omega> - a} \<partial>lborel)"
    by (rule measure_pmf.nn_integral_layer_cake) auto
  \<comment> \<open>Step 3: use the domination.\<close>
  also have "\<dots> \<le> (\<integral>\<^sup>+u. ennreal (exp (-a) * (g u * exp (-u))) * indicator {0..} u \<partial>lborel)"
  proof (rule nn_integral_mono)
    fix u :: real
    show "ennreal (g u) * indicator {0..} u * emeasure (measure_pmf p) {\<omega>\<in>space (measure_pmf p). u \<le> Y \<omega> - a}
        \<le> ennreal (exp (-a) * (g u * exp (-u))) * indicator {0..} u"
    proof (cases "0 \<le> u")
      case True
      have "{\<omega>. u \<le> Y \<omega> - a} = {\<omega>. u + a \<le> Y \<omega>}" by auto
      hence "measure_pmf.prob p {\<omega>. u \<le> Y \<omega> - a} \<le> exp (-(u + a))"
        using dom[unfolded exp_dominated_def, rule_format, of "u + a"] True a by simp
      hence "emeasure (measure_pmf p) {\<omega>. u \<le> Y \<omega> - a} \<le> ennreal (exp (-(u + a)))"
        by (simp add: measure_pmf.emeasure_eq_measure)
      hence "ennreal (g u) * emeasure (measure_pmf p) {\<omega>. u \<le> Y \<omega> - a}
           \<le> ennreal (g u) * ennreal (exp (-(u + a)))"
        by (intro mult_left_mono) auto
      also have "\<dots> = ennreal (g u * exp (-(u + a)))"
        using g_nonneg by (simp add: ennreal_mult)
      also have "g u * exp (-(u + a)) = exp (-a) * (g u * exp (-u))"
      proof -
        have "exp (-(u + a)) = exp (-a) * exp (-u)"
          using exp_add[of "-a" "-u"] by (simp add: algebra_simps)
        thus ?thesis by simp
      qed
      finally show ?thesis using True by simp
    next
      case False
      thus ?thesis by simp
    qed
  qed
  \<comment> \<open>Step 4: evaluate the remaining integral.\<close>
  also have "\<dots> = ennreal (exp (-a)) * (\<integral>\<^sup>+u. ennreal (g u * exp (-u)) * indicator {0..} u \<partial>lborel)"
  proof -
    have "(\<integral>\<^sup>+u. ennreal (exp (-a) * (g u * exp (-u))) * indicator {0..} u \<partial>lborel)
        = (\<integral>\<^sup>+u. ennreal (exp (-a)) * (ennreal (g u * exp (-u)) * indicator {0..} u) \<partial>lborel)"
      by (intro nn_integral_cong) (simp add: ennreal_mult' mult.assoc)
    also have "\<dots> = ennreal (exp (-a)) * (\<integral>\<^sup>+u. ennreal (g u * exp (-u)) * indicator {0..} u \<partial>lborel)"
      by (rule nn_integral_cmult) measurable
    finally show ?thesis .
  qed
  also have "(\<integral>\<^sup>+u. ennreal (g u * exp (-u)) * indicator {0..} u \<partial>lborel) = ennreal (s^3 / (1 - s))"
  proof -
    define F where "F = (\<lambda>u::real. s * (- exp (-(1 - s) * u) / (1 - s) + exp (-u) + s * ((u + 1) * exp (-u))))"
    have F_deriv: "(F has_real_derivative g u * exp (-u)) (at u)" for u
    proof -
      have d1: "((\<lambda>u. exp (-(1 - s) * u)) has_real_derivative (-(1 - s)) * exp (-(1 - s) * u)) (at u)"
        by (auto intro!: derivative_eq_intros)
      have d2: "((\<lambda>u. exp (-u)) has_real_derivative - exp (-u)) (at u)"
        by (auto intro!: derivative_eq_intros)
      have d3: "((\<lambda>u. (u + 1) * exp (-u)) has_real_derivative (- u * exp (-u))) (at u)"
        by (auto intro!: derivative_eq_intros simp: algebra_simps)
      have raw: "(F has_real_derivative
              s * (- ((-(1 - s)) * exp (-(1 - s) * u)) / (1 - s) + - exp (-u) + s * (- u * exp (-u)))) (at u)"
        unfolding F_def by (intro DERIV_cmult DERIV_add DERIV_cdivide DERIV_minus d1 d2 d3)
      have c1: "- ((-(1 - s)) * e) / (1 - s) = e" for e :: real
      proof -
        have "1 - s \<noteq> 0" using s by simp
        hence h: "(1 - s) * e / (1 - s) = e" by simp
        show ?thesis unfolding mult_minus_left minus_minus by (rule h)
      qed
      have c2: "exp (-(1 - s) * u) = exp (s * u) * exp (-u)"
        by (simp add: exp_add[symmetric] algebra_simps)
      have "s * (- ((-(1 - s)) * exp (-(1 - s) * u)) / (1 - s) + - exp (-u) + s * (- u * exp (-u)))
          = s * (exp (s * u) * exp (-u) + - exp (-u) + s * (- u * exp (-u)))"
        by (simp only: c1 c2)
      also have "\<dots> = g u * exp (-u)"
        by (simp add: g_def algebra_simps)
      finally have eq: "s * (- ((-(1 - s)) * exp (-(1 - s) * u)) / (1 - s) + - exp (-u) + s * (- u * exp (-u)))
          = g u * exp (-u)" .
      show ?thesis using raw unfolding eq .
    qed
    have F_lim: "(F \<longlongrightarrow> 0) at_top"
    proof -
      have 1: "((\<lambda>u::real. exp (-(1 - s) * u)) \<longlongrightarrow> 0) at_top"
        using s by (intro filterlim_compose[OF exp_at_bot] filterlim_tendsto_neg_mult_at_bot[OF tendsto_const]) (auto simp: filterlim_ident)
      have 2: "((\<lambda>u::real. exp (-u)) \<longlongrightarrow> 0) at_top"
        by (intro filterlim_compose[OF exp_at_bot] filterlim_uminus_at_bot_at_top)
      have 3: "((\<lambda>u::real. (u + 1) * exp (-u)) \<longlongrightarrow> 0) at_top"
      proof -
        have "((\<lambda>u::real. u^1 / exp u) \<longlongrightarrow> 0) at_top" by (rule tendsto_power_div_exp_0)
        hence "((\<lambda>u::real. u * exp (-u) + exp (-u)) \<longlongrightarrow> 0 + 0) at_top"
          by (intro tendsto_add 2) (simp add: exp_minus divide_inverse)
        thus ?thesis by (simp add: algebra_simps)
      qed
      have "((\<lambda>u. s * (- exp (-(1 - s) * u) / (1 - s) + exp (-u) + s * ((u + 1) * exp (-u)))) \<longlongrightarrow>
              s * (- 0 / (1 - s) + 0 + s * 0)) at_top"
        using s by (intro tendsto_intros 1 2 3) simp
      thus ?thesis unfolding F_def by simp
    qed
    have "(\<integral>\<^sup>+u. ennreal (g u * exp (-u)) * indicator {0..} u \<partial>lborel) = ennreal (0 - F 0)"
      by (rule nn_integral_FTC_atLeast)
         (use g_nonneg F_deriv F_lim in \<open>auto intro!: mult_nonneg_nonneg\<close>)
    also have "0 - F 0 = s^3 / (1 - s)"
    proof -
      have "1 / (1 - s) - 1 - s = s^2 / (1 - s)"
        using s by (simp add: field_simps power2_eq_square)
      moreover have "0 - F 0 = s * (1 / (1 - s) - 1 - s)"
        by (simp add: F_def algebra_simps)
      ultimately show ?thesis by (simp add: power3_eq_cube power2_eq_square)
    qed
    finally show ?thesis .
  qed
  also have "ennreal (exp (-a)) * ennreal (s^3 / (1 - s)) = ennreal (exp (-a) * s^3 / (1 - s))"
    using s by (simp add: ennreal_mult[symmetric])
  finally show ?thesis .
qed

text \<open>A dominated nonnegative variable has mean at most one.\<close>

lemma exp_dominated_mean_le_1:
  fixes Y :: "'a \<Rightarrow> real"
  assumes dom: "exp_dominated p Y"
    and nonneg: "\<And>\<omega>. \<omega> \<in> set_pmf p \<Longrightarrow> 0 \<le> Y \<omega>"
  shows "(\<integral>\<^sup>+\<omega>. ennreal (Y \<omega>) \<partial>measure_pmf p) \<le> 1"
proof -
  have ftc: "ennreal (max x 0) = (\<integral>\<^sup>+u. ennreal 1 * indicator {0..x} u \<partial>lborel)" for x :: real
    by (cases "0 \<le> x") (auto simp: max_def)
  have "(\<integral>\<^sup>+\<omega>. ennreal (Y \<omega>) \<partial>measure_pmf p) = (\<integral>\<^sup>+\<omega>. ennreal (max (Y \<omega>) 0) \<partial>measure_pmf p)"
    by (intro nn_integral_cong_AE) (auto simp: AE_measure_pmf_iff max_def dest: nonneg)
  also have "\<dots> = (\<integral>\<^sup>+\<omega>. (\<integral>\<^sup>+u. ennreal 1 * indicator {0..Y \<omega>} u \<partial>lborel) \<partial>measure_pmf p)"
    by (simp only: ftc)
  also have "\<dots> = (\<integral>\<^sup>+u. ennreal 1 * indicator {0..} u
                    * emeasure (measure_pmf p) {\<omega>\<in>space (measure_pmf p). u \<le> Y \<omega>} \<partial>lborel)"
    by (rule measure_pmf.nn_integral_layer_cake) auto
  also have "\<dots> \<le> (\<integral>\<^sup>+u. ennreal (exp (-u)) * indicator {0..} u \<partial>lborel)"
  proof (rule nn_integral_mono)
    fix u :: real
    show "ennreal 1 * indicator {0..} u * emeasure (measure_pmf p) {\<omega>\<in>space (measure_pmf p). u \<le> Y \<omega>}
        \<le> ennreal (exp (-u)) * indicator {0..} u"
    proof (cases "0 \<le> u")
      case True
      have "measure_pmf.prob p {\<omega>. u \<le> Y \<omega>} \<le> exp (-u)"
        using dom[unfolded exp_dominated_def, rule_format, of u] True by simp
      hence "emeasure (measure_pmf p) {\<omega>. u \<le> Y \<omega>} \<le> ennreal (exp (-u))"
        by (simp add: measure_pmf.emeasure_eq_measure)
      thus ?thesis using True by simp
    next
      case False
      thus ?thesis by simp
    qed
  qed
  also have "\<dots> = ennreal (0 - (- exp (- 0)))"
  proof (rule nn_integral_FTC_atLeast[where F = "\<lambda>u. - exp (- u)" and a = 0 and T = 0])
    show "(\<lambda>u::real. exp (- u)) \<in> borel_measurable borel" by measurable
    show "((\<lambda>u. - exp (- u)) has_real_derivative exp (- x)) (at x)" for x :: real
      by (auto intro!: derivative_eq_intros)
    show "0 \<le> exp (- x)" for x :: real by simp
    have "((\<lambda>u::real. exp (- u)) \<longlongrightarrow> 0) at_top"
      by (rule filterlim_compose[OF exp_at_bot filterlim_uminus_at_bot_at_top])
    hence "((\<lambda>u::real. - exp (- u)) \<longlongrightarrow> - 0) at_top"
      by (rule tendsto_minus)
    thus "((\<lambda>u::real. - exp (- u)) \<longlongrightarrow> 0) at_top" by simp
  qed
  finally show ?thesis by simp
qed


text \<open>A dominated nonnegative variable has second moment at most two.\<close>

lemma exp_dominated_second_moment_le_2:
  fixes Y :: "'a \<Rightarrow> real"
  assumes dom: "exp_dominated p Y"
    and nonneg: "\<And>\<omega>. \<omega> \<in> set_pmf p \<Longrightarrow> 0 \<le> Y \<omega>"
  shows "(\<integral>\<^sup>+\<omega>. ennreal ((Y \<omega>)^2) \<partial>measure_pmf p) \<le> 2"
proof -
  have ftc: "ennreal ((max x 0)^2) = (\<integral>\<^sup>+u. ennreal (2 * u) * indicator {0..x} u \<partial>lborel)"
    for x :: real
  proof (cases "0 \<le> x")
    case True
    have "(\<integral>\<^sup>+u. ennreal (2 * u) * indicator {0..x} u \<partial>lborel) = ennreal (x^2 - 0^2)"
    proof (rule nn_integral_FTC_Icc[where F = "\<lambda>u. u^2"])
      show "(\<lambda>u::real. 2 * u) \<in> borel_measurable borel" by measurable
      show "((\<lambda>u. u^2) has_real_derivative 2 * u) (at u)" for u :: real
        by (auto intro!: derivative_eq_intros)
      show "0 \<le> 2 * u" if "u \<in> {0..x}" for u :: real using that by simp
      show "0 \<le> x" by (rule True)
    qed
    thus ?thesis using True by (simp add: max_def)
  next
    case False
    hence "{0..x} = {}" by simp
    thus ?thesis using False by (simp add: max_def)
  qed
  have "(\<integral>\<^sup>+\<omega>. ennreal ((Y \<omega>)^2) \<partial>measure_pmf p)
      = (\<integral>\<^sup>+\<omega>. ennreal ((max (Y \<omega>) 0)^2) \<partial>measure_pmf p)"
    by (intro nn_integral_cong_AE) (auto simp: AE_measure_pmf_iff max_def dest: nonneg)
  also have "\<dots> = (\<integral>\<^sup>+\<omega>. (\<integral>\<^sup>+u. ennreal (2 * u) * indicator {0..Y \<omega>} u \<partial>lborel) \<partial>measure_pmf p)"
    by (simp only: ftc)
  also have "\<dots> = (\<integral>\<^sup>+u. ennreal (2 * u) * indicator {0..} u
                    * emeasure (measure_pmf p) {\<omega>\<in>space (measure_pmf p). u \<le> Y \<omega>} \<partial>lborel)"
    by (rule measure_pmf.nn_integral_layer_cake) auto
  also have "\<dots> \<le> (\<integral>\<^sup>+u. ennreal (2 * u * exp (-u)) * indicator {0..} u \<partial>lborel)"
  proof (rule nn_integral_mono)
    fix u :: real
    show "ennreal (2 * u) * indicator {0..} u
          * emeasure (measure_pmf p) {\<omega>\<in>space (measure_pmf p). u \<le> Y \<omega>}
        \<le> ennreal (2 * u * exp (-u)) * indicator {0..} u"
    proof (cases "0 \<le> u")
      case True
      have "measure_pmf.prob p {\<omega>. u \<le> Y \<omega>} \<le> exp (-u)"
        using dom[unfolded exp_dominated_def, rule_format, of u] True by simp
      hence "emeasure (measure_pmf p) {\<omega>. u \<le> Y \<omega>} \<le> ennreal (exp (-u))"
        by (simp add: measure_pmf.emeasure_eq_measure)
      hence "ennreal (2 * u) * emeasure (measure_pmf p) {\<omega>. u \<le> Y \<omega>}
          \<le> ennreal (2 * u) * ennreal (exp (-u))"
        by (rule mult_left_mono) simp
      also have "\<dots> = ennreal (2 * u * exp (-u))" using True by (simp add: ennreal_mult)
      finally show ?thesis using True by simp
    next
      case False
      thus ?thesis by simp
    qed
  qed
  also have "\<dots> = ennreal (0 - (- 2 * (0 + 1) * exp (- 0)))"
  proof (rule nn_integral_FTC_atLeast[where F = "\<lambda>u. - 2 * (u + 1) * exp (- u)" and a = 0 and T = 0])
    show "(\<lambda>u::real. 2 * u * exp (- u)) \<in> borel_measurable borel" by measurable
    show "((\<lambda>u. - 2 * (u + 1) * exp (- u)) has_real_derivative 2 * x * exp (- x)) (at x)"
      for x :: real
      by (auto intro!: derivative_eq_intros simp: algebra_simps)
    show "0 \<le> 2 * x * exp (- x)" if "0 \<le> x" for x :: real using that by simp
    have a: "((\<lambda>u::real. u^1 / exp u) \<longlongrightarrow> 0) at_top" by (rule tendsto_power_div_exp_0)
    have b: "((\<lambda>u::real. exp (- u)) \<longlongrightarrow> 0) at_top"
      by (rule filterlim_compose[OF exp_at_bot filterlim_uminus_at_bot_at_top])
    have "((\<lambda>u::real. - 2 * (u^1 / exp u + exp (- u))) \<longlongrightarrow> - 2 * (0 + 0)) at_top"
      by (intro tendsto_intros a b)
    moreover have "(\<lambda>u::real. - 2 * (u^1 / exp u + exp (- u))) = (\<lambda>u. - 2 * (u + 1) * exp (- u))"
      by (rule ext) (simp add: exp_minus field_simps)
    ultimately show "((\<lambda>u::real. - 2 * (u + 1) * exp (- u)) \<longlongrightarrow> 0) at_top" by simp
  qed
  finally show ?thesis by simp
qed


subsection \<open>Lemma 4: the moment generating function of one summand\<close>

text \<open>
  We state both bounds for a bounded random variable on a discrete
  probability space. Boundedness is used only for integrability; the
  bounds do not depend on the bound \<open>B\<close>.
\<close>

locale one_summand =
  fixes p :: "'a pmf" and Y :: "'a \<Rightarrow> real" and B :: real
  assumes Y_nonneg: "\<And>\<omega>. \<omega> \<in> set_pmf p \<Longrightarrow> 0 \<le> Y \<omega>"
    and Y_le: "\<And>\<omega>. \<omega> \<in> set_pmf p \<Longrightarrow> Y \<omega> \<le> B"
begin

definition mu :: real where "mu = measure_pmf.expectation p Y"
definition var :: real where "var = measure_pmf.expectation p (\<lambda>\<omega>. (Y \<omega> - mu)^2)"

lemma B_nonneg: "0 \<le> B"
proof -
  obtain \<omega> where "\<omega> \<in> set_pmf p" using set_pmf_not_empty by fast
  with Y_nonneg Y_le show ?thesis by force
qed

lemma integrable_fun [simp, intro]:
  assumes "\<And>y. 0 \<le> y \<Longrightarrow> y \<le> B \<Longrightarrow> \<bar>f y\<bar> \<le> C"
  shows "integrable (measure_pmf p) (\<lambda>\<omega>. f (Y \<omega>) :: real)"
  by (rule measure_pmf.integrable_const_bound[where B = C])
     (auto simp: AE_measure_pmf_iff intro!: assms Y_nonneg Y_le)

lemma integrable_Y [simp, intro]: "integrable (measure_pmf p) Y"
  using integrable_fun[of "\<lambda>y. y" B] by simp

lemma integrable_poly [simp, intro]:
  "integrable (measure_pmf p) (\<lambda>\<omega>. (Y \<omega> - c)^k)"
proof (rule integrable_fun[of "\<lambda>y. (y - c)^k" "(B + \<bar>c\<bar>)^k"])
  fix y assume "0 \<le> y" "y \<le> B"
  hence "\<bar>y - c\<bar> \<le> B + \<bar>c\<bar>" by simp
  thus "\<bar>(y - c)^k\<bar> \<le> (B + \<bar>c\<bar>)^k"
    by (simp add: power_abs power_mono)
qed

lemma integrable_exp [simp, intro]:
  "integrable (measure_pmf p) (\<lambda>\<omega>. exp (t * (Y \<omega> - c)))"
proof (rule integrable_fun[of "\<lambda>y. exp (t * (y - c))" "exp (\<bar>t\<bar> * (B + \<bar>c\<bar>))"])
  fix y assume "0 \<le> y" "y \<le> B"
  hence "\<bar>y - c\<bar> \<le> B + \<bar>c\<bar>" by simp
  hence "t * (y - c) \<le> \<bar>t\<bar> * (B + \<bar>c\<bar>)"
    by (metis abs_ge_self abs_mult mult_left_mono abs_ge_zero order_trans)
  thus "\<bar>exp (t * (y - c))\<bar> \<le> exp (\<bar>t\<bar> * (B + \<bar>c\<bar>))" by simp
qed

lemma integrable_centred [simp, intro]:
  "integrable (measure_pmf p) (\<lambda>\<omega>. Y \<omega> - c)"
  using integrable_poly[of c 1] by simp

lemma mu_nonneg: "0 \<le> mu"
  unfolding mu_def by (rule integral_nonneg_AE) (auto simp: AE_measure_pmf_iff Y_nonneg)

lemma var_nonneg: "0 \<le> var"
  unfolding var_def by (rule integral_nonneg_AE) auto

lemma centred_mean: "measure_pmf.expectation p (\<lambda>\<omega>. Y \<omega> - mu) = 0"
  by (simp add: mu_def)

text \<open>
  The left bound of Lemma 4 as the paper states it (Bennett's form), for
  every \<open>s \<ge> 0\<close>.
\<close>

lemma mgf_left_bennett:
  assumes "0 \<le> s" "0 < mu"
  shows "measure_pmf.expectation p (\<lambda>\<omega>. exp (- s * (Y \<omega> - mu)))
       \<le> exp (var / mu^2 * (exp (s * mu) - 1 - s * mu))"
proof (cases "s = 0")
  case True
  thus ?thesis by simp
next
  case False
  hence s: "0 < s" using assms by simp
  define \<psi> where "\<psi> = (exp (s * mu) - 1 - s * mu) / (s * mu)^2"
  have sm: "0 < s * mu" using s assms by simp
  have ptw: "exp (- s * (Y \<omega> - mu)) \<le> 1 + (- s) * (Y \<omega> - mu) + (s^2 * \<psi>) * (Y \<omega> - mu)^2"
    if "\<omega> \<in> set_pmf p" for \<omega>
  proof -
    have le: "- s * (Y \<omega> - mu) \<le> s * mu"
      using Y_nonneg[OF that] s by (simp add: algebra_simps)
    have "exp (- s * (Y \<omega> - mu)) \<le> 1 + (- s * (Y \<omega> - mu)) + (- s * (Y \<omega> - mu))^2 * \<psi>"
      unfolding \<psi>_def by (rule bennett_pointwise[OF sm le])
    also have "(- s * (Y \<omega> - mu))^2 * \<psi> = (s^2 * \<psi>) * (Y \<omega> - mu)^2"
      by (simp add: power_mult_distrib)
    finally show ?thesis by simp
  qed
  have "measure_pmf.expectation p (\<lambda>\<omega>. exp (- s * (Y \<omega> - mu)))
      \<le> measure_pmf.expectation p (\<lambda>\<omega>. 1 + (- s) * (Y \<omega> - mu) + (s^2 * \<psi>) * (Y \<omega> - mu)^2)"
  proof (rule integral_mono_AE)
    show "integrable (measure_pmf p) (\<lambda>\<omega>. exp (- s * (Y \<omega> - mu)))" by (rule integrable_exp)
    show "integrable (measure_pmf p) (\<lambda>\<omega>. 1 + (- s) * (Y \<omega> - mu) + (s^2 * \<psi>) * (Y \<omega> - mu)^2)"
      by (intro Bochner_Integration.integrable_add integrable_mult_right integrable_poly
                Bochner_Integration.integrable_diff integrable_Y) auto
    show "AE \<omega> in measure_pmf p. exp (- s * (Y \<omega> - mu))
            \<le> 1 + (- s) * (Y \<omega> - mu) + (s^2 * \<psi>) * (Y \<omega> - mu)^2"
      using ptw by (simp add: AE_measure_pmf_iff)
  qed
  also have "\<dots> = 1 + (- s) * measure_pmf.expectation p (\<lambda>\<omega>. Y \<omega> - mu)
                  + (s^2 * \<psi>) * measure_pmf.expectation p (\<lambda>\<omega>. (Y \<omega> - mu)^2)"
    by simp
  also have "\<dots> = 1 + var / mu^2 * (exp (s * mu) - 1 - s * mu)"
    using sm s assms by (simp add: centred_mean var_def \<psi>_def power_mult_distrib)
  also have "\<dots> \<le> exp (var / mu^2 * (exp (s * mu) - 1 - s * mu))"
    using exp_ge_add_one_self[of "var / mu^2 * (exp (s * mu) - 1 - s * mu)"] by simp
  finally show ?thesis .
qed

text \<open>
  The same bound with the exponent weakened to the Bernstein form
  \<open>var s\<^sup>2 / (2 (1 - (mu/3) s))\<close>, for \<open>s mu < 3\<close>. This is the form that the proof
  of Theorem 1 uses.
\<close>

lemma mgf_left:
  assumes "0 \<le> s" "s * mu < 3" "0 < mu"
  shows "measure_pmf.expectation p (\<lambda>\<omega>. exp (- s * (Y \<omega> - mu)))
       \<le> exp (var * s^2 / (2 * (1 - (mu/3) * s)))"
proof -
  have "exp (s * mu) - 1 - s * mu \<le> (s * mu)^2 / (2 * (1 - s * mu / 3))"
    using assms by (intro exp_bernstein_bound) auto
  hence "var / mu^2 * (exp (s * mu) - 1 - s * mu) \<le> var / mu^2 * ((s * mu)^2 / (2 * (1 - s * mu / 3)))"
    using var_nonneg by (intro mult_left_mono) auto
  also have "\<dots> = var * s^2 / (2 * (1 - (mu/3) * s))"
    using assms by (simp add: power_mult_distrib field_simps)
  finally show ?thesis
    using mgf_left_bennett[OF assms(1,3)] by (meson exp_le_cancel_iff order_trans)
qed

text \<open>The constant \<open>c\<close> of the paper.\<close>

definition c :: real where "c = max 1 (2 * exp (- mu) / var + 1/11)"

lemma c_ge_1: "1 \<le> c" by (simp add: c_def)

text \<open>The right bound, for an exponentially dominated variable.\<close>

lemma mu_le_1:
  assumes "exp_dominated p Y"
  shows "mu \<le> 1"
proof -
  have "ennreal mu = (\<integral>\<^sup>+\<omega>. ennreal (Y \<omega>) \<partial>measure_pmf p)"
    unfolding mu_def
    by (rule nn_integral_eq_integral[symmetric]) (auto simp: AE_measure_pmf_iff Y_nonneg)
  also have "\<dots> \<le> 1" by (rule exp_dominated_mean_le_1[OF assms Y_nonneg])
  finally show ?thesis by simp
qed

text \<open>Its second moment is at most two.\<close>

lemma second_moment_le_2:
  assumes "exp_dominated p Y"
  shows "measure_pmf.expectation p (\<lambda>\<omega>. (Y \<omega>)^2) \<le> 2"
proof -
  have i: "integrable (measure_pmf p) (\<lambda>\<omega>. (Y \<omega>)^2)" using integrable_poly[of 0 2] by simp
  have "ennreal (measure_pmf.expectation p (\<lambda>\<omega>. (Y \<omega>)^2))
      = (\<integral>\<^sup>+\<omega>. ennreal ((Y \<omega>)^2) \<partial>measure_pmf p)"
    by (rule nn_integral_eq_integral[symmetric, OF i]) simp
  also have "\<dots> \<le> 2" by (rule exp_dominated_second_moment_le_2[OF assms Y_nonneg])
  finally have "ennreal (measure_pmf.expectation p (\<lambda>\<omega>. (Y \<omega>)^2)) \<le> ennreal 2" by simp
  thus ?thesis by (subst (asm) ennreal_le_iff) simp_all
qed

lemma mgf_right:
  assumes dom: "exp_dominated p Y" and var_pos: "0 < var"
    and s: "0 \<le> s" "s < 1 / c"
  shows "measure_pmf.expectation p (\<lambda>\<omega>. exp (s * (Y \<omega> - mu)))
       \<le> exp (var * s^2 / (2 * (1 - c * s)))"
proof -
  define R where "R = (\<lambda>x::real. exp x - 1 - x - x^2/2)"
  have c_pos: "0 < c" using c_ge_1 by simp
  have cs: "c * s < 1" using s c_pos by (simp add: field_simps)
  have s1: "s < 1"
  proof -
    have "s \<le> c * s" using c_ge_1 s by (simp add: mult_le_cancel_right1)
    with cs show ?thesis by simp
  qed
  have mu1: "mu \<le> 1" by (rule mu_le_1[OF dom])
  have R_nonneg: "0 \<le> R x" if "0 \<le> x" for x
    unfolding R_def using exp_lower_Taylor_quadratic[OF that] by simp
  \<comment> \<open>The remainder term.\<close>
  have R_int: "integrable (measure_pmf p) (\<lambda>\<omega>. R (s * max (Y \<omega> - mu) 0))"
  proof (rule integrable_fun[of "\<lambda>y. R (s * max (y - mu) 0)" "exp (s * B) + 1 + s * B + (s * B)^2/2"])
    fix y assume y: "0 \<le> y" "y \<le> B"
    have 0: "0 \<le> s * max (y - mu) 0" using s by simp
    have 1: "s * max (y - mu) 0 \<le> s * B"
      using y mu_nonneg s by (intro mult_left_mono) auto
    have "R (s * max (y - mu) 0) \<le> exp (s * max (y - mu) 0)"
      unfolding R_def using 0 zero_le_power2[of "s * max (y - mu) 0"] by linarith
    also have "\<dots> \<le> exp (s * B)" using 1 by simp
    finally have "R (s * max (y - mu) 0) \<le> exp (s * B) + 1 + s * B + (s * B)^2/2"
      using s B_nonneg by (smt (verit) mult_nonneg_nonneg zero_le_power2 divide_nonneg_nonneg)
    thus "\<bar>R (s * max (y - mu) 0)\<bar> \<le> exp (s * B) + 1 + s * B + (s * B)^2/2"
      using R_nonneg[OF 0] by simp
  qed
  have R_bound: "measure_pmf.expectation p (\<lambda>\<omega>. R (s * max (Y \<omega> - mu) 0)) \<le> exp (- mu) * s^3 / (1 - s)"
  proof -
    have "ennreal (measure_pmf.expectation p (\<lambda>\<omega>. R (s * max (Y \<omega> - mu) 0)))
        = (\<integral>\<^sup>+\<omega>. ennreal (R (s * max (Y \<omega> - mu) 0)) \<partial>measure_pmf p)"
      by (rule nn_integral_eq_integral[symmetric, OF R_int]) (auto intro!: R_nonneg simp: s)
    also have "\<dots> \<le> ennreal (exp (- mu) * s^3 / (1 - s))"
      unfolding R_def by (rule exp_dominated_remainder[OF dom mu_nonneg s(1) s1])
    finally show ?thesis
      using s s1 by (subst (asm) ennreal_le_iff) auto
  qed
  \<comment> \<open>The pointwise bound.\<close>
  have ptw: "exp (s * (Y \<omega> - mu))
      \<le> 1 + s * (Y \<omega> - mu) + (s^2/2 + s^4/24) * (Y \<omega> - mu)^2 + R (s * max (Y \<omega> - mu) 0)"
    if "\<omega> \<in> set_pmf p" for \<omega>
  proof (cases "0 \<le> Y \<omega> - mu")
    case True
    define w where "w = Y \<omega> - mu"
    define A where "A = (s * w)^2"
    define C where "C = s^4 * w^2 / 24"
    define D where "D = (s^2/2 + s^4/24) * w^2"
    have "D = A / 2 + C"
      by (simp add: A_def C_def D_def power_mult_distrib algebra_simps)
    moreover have "0 \<le> C" by (simp add: C_def)
    ultimately have "A / 2 \<le> D" by linarith
    hence "exp (s * w) \<le> 1 + s * w + D + (exp (s * w) - 1 - s * w - A / 2)"
      by linarith
    moreover have "max w 0 = w" using True by (simp add: w_def)
    ultimately show ?thesis
      by (simp add: R_def w_def[symmetric] A_def D_def)
  next
    case False
    hence neg: "Y \<omega> - mu < 0" by simp
    hence "s * (Y \<omega> - mu) \<le> 0" using s by (simp add: mult_nonneg_nonpos)
    from exp_le_quartic_nonpos[OF this]
    have "exp (s * (Y \<omega> - mu)) \<le> 1 + s * (Y \<omega> - mu) + s^2 * (Y \<omega> - mu)^2 / 2 + s^4 * (Y \<omega> - mu)^4 / 24"
      by (simp add: power_mult_distrib)
    moreover have "(Y \<omega> - mu)^4 \<le> (Y \<omega> - mu)^2"
    proof -
      have "\<bar>Y \<omega> - mu\<bar> \<le> 1" using neg Y_nonneg[OF that] mu1 by simp
      hence "(Y \<omega> - mu)^2 \<le> 1" by (simp add: abs_square_le_1)
      hence "(Y \<omega> - mu)^2 * (Y \<omega> - mu)^2 \<le> 1 * (Y \<omega> - mu)^2"
        by (intro mult_right_mono) auto
      thus ?thesis by (simp add: power4_eq_xxxx power2_eq_square mult.assoc)
    qed
    hence "s^4 * (Y \<omega> - mu)^4 / 24 \<le> s^4 * (Y \<omega> - mu)^2 / 24"
      using s by (intro divide_right_mono mult_left_mono) auto
    moreover have "R (s * max (Y \<omega> - mu) 0) = 0" using neg by (simp add: R_def max_def)
    ultimately show ?thesis by (simp add: algebra_simps)
  qed
  have "measure_pmf.expectation p (\<lambda>\<omega>. exp (s * (Y \<omega> - mu)))
      \<le> measure_pmf.expectation p (\<lambda>\<omega>. 1 + s * (Y \<omega> - mu) + (s^2/2 + s^4/24) * (Y \<omega> - mu)^2
                                          + R (s * max (Y \<omega> - mu) 0))"
    by (rule integral_mono_AE)
       (auto simp: AE_measure_pmf_iff intro!: ptw R_int Bochner_Integration.integrable_add
             integrable_mult_right integrable_poly Bochner_Integration.integrable_diff)
  also have "\<dots> = 1 + s * measure_pmf.expectation p (\<lambda>\<omega>. Y \<omega> - mu)
                  + (s^2/2 + s^4/24) * measure_pmf.expectation p (\<lambda>\<omega>. (Y \<omega> - mu)^2)
                  + measure_pmf.expectation p (\<lambda>\<omega>. R (s * max (Y \<omega> - mu) 0))"
    by (simp add: R_int)
  also have "\<dots> \<le> 1 + (s^2/2 + s^4/24) * var + exp (- mu) * s^3 / (1 - s)"
    using R_bound by (simp add: centred_mean var_def)
  also have "\<dots> \<le> 1 + var * s^2 / (2 * (1 - c * s))"
  proof -
    define r where "r = s^3 / (1 - s)"
    define d where "d = 1 - c * s"
    define r' where "r' = s^3 / d"
    have d_pos: "0 < d" unfolding d_def using cs by simp
    have cs_eq: "c * s = 1 - d" by (simp add: d_def)
    have r_nonneg: "0 \<le> r" unfolding r_def using s s1 by simp
    \<comment> \<open>\<open>s\<^sup>4/24 \<le> s\<^sup>3 / (22 (1 - s))\<close>\<close>
    have a: "s^4/24 \<le> r / 22"
    proof -
      have "s * (1 - s) \<le> 1" using s s1 by (simp add: mult_le_one)
      hence "s^3 * (s * (1 - s)) \<le> s^3 * 1" using s by (intro mult_left_mono) auto
      moreover have "s^3 * (s * (1 - s)) = s^4 * (1 - s)"
        by (simp add: power4_eq_xxxx power3_eq_cube)
      ultimately have "s^4 * (1 - s) \<le> s^3" by simp
      hence "s^4 \<le> r" unfolding r_def using s1 by (simp add: pos_le_divide_eq)
      moreover have "0 \<le> s^4" by simp
      ultimately show ?thesis by linarith
    qed
    \<comment> \<open>the definition of \<open>c\<close>\<close>
    have b: "exp (- mu) + var / 22 \<le> var * c / 2"
    proof -
      have "2 * exp (- mu) / var + 1/11 \<le> c" by (simp add: c_def)
      hence "(2 * exp (- mu) / var + 1/11) * (var / 2) \<le> c * (var / 2)"
        using var_pos by (intro mult_right_mono) auto
      moreover have "(2 * exp (- mu) / var + 1/11) * (var / 2) = exp (- mu) + var / 22"
        using var_pos by (simp add: field_simps)
      moreover have "c * (var / 2) = var * c / 2" by simp
      ultimately show ?thesis by linarith
    qed
    have rr': "r \<le> r'"
      unfolding r_def r'_def
    proof (rule divide_left_mono)
      show "d \<le> 1 - s" unfolding d_def using c_ge_1 s by (simp add: mult_le_cancel_right1)
      show "0 \<le> s^3" using s by simp
      show "0 < (1 - s) * d" using s1 d_pos by simp
    qed
    have "s^4/24 * var + exp (- mu) * s^3 / (1 - s) = s^4/24 * var + exp (- mu) * r"
      by (simp add: r_def)
    also have "\<dots> \<le> r / 22 * var + exp (- mu) * r"
      using a var_pos by (intro add_right_mono mult_right_mono) auto
    also have "\<dots> = r * (exp (- mu) + var / 22)"
      by (simp add: algebra_simps)
    also have "\<dots> \<le> r * (var * c / 2)"
      using b r_nonneg by (intro mult_left_mono)
    also have "\<dots> \<le> r' * (var * c / 2)"
      using rr' var_pos c_pos by (intro mult_right_mono) auto
    finally have *: "s^4/24 * var + exp (- mu) * s^3 / (1 - s) \<le> r' * (var * c / 2)" .
    have e: "s^2/2 * var + r' * (var * c / 2) = var * s^2 / (2 * (1 - c * s))"
    proof -
      have "r' * (var * c / 2) = (var * s^2 / (2 * d)) * (c * s)"
        unfolding r'_def by (simp add: power3_eq_cube power2_eq_square mult_ac)
      also have "\<dots> = (var * s^2 / (2 * d)) * (1 - d)"
        by (simp only: cs_eq)
      also have "\<dots> = var * s^2 / (2 * d) - var * s^2 / 2"
        using d_pos by (simp add: field_simps)
      finally have f: "r' * (var * c / 2) = var * s^2 / (2 * d) - var * s^2 / 2" .
      have "s^2/2 * var + r' * (var * c / 2) = var * s^2 / (2 * d)"
        unfolding f by (simp add: algebra_simps)
      thus ?thesis unfolding d_def .
    qed
    have split: "(s^2/2 + s^4/24) * var = s^2/2 * var + s^4/24 * var"
      by (simp add: algebra_simps)
    show ?thesis using * e split by linarith
  qed
  also have "\<dots> \<le> exp (var * s^2 / (2 * (1 - c * s)))"
    using exp_ge_add_one_self[of "var * s^2 / (2 * (1 - c * s))"] by simp
  finally show ?thesis .
qed

end


subsection \<open>From a bound on the moment generating function to Bernstein's inequality\<close>

text \<open>
  This is the optimisation in the proof of Theorem 1: if
  \<open>E e\<^sup>s\<^sup>S \<le> exp (V s\<^sup>2 / (2 (1 - c s)))\<close> for \<open>0 \<le> s < 1/c\<close>, then
  \<open>P (S \<ge> x) \<le> exp (- x\<^sup>2 / (2 (V + c x)))\<close>.
\<close>

lemma bernstein_exponent:
  fixes V c x :: real
  assumes "0 < V" "0 < c" "0 < x"
  defines "s \<equiv> x / (V + c * x)"
  shows "0 < s" "s < 1 / c" "- s * x + V * s^2 / (2 * (1 - c * s)) = - (x^2) / (2 * (V + c * x))"
proof -
  define D where "D = V + c * x"
  have D: "0 < D" unfolding D_def using assms by (simp add: add_pos_pos)
  have s_eq: "s = x / D" by (simp add: s_def D_def)
  show "0 < s" unfolding s_eq using D assms by simp
  have "c * x < D" unfolding D_def using assms by simp
  thus "s < 1 / c"
    unfolding s_eq using D assms by (simp add: field_simps)
  define q where "q = x^2 / (2 * D)"
  have "1 - c * s = (D - c * x) / D"
    unfolding s_eq using D by (simp add: field_simps)
  hence 1: "1 - c * s = V / D" by (simp add: D_def)
  have "V * s^2 / (2 * (V / D)) = s^2 * D / 2"
    using assms D by (simp add: field_simps)
  also have "\<dots> = q"
    unfolding s_eq q_def using D by (simp add: field_simps power2_eq_square)
  finally have a: "V * s^2 / (2 * (1 - c * s)) = q" unfolding 1 .
  have b: "- s * x = - 2 * q"
    unfolding s_eq q_def using D by (simp add: power2_eq_square)
  have "- s * x + V * s^2 / (2 * (1 - c * s)) = - q"
    unfolding a b by simp
  thus "- s * x + V * s^2 / (2 * (1 - c * s)) = - (x^2) / (2 * (V + c * x))"
    by (simp add: q_def D_def)
qed

lemma bernstein_from_mgf:
  fixes S :: "'a \<Rightarrow> real" and V c x :: real
  assumes V: "0 < V" and c: "0 < c" and x: "0 < x"
    and int: "\<And>s. 0 \<le> s \<Longrightarrow> integrable (measure_pmf p) (\<lambda>\<omega>. exp (s * S \<omega>))"
    and mgf: "\<And>s. 0 \<le> s \<Longrightarrow> s < 1 / c \<Longrightarrow>
        measure_pmf.expectation p (\<lambda>\<omega>. exp (s * S \<omega>)) \<le> exp (V * s^2 / (2 * (1 - c * s)))"
  shows "measure_pmf.prob p {\<omega>. x \<le> S \<omega>} \<le> exp (- (x^2) / (2 * (V + c * x)))"
proof -
  define s where "s = x / (V + c * x)"
  note e = bernstein_exponent[OF V c x, folded s_def]
  have "measure_pmf.prob p {\<omega> \<in> UNIV. x \<le> S \<omega>}
      \<le> exp (- s * x) * set_lebesgue_integral (measure_pmf p) UNIV (\<lambda>\<omega>. exp (s * S \<omega>))"
    by (rule measure_pmf.Chernoff_ineq_ge[OF e(1)]) (use int e(1) in \<open>auto simp: set_integrable_def\<close>)
  hence "measure_pmf.prob p {\<omega>. x \<le> S \<omega>}
      \<le> exp (- s * x) * measure_pmf.expectation p (\<lambda>\<omega>. exp (s * S \<omega>))"
    by (simp add: set_lebesgue_integral_def)
  also have "\<dots> \<le> exp (- s * x) * exp (V * s^2 / (2 * (1 - c * s)))"
    using mgf[of s] e by (intro mult_left_mono) auto
  also have "\<dots> = exp (- s * x + V * s^2 / (2 * (1 - c * s)))"
    by (rule exp_add[symmetric])
  also have "\<dots> = exp (- (x^2) / (2 * (V + c * x)))"
    by (simp only: e(3))
  finally show ?thesis by simp
qed

end
