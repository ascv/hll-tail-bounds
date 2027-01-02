section \<open>Ertl's estimator: underestimation and the two-sided bound for \<open>n \<ge> 8 m\<close>\<close>

text \<open>
  Corollaries 4 and 5 of the paper, for at least eight items per
  register.

  Corollary 4 is derived as in the paper. Theorem 5 (i) is applied with
  the chord of the correction function over \<open>[0, 1/16]\<close>, without
  adjustment and with the half-line window. This leaves three terms. The
  probability that more than one register in sixteen is empty is bounded
  by Lemma 11 (a) at \<open>q = 1/16\<close>. The probability of a negative number of
  empty registers is zero. The Chernoff term is bounded by the method of
  Lemma 4: the summand is rescaled so that it is dominated by an
  exponential variable, and the moment generating function of the
  rescaled summand is bounded as in Theorem 1. The numerical bounds on
  its moments are those of the theory \<open>HLL_Ertl_Bounds\<close>.

  The rescaled summand is built on the slope \<open>0.062989\<close>, which is an upper
  bound for the slope \<open>16 \<phi>(1/16)\<close> of the chord. The two slopes are
  compared before the rescaling: at a fixed \<open>s \<ge> 0\<close> the chord summand
  \<open>2\<^sup>-\<^sup>k + \<rho> 1{k = 0}\<close> with the larger slope has the larger moment
  generating function.
\<close>

theory HLL_Ertl_Under8
  imports HLL_Linear_Counting
begin

subsection \<open>More than one register in sixteen is empty\<close>

text \<open>
  The lower bound for the relative entropy in the proof of Corollary 4:
  \<open>KL(q \<parallel> p) \<ge> q ln (q / p) + (1 - q) ln (1 - q)\<close>, at \<open>q = 1/16\<close> and for
  \<open>p \<le> e\<^sup>-\<^sup>l\<close>; and \<open>ln 16 + 1 \<le> 3.78\<close>.
\<close>

lemma kl_bern_sixteenth:
  fixes p l :: real
  assumes p: "0 < p" "p \<le> exp (- l)" "p < 1"
  shows "(l - 3.78) / 16 \<le> kl_bern (1/16) p"
proof -
  define A where "A = ln ((1/16) / p)"
  define B where "B = ln ((1 - 1/16) / (1 - p))"
  have "ln p \<le> ln (exp (- l))" using p(1,2) by (simp only: ln_le_cancel_iff exp_gt_zero)
  hence lp: "ln p \<le> - l" by simp
  have "A = ln (1/16) - ln p" unfolding A_def by (rule ln_divide_pos) (use p(1) in simp_all)
  hence a: "ln (1/16) + l \<le> A" using lp by linarith
  have "(1 - 1/16) * (1 - p) \<le> (1 - 1/16 :: real)" using p(1) by simp
  hence "(1 - 1/16 :: real) \<le> (1 - 1/16) / (1 - p)" using p(3) by (simp add: pos_le_divide_eq)
  hence b: "ln (1 - 1/16 :: real) \<le> B" unfolding B_def using p(3) by (simp only: ln_le_cancel_iff)
  have num: "- (3.78 / 16) \<le> (1/16) * ln (1/16) + (1 - 1/16) * ln (1 - 1/16 :: real)"
    by (approximation 20)
  have "(l - 3.78) / 16 = l / 16 - 3.78 / 16" by (simp add: diff_divide_distrib)
  also have "\<dots> \<le> (1/16) * (ln (1/16) + l) + (1 - 1/16) * ln (1 - 1/16 :: real)"
    using num by (simp add: add_divide_distrib)
  also have "\<dots> \<le> (1/16) * A + (1 - 1/16) * B"
    by (intro add_mono mult_left_mono a b) simp_all
  also have "\<dots> = kl_bern (1/16) p" unfolding kl_bern_def A_def B_def ..
  finally show ?thesis .
qed

context hll
begin

text \<open>
  By Lemma 11 (a). With a single register there is no empty register,
  because \<open>n \<ge> 1\<close>.
\<close>

lemma empty_registers_tail:
  assumes l8: "8 \<le> lam"
  shows "measure_pmf.prob \<Omega> {\<omega>. real m / 16 < real (empty_registers \<omega>)}
       \<le> exp (- (real m * (lam - 3.78) / 16))"
proof (cases "m = 1")
  case True
  have "set_pmf \<Omega> \<inter> {\<omega>. real m / 16 < real (empty_registers \<omega>)} = {}"
    using empty_registers_less True by auto
  hence "measure_pmf.prob \<Omega> {\<omega>. real m / 16 < real (empty_registers \<omega>)} = 0"
    by (simp only: measure_pmf_zero_iff)
  thus ?thesis by simp
next
  case False
  hence m2: "2 \<le> m" using m_pos by simp
  note pb = p_empty_bounds[OF m2]
  have "exp (- lam) \<le> exp (- 8 :: real)" using l8 by simp
  also have "\<dots> \<le> (1/16 :: real)" by (approximation 10)
  finally have pq: "p_empty \<le> 1/16" using p_empty_le_exp by simp
  have "measure_pmf.prob \<Omega> {\<omega>. real m / 16 < real (empty_registers \<omega>)}
      \<le> measure_pmf.prob \<Omega> {\<omega>. real m * (1/16) \<le> real (empty_registers \<omega>)}"
    by (intro measure_pmf.finite_measure_mono) auto
  also have "\<dots> \<le> exp (- (real m * kl_bern (1/16) p_empty))"
    by (rule empty_registers_kl_upper[OF m2 pq]) simp
  also have "\<dots> \<le> exp (- (real m * (lam - 3.78) / 16))"
  proof -
    have "(lam - 3.78) / 16 \<le> kl_bern (1/16) p_empty"
      by (rule kl_bern_sixteenth[OF pb(1) p_empty_le_exp pb(2)])
    hence "real m * ((lam - 3.78) / 16) \<le> real m * kl_bern (1/16) p_empty"
      by (intro mult_left_mono) simp_all
    thus ?thesis by simp
  qed
  finally show ?thesis .
qed


subsection \<open>Corollary 4: underestimation for \<open>n \<ge> 8 m\<close>\<close>

interpretation PY: one_summand "preg_pmf lam" ertl_Y lam
  by (rule ertl_Y_summand)

theorem ertl_lower_tail_8:
  fixes \<epsilon> \<eta> :: real
  assumes n8: "8 * m \<le> n" and eps: "0 < \<epsilon>" "\<epsilon> < 1"
    and eta: "\<eta> = \<epsilon> / (1 - \<epsilon>) - 2.35 / 10^4" "0 < \<eta>"
  shows "measure_pmf.prob \<Omega> {\<omega>. ertl_est \<omega> \<le> (1 - \<epsilon>) * ertl_centre}
       \<le> 2 * exp (- (real m * \<eta>^2 / (2 * (1.0851 + 3.145 * \<eta>))))
         + exp (- (real m * (lam - 3.78) / 16))"
proof -
  have l8: "8 \<le> lam" by (rule lam_ge_8[OF n8])
  note P = load8_PY[OF l8]
  define x where "x = real m * ertl_a * \<eta>"
  define V where "V = real m * PY.var"
  define t where "t = x / (V + PY.c * x)"
  define K where "K = lam / (1 + rho16)"
  define s where "s = t * K"
  have mpos: "0 < real m" using m_pos by simp
  have e1: "0 < 1 - \<epsilon>" using eps by simp
  have x_pos: "0 < x" unfolding x_def using mpos P(5) eta(2) by simp
  have V_pos: "0 < V" unfolding V_def using mpos P(1) by simp
  have c_pos: "0 < PY.c" using PY.c_ge_1 by simp
  note BE = bernstein_exponent[OF V_pos c_pos x_pos, folded t_def]
  have t0: "0 \<le> t" using BE(1) by simp
  have K_pos: "0 < K" unfolding K_def using lam_pos rho16_pos by simp
  have s0: "0 \<le> s" unfolding s_def using t0 K_pos by simp

  text \<open>Theorem 5 (i): the chord over \<open>[0, 1/16]\<close>, \<open>\<theta> = 0\<close>, the half-line window.\<close>
  define Eu where "Eu = measure_pmf.expectation (pjoint lam) (\<lambda>y. exp (s * under_U 0 (1/16) 0 y))"
  define \<pi> where "\<pi> = measure_pmf.prob (poisson_pmf (real n)) {n - n..n}"
  define A1 where "A1 = real m * ertl_a / (1 - \<epsilon>)"
  define A2 where "A2 = real m * PY.mu"
  define R where "R = V * t^2 / (2 * (1 - PY.c * t))"
  have T5: "measure_pmf.prob \<Omega> {\<omega>. ertl_est \<omega> \<le> (1 - \<epsilon>) * ertl_centre}
      \<le> measure_pmf.prob \<Omega> {\<omega>. real m * (1/16) < real (empty_registers \<omega>)}
        + measure_pmf.prob \<Omega> {\<omega>. real (empty_registers \<omega>) < real m * 0}
        + exp (- s * (real m * ertl_T / (1 - \<epsilon>) - 0 * real n)) * Eu^m / \<pi>"
    unfolding Eu_def \<pi>_def by (rule ertl_lower_tail_chernoff[OF _ _ _ _ eps s0]) simp_all
  have none: "measure_pmf.prob \<Omega> {\<omega>. real (empty_registers \<omega>) < real m * 0} = 0" by simp
  have "{n - n..n} = {..n}" by auto
  hence half: "1/2 \<le> \<pi>" unfolding \<pi>_def using poisson_le_half[OF n_pos] by simp

  text \<open>The slope of the chord is at most \<open>0.062989\<close>.\<close>
  have phi0: "ertl_phi 0 = 0" by (simp add: ertl_phi_def power_0_left)
  have rho: "chord_rho 0 (1/16) \<le> rho16"
  proof -
    have "ertl_phi (1/16) \<le> 0.062989 * (1/16)" by (rule phi_chord) simp_all
    thus ?thesis unfolding chord_rho_def rho16_def phi0 by simp
  qed
  have U_le: "s * under_U 0 (1/16) 0 y \<le> t * ertl_Y (snd y)" for y :: "nat \<times> nat"
  proof -
    have "under_U 0 (1/16) 0 y = (1/2)^(snd y) + chord_rho 0 (1/16) * of_bool (snd y = 0)"
      by (simp add: under_U_def chord_h_def phi0)
    also have "\<dots> \<le> (1/2)^(snd y) + rho16 * of_bool (snd y = 0)"
      using rho by (intro add_left_mono mult_right_mono) simp_all
    finally have "s * under_U 0 (1/16) 0 y \<le> s * ((1/2)^(snd y) + rho16 * of_bool (snd y = 0))"
      using s0 by (rule mult_left_mono)
    also have "\<dots> = t * ertl_Y (snd y)" by (simp add: s_def K_def ertl_Y_def)
    finally show ?thesis .
  qed

  text \<open>The moment generating function, by the method of Lemma 4.\<close>
  define EY where "EY = measure_pmf.expectation (preg_pmf lam) (\<lambda>M. exp (t * ertl_Y M))"
  have iY0: "integrable (measure_pmf (preg_pmf lam)) (\<lambda>M. exp (t * ertl_Y M))"
    using PY.integrable_exp[of t 0] by simp
  have iY: "integrable (measure_pmf (pjoint lam)) (\<lambda>y. exp (t * ertl_Y (snd y)))"
    by (rule iffD2[OF pjoint_snd(1) iY0])
  have iU: "integrable (measure_pmf (pjoint lam)) (\<lambda>y. exp (s * under_U 0 (1/16) 0 y))"
    by (rule under_mgf(1)[OF _ _ _ s0]) simp_all
  have Eu0: "0 \<le> Eu" unfolding Eu_def by (intro integral_nonneg_AE) simp
  have "Eu \<le> measure_pmf.expectation (pjoint lam) (\<lambda>y. exp (t * ertl_Y (snd y)))"
    unfolding Eu_def by (rule integral_mono[OF iU iY]) (simp add: U_le)
  also have "\<dots> = EY" unfolding EY_def by (rule pjoint_snd(2))
  finally have Eu_le: "Eu \<le> EY" .
  have EY_le: "EY \<le> exp (t * PY.mu) * exp (PY.var * t^2 / (2 * (1 - PY.c * t)))"
  proof -
    have "(\<lambda>M. exp (t * ertl_Y M)) = (\<lambda>M. exp (t * PY.mu) * exp (t * (ertl_Y M - PY.mu)))"
      by (rule ext) (simp add: exp_add[symmetric] algebra_simps)
    hence "EY = exp (t * PY.mu)
        * measure_pmf.expectation (preg_pmf lam) (\<lambda>M. exp (t * (ertl_Y M - PY.mu)))"
      unfolding EY_def by simp
    also have "\<dots> \<le> exp (t * PY.mu) * exp (PY.var * t^2 / (2 * (1 - PY.c * t)))"
      by (intro mult_left_mono PY.mgf_right[OF ertl_Y_dominated P(1) t0 BE(2)]) simp
    finally show ?thesis .
  qed
  have "Eu^m \<le> (exp (t * PY.mu) * exp (PY.var * t^2 / (2 * (1 - PY.c * t))))^m"
    by (rule power_mono[OF order_trans[OF Eu_le EY_le] Eu0])
  also have "\<dots> = exp (t * A2 + R)"
  proof -
    have "(exp (t * PY.mu) * exp (PY.var * t^2 / (2 * (1 - PY.c * t))))^m
        = exp (real m * (t * PY.mu + PY.var * t^2 / (2 * (1 - PY.c * t))))"
      by (simp only: exp_add[symmetric] exp_of_nat_mult[symmetric])
    also have "real m * (t * PY.mu + PY.var * t^2 / (2 * (1 - PY.c * t))) = t * A2 + R"
      unfolding A2_def R_def V_def by (simp add: algebra_simps)
    finally show ?thesis .
  qed
  finally have pw: "Eu^m \<le> exp (t * A2 + R)" .

  text \<open>The level, in terms of the rescaled summand.\<close>
  have gen2: "l / r * (F / (2 * l)) = F / (2 * r)" if "0 < l" "0 < r" for l r F :: real
    using that by (simp add: field_simps)
  have aT: "K * ertl_T = ertl_a"
    unfolding K_def ertl_T_def ertl_a_def by (rule gen2[OF lam_pos]) (use rho16_pos in simp)
  have "s * (real m * ertl_T / (1 - \<epsilon>)) = t * (real m * (K * ertl_T) / (1 - \<epsilon>))"
    unfolding s_def by simp
  hence lev: "- s * (real m * ertl_T / (1 - \<epsilon>) - 0 * real n) = - (t * A1)"
    unfolding aT A1_def by simp
  have mu_le: "A2 \<le> real m * (ertl_a * (1 + 2.35 / 10^4))"
    unfolding A2_def using mpos by (intro mult_left_mono P(4)) simp
  have "x = A1 - real m * (ertl_a * (1 + 2.35 / 10^4))"
    unfolding x_def A1_def eta(1) using e1 by (simp add: field_simps)
  hence lowx: "x \<le> A1 - A2" using mu_le by linarith
  define Bt where "Bt = exp (- s * (real m * ertl_T / (1 - \<epsilon>) - 0 * real n)) * Eu^m"
  have Bt0: "0 \<le> Bt" unfolding Bt_def using Eu0 by simp
  have "Bt \<le> exp (- (t * A1)) * exp (t * A2 + R)"
    unfolding Bt_def lev by (intro mult_left_mono pw) simp
  also have "\<dots> = exp (- (t * (A1 - A2)) + R)"
    unfolding exp_add[symmetric] by (rule arg_cong[where f = exp]) (simp add: algebra_simps)
  also have "\<dots> \<le> exp (- (t * x) + R)"
    using mult_left_mono[OF lowx t0] by simp
  also have "\<dots> = exp (- (x^2) / (2 * (V + PY.c * x)))"
    using BE(3) unfolding R_def by simp
  finally have Bt_le: "Bt \<le> exp (- (x^2) / (2 * (V + PY.c * x)))" .

  text \<open>The numerical bounds on the constants.\<close>
  define den where "den = V + PY.c * x"
  define den2 where "den2 = real m * ertl_a^2 * (1.0851 + 3.145 * \<eta>)"
  have den_pos: "0 < den"
    unfolding den_def using V_pos c_pos x_pos by (intro add_pos_pos mult_pos_pos)
  have "V \<le> real m * (1.0851 * ertl_a^2)"
    unfolding V_def using mpos by (intro mult_left_mono P(2)) simp
  moreover have "PY.c * x \<le> (3.145 * ertl_a) * x"
    using x_pos by (intro mult_right_mono P(3)) simp
  ultimately have "den \<le> real m * (1.0851 * ertl_a^2) + (3.145 * ertl_a) * x"
    unfolding den_def by (rule add_mono)
  also have "\<dots> = den2" unfolding den2_def x_def by (simp add: algebra_simps power2_eq_square)
  finally have den_le: "den \<le> den2" .
  have "x^2 / (2 * den2) \<le> x^2 / (2 * den)"
    using den_pos den_le by (intro divide_left_mono mult_pos_pos) auto
  moreover have "x^2 / (2 * den2) = real m * \<eta>^2 / (2 * (1.0851 + 3.145 * \<eta>))"
  proof -
    have gen: "(M * a * e)^2 / (2 * (M * a^2 * K)) = M * e^2 / (2 * K)"
      if "0 < M" "0 < a" "0 < K" for M a e K :: real
      using that by (simp add: field_simps power2_eq_square)
    have "0 < 1.0851 + 3.145 * \<eta>" using eta(2) by simp
    thus ?thesis unfolding x_def den2_def by (rule gen[OF mpos P(5)])
  qed
  ultimately have ex: "real m * \<eta>^2 / (2 * (1.0851 + 3.145 * \<eta>)) \<le> x^2 / (2 * den)" by simp
  define Bf where "Bf = exp (- (real m * \<eta>^2 / (2 * (1.0851 + 3.145 * \<eta>))))"
  have "Bt \<le> exp (- (x^2 / (2 * den)))" using Bt_le unfolding den_def by simp
  also have "\<dots> \<le> Bf" unfolding Bf_def using ex by simp
  finally have Bt_Bf: "Bt \<le> Bf" .
  have pi_pos: "0 < \<pi>" using half by simp
  have "Bt / \<pi> \<le> Bt / (1/2)" using half Bt0 by (intro divide_left_mono) simp_all
  hence last: "Bt / \<pi> \<le> 2 * Bf" using Bt_Bf by simp

  have first: "measure_pmf.prob \<Omega> {\<omega>. real m * (1/16) < real (empty_registers \<omega>)}
      \<le> exp (- (real m * (lam - 3.78) / 16))"
    using empty_registers_tail[OF l8] by simp
  show ?thesis using T5 first last unfolding none Bt_def Bf_def by linarith
qed


subsection \<open>Corollary 5: a two-sided bound about \<open>n\<close> for \<open>n \<ge> 8 m\<close>\<close>

theorem ertl_two_sided:
  fixes \<epsilon> b :: real
  assumes n8: "8 * m \<le> n" and b: "b = 2.5 / 10^4" and eps: "b \<le> \<epsilon>" "\<epsilon> < 1"
  shows "measure_pmf.prob \<Omega> {\<omega>. \<epsilon> * real n \<le> \<bar>ertl_est \<omega> - real n\<bar>}
       \<le> 5 * exp (- (real m * (\<epsilon> - b)^2 / (2.2 * (1 + 1.45 * \<epsilon>)^2)))"
proof (cases "\<epsilon> = b")
  case True
  have "measure_pmf.prob \<Omega> {\<omega>. \<epsilon> * real n \<le> \<bar>ertl_est \<omega> - real n\<bar>} \<le> 1" by simp
  also have "(1::real) \<le> 5 * exp (- (real m * (\<epsilon> - b)^2 / (2.2 * (1 + 1.45 * \<epsilon>)^2)))"
    using True by simp
  finally show ?thesis .
next
  case False
  define y where "y = \<epsilon> - b"
  define Q where "Q = 2.2 * (1 + 1.45 * \<epsilon>)^2"
  define Bd where "Bd = exp (- (real m * y^2 / Q))"
  have l8: "8 \<le> lam" by (rule lam_ge_8[OF n8])
  have mpos: "0 < real m" using m_pos by simp
  have y_pos: "0 < y" unfolding y_def using eps(1) False by simp
  have b_pos: "0 < b" by (simp add: b)
  have eps0: "0 \<le> \<epsilon>" using eps(1) b_pos by simp
  have y_le: "y \<le> \<epsilon>" unfolding y_def using b_pos by simp
  have Q_eq: "Q = 2.2 + 6.38 * \<epsilon> + 4.6255 * \<epsilon>^2"
    unfolding Q_def by (simp add: field_simps power2_eq_square)
  have Q_pos: "0 < Q" unfolding Q_def using eps0 by simp
  define c where "c = dyadic_F 1 lam * ln 2"
  have "\<bar>c - 1\<bar> \<le> 9.9 / 10^6"
    unfolding c_def using dyadic_sum_bounds_holds lam_pos unfolding dyadic_sum_bounds_def by blast
  hence c_lo: "1 - 9.9 / 10^6 \<le> c" and c_hi: "c \<le> 1 + 9.9 / 10^6" by linarith+
  have c_pos: "0 < c" using c_lo by simp
  have n_eq: "real n = c * ertl_centre"
    unfolding ertl_centre_eq c_def using dyadic_F1_pos[OF lam_pos] by simp
  have cen: "0 < ertl_centre" by (rule ertl_centre_pos)

  text \<open>Overestimation.\<close>
  have up_coef: "1 + y \<le> (1 + \<epsilon>) * c"
  proof -
    have "1 + y = 1 + \<epsilon> - 2.5 / 10^4" by (simp add: y_def b)
    also have "\<dots> \<le> (1 + \<epsilon>) - (1 + \<epsilon>) * (9.9 / 10^6)" using eps(2) by simp
    also have "\<dots> = (1 + \<epsilon>) * (1 - 9.9 / 10^6)" by (simp add: algebra_simps)
    also have "\<dots> \<le> (1 + \<epsilon>) * c" using eps0 by (intro mult_left_mono c_lo) simp
    finally show ?thesis .
  qed
  have up: "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * real n \<le> ertl_est \<omega>} \<le> 2 * Bd"
  proof -
    define d where "d = 2 * (1 + y) * (1.083 * (1 + y) + 0.334 * y)"
    have d_pos: "0 < d" unfolding d_def using y_pos by (intro mult_pos_pos add_pos_pos) auto
    have "d \<le> 2 * (1 + \<epsilon>) * (1.083 * (1 + \<epsilon>) + 0.334 * \<epsilon>)"
      unfolding d_def using y_pos y_le eps0
      by (intro mult_mono add_mono mult_left_mono) auto
    also have "\<dots> = 2.166 + 5 * \<epsilon> + 2.834 * \<epsilon>^2"
      by (simp add: field_simps power2_eq_square)
    also have "\<dots> \<le> 2.2 + 6.38 * \<epsilon> + 4.6255 * \<epsilon>^2" by (rule quad_le[OF eps0]) simp_all
    finally have dQ: "d \<le> Q" by (simp only: Q_eq)
    have "real m * y^2 / Q \<le> real m * y^2 / d"
      using d_pos dQ by (intro divide_left_mono mult_pos_pos) auto
    hence ex: "2 * exp (- (real m * y^2 / d)) \<le> 2 * Bd" unfolding Bd_def by simp
    have sub: "{\<omega>. (1 + \<epsilon>) * real n \<le> ertl_est \<omega>} \<subseteq> {\<omega>. (1 + y) * ertl_centre \<le> ertl_est \<omega>}"
    proof
      fix \<omega> assume "\<omega> \<in> {\<omega>. (1 + \<epsilon>) * real n \<le> ertl_est \<omega>}"
      hence h: "(1 + \<epsilon>) * real n \<le> ertl_est \<omega>" by simp
      have "(1 + y) * ertl_centre \<le> ((1 + \<epsilon>) * c) * ertl_centre"
        using cen by (intro mult_right_mono up_coef) simp
      also have "\<dots> = (1 + \<epsilon>) * real n" by (simp add: n_eq)
      finally show "\<omega> \<in> {\<omega>. (1 + y) * ertl_centre \<le> ertl_est \<omega>}" using h by simp
    qed
    have "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * real n \<le> ertl_est \<omega>}
        \<le> measure_pmf.prob \<Omega> {\<omega>. (1 + y) * ertl_centre \<le> ertl_est \<omega>}"
      by (intro measure_pmf.finite_measure_mono sub) simp
    also have "\<dots> \<le> 2 * exp (- (real m * y^2 / d))"
      unfolding d_def by (rule ertl_upper_tail_8[OF n8 y_pos])
    finally show ?thesis using ex by (rule order_trans)
  qed

  text \<open>Underestimation.\<close>
  define t where "t = y + 2.35 / 10^4"
  define e2 where "e2 = t / (1 + t)"
  have t_pos: "0 < t" unfolding t_def using y_pos by simp
  have e2_pos: "0 < e2" and e2_lt: "e2 < 1" unfolding e2_def using t_pos by simp_all
  have e2_le: "e2 \<le> t"
  proof -
    have "t / (1 + t) \<le> t / 1" using t_pos by (intro divide_left_mono) auto
    thus ?thesis by (simp add: e2_def)
  qed
  have e2_eta: "y = e2 / (1 - e2) - 2.35 / 10^4"
  proof -
    have "1 - e2 = 1 / (1 + t)" unfolding e2_def using t_pos by (simp add: field_simps)
    hence "e2 / (1 - e2) = t" unfolding e2_def using t_pos by simp
    thus ?thesis by (simp add: t_def)
  qed
  have lo_coef: "(1 - \<epsilon>) * c \<le> 1 - e2"
  proof -
    have "(1 - \<epsilon>) * c \<le> (1 - \<epsilon>) * (1 + 9.9 / 10^6)"
      using eps(2) by (intro mult_left_mono c_hi) simp
    also have "\<dots> = (1 - \<epsilon>) + (1 - \<epsilon>) * (9.9 / 10^6)"
      by (simp only: distrib_left mult_1_right)
    also have "\<dots> \<le> (1 - \<epsilon>) + 1 * (9.9 / 10^6)"
      using eps0 by (intro add_left_mono mult_right_mono) auto
    also have "\<dots> \<le> 1 - t" by (simp add: t_def y_def b)
    also have "\<dots> \<le> 1 - e2" using e2_le by simp
    finally show ?thesis .
  qed
  have lo: "measure_pmf.prob \<Omega> {\<omega>. ertl_est \<omega> \<le> (1 - \<epsilon>) * real n} \<le> 2 * Bd + Bd"
  proof -
    define d where "d = 2 * (1.0851 + 3.145 * y)"
    have d_pos: "0 < d" unfolding d_def using y_pos by simp
    have "d = 2.1702 + 6.29 * y" by (simp add: d_def)
    also have "\<dots> \<le> 2.2 + 6.38 * \<epsilon>" using y_le eps0 by simp
    also have "\<dots> \<le> 2.2 + 6.38 * \<epsilon> + 4.6255 * \<epsilon>^2" by simp
    finally have dQ: "d \<le> Q" by (simp only: Q_eq)
    have "real m * y^2 / Q \<le> real m * y^2 / d"
      using d_pos dQ by (intro divide_left_mono mult_pos_pos) auto
    hence ex: "2 * exp (- (real m * y^2 / d)) \<le> 2 * Bd" unfolding Bd_def by simp
    have third: "exp (- (real m * (lam - 3.78) / 16)) \<le> Bd"
    proof -
      have "y^2 \<le> \<epsilon>^2" using y_pos y_le by (intro power_mono) auto
      also have "\<dots> \<le> \<epsilon>" using eps0 eps(2) by (simp add: power2_eq_square mult_left_le)
      also have "\<dots> \<le> 0.55 + 1.595 * \<epsilon> + 1.156375 * \<epsilon>^2"
      proof -
        have "0 + 1 * \<epsilon> + 0 * \<epsilon>^2 \<le> 0.55 + 1.595 * \<epsilon> + 1.156375 * \<epsilon>^2"
          by (rule quad_le[OF eps0]) simp_all
        thus ?thesis by simp
      qed
      also have "\<dots> = Q / 4" unfolding Q_def by (simp add: field_simps power2_eq_square)
      finally have "y^2 / Q \<le> 1 / 4" using Q_pos by (simp add: field_simps)
      hence "real m * (y^2 / Q) \<le> real m * (1 / 4)" using mpos by (intro mult_left_mono) auto
      also have "\<dots> \<le> real m * ((lam - 3.78) / 16)"
        using l8 mpos by (intro mult_left_mono) auto
      finally have "real m * y^2 / Q \<le> real m * (lam - 3.78) / 16" by simp
      thus ?thesis unfolding Bd_def by simp
    qed
    have sub: "{\<omega>. ertl_est \<omega> \<le> (1 - \<epsilon>) * real n} \<subseteq> {\<omega>. ertl_est \<omega> \<le> (1 - e2) * ertl_centre}"
    proof
      fix \<omega> assume "\<omega> \<in> {\<omega>. ertl_est \<omega> \<le> (1 - \<epsilon>) * real n}"
      hence h: "ertl_est \<omega> \<le> (1 - \<epsilon>) * real n" by simp
      have "(1 - \<epsilon>) * real n = ((1 - \<epsilon>) * c) * ertl_centre" by (simp add: n_eq)
      also have "\<dots> \<le> (1 - e2) * ertl_centre"
        using cen by (intro mult_right_mono lo_coef) simp
      finally show "\<omega> \<in> {\<omega>. ertl_est \<omega> \<le> (1 - e2) * ertl_centre}" using h by simp
    qed
    have "measure_pmf.prob \<Omega> {\<omega>. ertl_est \<omega> \<le> (1 - \<epsilon>) * real n}
        \<le> measure_pmf.prob \<Omega> {\<omega>. ertl_est \<omega> \<le> (1 - e2) * ertl_centre}"
      by (intro measure_pmf.finite_measure_mono sub) simp
    also have "\<dots> \<le> 2 * exp (- (real m * y^2 / (2 * (1.0851 + 3.145 * y))))
        + exp (- (real m * (lam - 3.78) / 16))"
      by (rule ertl_lower_tail_8[OF n8 e2_pos e2_lt e2_eta y_pos])
    also have "\<dots> \<le> 2 * Bd + Bd"
      using ex third unfolding d_def by (intro add_mono) simp_all
    finally show ?thesis .
  qed

  text \<open>The two tails together.\<close>
  have npos: "0 < real n" using n_pos by simp
  have "{\<omega>. \<epsilon> * real n \<le> \<bar>ertl_est \<omega> - real n\<bar>}
      \<subseteq> {\<omega>. (1 + \<epsilon>) * real n \<le> ertl_est \<omega>} \<union> {\<omega>. ertl_est \<omega> \<le> (1 - \<epsilon>) * real n}"
    by (auto simp: abs_le_iff algebra_simps abs_real_def split: if_splits)
  hence "measure_pmf.prob \<Omega> {\<omega>. \<epsilon> * real n \<le> \<bar>ertl_est \<omega> - real n\<bar>}
      \<le> measure_pmf.prob \<Omega> ({\<omega>. (1 + \<epsilon>) * real n \<le> ertl_est \<omega>}
          \<union> {\<omega>. ertl_est \<omega> \<le> (1 - \<epsilon>) * real n})"
    by (intro measure_pmf.finite_measure_mono) simp_all
  also have "\<dots> \<le> measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * real n \<le> ertl_est \<omega>}
      + measure_pmf.prob \<Omega> {\<omega>. ertl_est \<omega> \<le> (1 - \<epsilon>) * real n}"
    by (rule measure_Un_le) simp_all
  also have "\<dots> \<le> 2 * Bd + (2 * Bd + Bd)" by (rule add_mono[OF up lo])
  also have "\<dots> = 5 * Bd" by simp
  finally show ?thesis unfolding Bd_def Q_def y_def .
qed

end

end
