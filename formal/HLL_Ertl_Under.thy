section \<open>Ertl's estimator: underestimation in general\<close>

text \<open>
  This theory proves Theorem 5 of the paper, the bound for underestimation
  at every cardinality, in both of its forms, and Lemma 11 (b) on the
  number of empty registers. The correction function is replaced by its
  chord over an interval \<open>[a, x\<^sub>1]\<close>, which lies above it there because the
  function is convex; the two events that the fraction of empty registers
  leaves the interval are kept as they are, and the third event, that the
  sum of the chord summands is large, is decreasing and is transferred to
  the Poisson model with a window \<open>[n - w, n]\<close>. As for Theorem 4, the
  moment generating function of the sum with its adjustment term is
  computed by tilting.

  The Chernoff form (i) is stated for every \<open>s \<ge> 0\<close>, which is the same as
  the infimum in the paper. The Bernstein form (ii) assumes the moment
  condition of the paper for the positive part of the centred summand;
  it is proved as in the paper, as a bound for the last term of form (i)
  at a suitable \<open>s\<close>, and the bound for the probability follows.
  Because the difference \<open>n - w\<close> is that of natural numbers, the width
  \<open>w = n\<close> gives the half-line window, which the paper allows when there is
  no adjustment.

  Lemma 11 (a), the bound for the number of empty registers by negative
  association in terms of the Kullback--Leibler divergence, belongs to the
  analysis of linear counting and is proved in the theory
  \<open>HLL_Linear_Counting\<close>. Corollary 4 is proved directly in the theory
  \<open>HLL_Ertl_Bounds\<close> and not derived from Theorem 5.
\<close>

theory HLL_Ertl_Under
  imports HLL_Ertl_Adjusted
begin

subsection \<open>The correction function lies below its chords\<close>

lemma power_chord:
  fixes a x b :: real
  assumes a: "0 \<le> a" and ax: "a \<le> x" and xb: "x \<le> b" and ab: "a < b"
  shows "x^N \<le> a^N + (b^N - a^N) / (b - a) * (x - a)"
proof (cases N)
  case 0
  thus ?thesis by simp
next
  case (Suc n)
  define Sx where "Sx = (\<Sum>p<Suc n. x^p * a^(n - p))"
  define Sb where "Sb = (\<Sum>p<Suc n. b^p * a^(n - p))"
  have x0: "0 \<le> x" using a ax by simp
  have "Sx \<le> Sb"
    unfolding Sx_def Sb_def using a x0 xb by (intro sum_mono mult_right_mono power_mono) simp_all
  hence "(x - a) * Sx \<le> (x - a) * Sb" using ax by (intro mult_left_mono) simp_all
  moreover have "x^(Suc n) - a^(Suc n) = (x - a) * Sx" unfolding Sx_def by (rule diff_power_eq_sum)
  moreover have "b^(Suc n) - a^(Suc n) = (b - a) * Sb" unfolding Sb_def by (rule diff_power_eq_sum)
  moreover have "((b - a) * Sb) / (b - a) = Sb" using ab by simp
  ultimately have "x^(Suc n) - a^(Suc n) \<le> (b^(Suc n) - a^(Suc n)) / (b - a) * (x - a)"
    by (simp add: mult.commute)
  thus ?thesis unfolding Suc by simp
qed

lemma phi_mono:
  fixes a b :: real
  assumes "0 \<le> a" "a \<le> b" "b < 1"
  shows "ertl_phi a \<le> ertl_phi b"
  unfolding ertl_phi_def
proof (rule suminf_le)
  show "summable (\<lambda>k. 2^k * a^(2^(Suc k)))" using assms by (intro phi_summable) simp_all
  show "summable (\<lambda>k. 2^k * b^(2^(Suc k)))" using assms by (intro phi_summable) simp_all
  show "2^k * a^(2^(Suc k)) \<le> 2^k * b^(2^(Suc k))" for k :: nat
    using assms by (intro mult_left_mono power_mono) simp_all
qed

lemma phi_chord_general:
  fixes a x b :: real
  assumes a: "0 \<le> a" and ax: "a \<le> x" and xb: "x \<le> b" and ab: "a < b" and b1: "b < 1"
  shows "ertl_phi x \<le> ertl_phi a + (ertl_phi b - ertl_phi a) / (b - a) * (x - a)"
proof -
  define c where "c = (x - a) / (b - a)"
  define t where "t y k = 2^k * y^(2^(Suc k))" for y :: real and k :: nat
  have lin: "A + (B - A) / (b - a) * (x - a) = (1 - c) * A + c * B" for A B :: real
  proof -
    have "(B - A) / (b - a) * (x - a) = (B - A) * c" unfolding c_def by simp
    thus ?thesis by (simp add: algebra_simps)
  qed
  have sa: "summable (t a)" unfolding t_def using a ab b1 by (intro phi_summable) simp_all
  have sx: "summable (t x)" unfolding t_def using a ax xb b1 by (intro phi_summable) simp_all
  have sb: "summable (t b)" unfolding t_def using a ab b1 by (intro phi_summable) simp_all
  have pa: "ertl_phi a = suminf (t a)" unfolding ertl_phi_def t_def ..
  have px: "ertl_phi x = suminf (t x)" unfolding ertl_phi_def t_def ..
  have pb: "ertl_phi b = suminf (t b)" unfolding ertl_phi_def t_def ..
  have tw: "t x k \<le> (1 - c) * t a k + c * t b k" for k
  proof -
    define N where "N = (2::nat)^(Suc k)"
    have "x^N \<le> a^N + (b^N - a^N) / (b - a) * (x - a)" by (rule power_chord[OF a ax xb ab])
    also have "\<dots> = (1 - c) * a^N + c * b^N" by (rule lin)
    finally have "2^k * x^N \<le> 2^k * ((1 - c) * a^N + c * b^N)" by (intro mult_left_mono) simp_all
    thus ?thesis unfolding t_def N_def by (simp add: algebra_simps)
  qed
  have sr: "summable (\<lambda>k. (1 - c) * t a k + c * t b k)"
    by (intro summable_add summable_mult sa sb)
  have "suminf (t x) \<le> (\<Sum>k. (1 - c) * t a k + c * t b k)" by (intro suminf_le tw sx sr)
  also have "\<dots> = (\<Sum>k. (1 - c) * t a k) + (\<Sum>k. c * t b k)"
    by (rule suminf_add[symmetric]) (intro summable_mult sa sb)+
  also have "\<dots> = (1 - c) * suminf (t a) + c * suminf (t b)"
    by (simp only: suminf_mult[OF sa] suminf_mult[OF sb])
  finally have "ertl_phi x \<le> (1 - c) * ertl_phi a + c * ertl_phi b" by (simp only: pa px pb)
  also have "\<dots> = ertl_phi a + (ertl_phi b - ertl_phi a) / (b - a) * (x - a)"
    by (rule lin[symmetric])
  finally show ?thesis .
qed


subsection \<open>The right bound from a condition on the moments\<close>

lemma exp_remainder_sums:
  fixes y :: real
  shows "(\<lambda>q. y^(q + 3) / fact (q + 3)) sums (exp y - 1 - y - y^2 / 2)"
proof -
  have "(\<lambda>k. y^k /\<^sub>R fact k) sums exp y" by (rule exp_converges)
  hence "(\<lambda>k. y^(k + 3) /\<^sub>R fact (k + 3)) sums (exp y - (\<Sum>i<3. y^i /\<^sub>R fact i))"
    by (rule sums_split_initial_segment)
  moreover have "(\<Sum>i<3. y^i /\<^sub>R fact i) = 1 + y + y^2 / 2"
  proof -
    have "{..<3::nat} = {0, 1, 2}" by auto
    hence "(\<Sum>i<3. y^i /\<^sub>R fact i) = y^0 /\<^sub>R fact 0 + (y^1 /\<^sub>R fact 1 + y^2 /\<^sub>R fact 2)"
      by simp
    also have "\<dots> = 1 + y + y^2 / 2" by (simp add: fact_numeral)
    finally show ?thesis .
  qed
  ultimately have "(\<lambda>k. y^(k + 3) /\<^sub>R fact (k + 3)) sums (exp y - (1 + y + y^2 / 2))"
    by (simp only:)
  moreover have "y^(k + 3) /\<^sub>R fact (k + 3) = y^(k + 3) / fact (k + 3)" for k :: nat
    by (simp only: real_scaleR_def inverse_eq_divide times_divide_eq_left mult_1)
  moreover have "exp y - (1 + y + y^2 / 2) = exp y - 1 - y - y^2 / 2" by (simp only: diff_diff_eq)
  ultimately show ?thesis by (simp only:)
qed

text \<open>
  The bound on the moment generating function in the proof of Theorem 5
  (ii): a centred variable whose positive part satisfies Bernstein's
  moment condition with the constant \<open>c\<close>.
\<close>

lemma mgf_right_moments:
  fixes X :: "'a \<Rightarrow> real" and v c s :: real
  assumes intX: "integrable (measure_pmf p) X"
    and int2: "integrable (measure_pmf p) (\<lambda>\<omega>. (X \<omega>)^2)"
    and mean0: "measure_pmf.expectation p X = 0"
    and var: "measure_pmf.expectation p (\<lambda>\<omega>. (X \<omega>)^2) = v"
    and c: "0 < c"
    and intq: "\<And>q. 3 \<le> q \<Longrightarrow> integrable (measure_pmf p) (\<lambda>\<omega>. (max (X \<omega>) 0)^q)"
    and mom: "\<And>q. 3 \<le> q \<Longrightarrow>
        measure_pmf.expectation p (\<lambda>\<omega>. (max (X \<omega>) 0)^q) \<le> 1/2 * fact q * v * c^(q - 2)"
    and s: "0 \<le> s" "s < 1 / c"
  shows "integrable (measure_pmf p) (\<lambda>\<omega>. exp (s * X \<omega>))"
    and "measure_pmf.expectation p (\<lambda>\<omega>. exp (s * X \<omega>)) \<le> exp (v * s^2 / (2 * (1 - c * s)))"
proof -
  define R where "R = (\<lambda>x::real. exp x - 1 - x - x^2 / 2)"
  define Xp where "Xp \<omega> = max (X \<omega>) 0" for \<omega>
  define d where "d = 1 - c * s"
  define r where "r = v * s^3 * c / (2 * d)"
  have v0: "0 \<le> v" unfolding var[symmetric] by (rule integral_nonneg_AE) simp
  have cs: "c * s < 1" using s c by (simp add: field_simps)
  have cs0: "0 \<le> c * s" using s c by simp
  have d_pos: "0 < d" unfolding d_def using cs by simp
  have r0: "0 \<le> r" unfolding r_def using v0 s c d_pos by simp
  have Xp0: "0 \<le> Xp \<omega>" for \<omega> by (simp add: Xp_def)
  have R_nonneg: "0 \<le> R x" if "0 \<le> x" for x
    unfolding R_def using exp_lower_Taylor_quadratic[OF that] by simp
  have Rnn: "(\<integral>\<^sup>+\<omega>. ennreal (R (s * Xp \<omega>)) \<partial>measure_pmf p) \<le> ennreal r"
  proof -
    define t where "t q \<omega> = (s * Xp \<omega>)^(q + 3) / fact (q + 3)" for q :: nat and \<omega>
    have t0: "0 \<le> t q \<omega>" for q \<omega> unfolding t_def using s Xp0 by simp
    have pt: "ennreal (R (s * Xp \<omega>)) = (\<Sum>q. ennreal (t q \<omega>))" for \<omega>
    proof -
      have "(\<lambda>q. t q \<omega>) sums R (s * Xp \<omega>)" unfolding t_def R_def by (rule exp_remainder_sums)
      thus ?thesis by (intro suminf_ennreal_eq[symmetric] t0)
    qed
    have tm: "(\<integral>\<^sup>+\<omega>. ennreal (t q \<omega>) \<partial>measure_pmf p) \<le> ennreal (v * s^3 * c / 2 * (c * s)^q)" for q
    proof -
      define K where "K = s^(q + 3) / fact (q + 3)"
      have K0: "0 \<le> K" unfolding K_def using s by simp
      have iq: "integrable (measure_pmf p) (\<lambda>\<omega>. (Xp \<omega>)^(q + 3))"
        unfolding Xp_def by (rule intq) simp
      have tq: "t q = (\<lambda>\<omega>. K * (Xp \<omega>)^(q + 3))"
        by (rule ext) (simp add: t_def K_def power_mult_distrib)
      have it: "integrable (measure_pmf p) (t q)" unfolding tq using iq by simp
      have m3: "measure_pmf.expectation p (\<lambda>\<omega>. (Xp \<omega>)^(q + 3))
          \<le> 1/2 * fact (q + 3) * v * c^(q + 3 - 2)"
        unfolding Xp_def by (rule mom) simp
      have "measure_pmf.expectation p (t q) = K * measure_pmf.expectation p (\<lambda>\<omega>. (Xp \<omega>)^(q + 3))"
        unfolding tq by simp
      also have "\<dots> \<le> K * (1/2 * fact (q + 3) * v * c^(q + 3 - 2))"
        by (intro mult_left_mono m3 K0)
      also have "\<dots> = v * s^3 * c / 2 * (c * s)^q"
      proof -
        have "(fact (q + 3) :: real) \<noteq> 0" by simp
        hence "K * (1/2 * fact (q + 3) * v * c^(q + 3 - 2)) = s^(q + 3) * (1/2 * v * c^(q + 1))"
          unfolding K_def by simp
        also have "\<dots> = v * s^3 * c / 2 * (c * s)^q"
          by (simp add: power_add power_mult_distrib)
        finally show ?thesis .
      qed
      finally have le: "measure_pmf.expectation p (t q) \<le> v * s^3 * c / 2 * (c * s)^q" .
      have "(\<integral>\<^sup>+\<omega>. ennreal (t q \<omega>) \<partial>measure_pmf p) = ennreal (measure_pmf.expectation p (t q))"
        by (rule nn_integral_eq_integral[OF it]) (simp add: t0)
      also have "\<dots> \<le> ennreal (v * s^3 * c / 2 * (c * s)^q)" using le by (rule ennreal_leI)
      finally show ?thesis .
    qed
    have g0: "0 \<le> v * s^3 * c / 2 * (c * s)^q" for q using v0 s c by simp
    have geo: "(\<lambda>q. v * s^3 * c / 2 * (c * s)^q) sums (v * s^3 * c / 2 * (1 / (1 - c * s)))"
      using cs cs0 by (intro sums_mult geometric_sums) simp
    have "(\<integral>\<^sup>+\<omega>. ennreal (R (s * Xp \<omega>)) \<partial>measure_pmf p)
        = (\<integral>\<^sup>+\<omega>. (\<Sum>q. ennreal (t q \<omega>)) \<partial>measure_pmf p)"
      by (simp only: pt)
    also have "\<dots> = (\<Sum>q. \<integral>\<^sup>+\<omega>. ennreal (t q \<omega>) \<partial>measure_pmf p)"
      by (rule nn_integral_suminf) simp
    also have "\<dots> \<le> (\<Sum>q. ennreal (v * s^3 * c / 2 * (c * s)^q))"
      by (intro suminf_le tm) simp_all
    also have "\<dots> = ennreal (v * s^3 * c / 2 * (1 / (1 - c * s)))"
      by (rule suminf_ennreal_eq[OF g0 geo])
    also have "v * s^3 * c / 2 * (1 / (1 - c * s)) = r" unfolding r_def d_def by simp
    finally show ?thesis .
  qed
  have intR: "integrable (measure_pmf p) (\<lambda>\<omega>. R (s * Xp \<omega>))"
  proof (rule integrableI_bounded)
    have "(\<integral>\<^sup>+\<omega>. ennreal (norm (R (s * Xp \<omega>))) \<partial>measure_pmf p)
        = (\<integral>\<^sup>+\<omega>. ennreal (R (s * Xp \<omega>)) \<partial>measure_pmf p)"
      using R_nonneg s Xp0 by (intro nn_integral_cong) simp
    also have "\<dots> \<le> ennreal r" by (rule Rnn)
    also have "\<dots> < \<infinity>" by simp
    finally show "(\<integral>\<^sup>+\<omega>. ennreal (norm (R (s * Xp \<omega>))) \<partial>measure_pmf p) < \<infinity>" .
  qed simp
  have ER: "measure_pmf.expectation p (\<lambda>\<omega>. R (s * Xp \<omega>)) \<le> r"
  proof -
    have "ennreal (measure_pmf.expectation p (\<lambda>\<omega>. R (s * Xp \<omega>)))
        = (\<integral>\<^sup>+\<omega>. ennreal (R (s * Xp \<omega>)) \<partial>measure_pmf p)"
      by (rule nn_integral_eq_integral[symmetric, OF intR]) (use R_nonneg s Xp0 in simp)
    also have "\<dots> \<le> ennreal r" by (rule Rnn)
    finally show ?thesis using r0 by (simp add: ennreal_le_iff)
  qed
  define B where "B \<omega> = 1 + s * X \<omega> + s^2 / 2 * (X \<omega>)^2 + R (s * Xp \<omega>)" for \<omega>
  have ptw: "exp (s * X \<omega>) \<le> B \<omega>" for \<omega>
  proof (cases "0 \<le> X \<omega>")
    case True
    hence "Xp \<omega> = X \<omega>" by (simp add: Xp_def)
    thus ?thesis unfolding B_def R_def by (simp add: power_mult_distrib)
  next
    case False
    hence neg: "s * X \<omega> \<le> 0" using s by (simp add: mult_nonneg_nonpos)
    have "Xp \<omega> = 0" using False by (simp add: Xp_def)
    hence "R (s * Xp \<omega>) = 0" by (simp add: R_def)
    thus ?thesis unfolding B_def using exp_le_taylor2_nonpos[OF neg] by (simp add: power_mult_distrib)
  qed
  have intB: "integrable (measure_pmf p) B"
    unfolding B_def
    by (intro Bochner_Integration.integrable_add integrable_mult_right intX int2 intR) simp
  show intE: "integrable (measure_pmf p) (\<lambda>\<omega>. exp (s * X \<omega>))"
  proof (rule Bochner_Integration.integrable_bound[OF intB])
    show "AE \<omega> in measure_pmf p. norm (exp (s * X \<omega>)) \<le> norm (B \<omega>)"
    proof (rule AE_I2)
      fix \<omega>
      have "0 < exp (s * X \<omega>)" by simp
      thus "norm (exp (s * X \<omega>)) \<le> norm (B \<omega>)" using ptw[of \<omega>] by simp
    qed
  qed simp
  have "measure_pmf.expectation p (\<lambda>\<omega>. exp (s * X \<omega>)) \<le> measure_pmf.expectation p B"
    by (intro integral_mono intE intB ptw)
  also have "\<dots> = 1 + s * measure_pmf.expectation p X
      + s^2 / 2 * measure_pmf.expectation p (\<lambda>\<omega>. (X \<omega>)^2)
      + measure_pmf.expectation p (\<lambda>\<omega>. R (s * Xp \<omega>))"
    unfolding B_def using intX int2 intR by simp
  also have "\<dots> \<le> 1 + s^2 / 2 * v + r" using ER by (simp add: mean0 var)
  also have "\<dots> = 1 + v * s^2 / (2 * d)"
  proof -
    have e3: "v * s^3 * c = v * s^2 * (1 - d)"
      by (simp add: d_def power3_eq_cube power2_eq_square algebra_simps)
    have "s^2 / 2 * v + v * s^2 * (1 - d) / (2 * d) = v * s^2 / (2 * d)"
      using d_pos by (simp add: field_simps)
    thus ?thesis unfolding r_def e3 by simp
  qed
  also have "\<dots> \<le> exp (v * s^2 / (2 * d))"
    using exp_ge_add_one_self[of "v * s^2 / (2 * d)"] by simp
  finally show "measure_pmf.expectation p (\<lambda>\<omega>. exp (s * X \<omega>)) \<le> exp (v * s^2 / (2 * (1 - c * s)))"
    unfolding d_def .
qed


lemma chernoff_pmf:
  fixes f :: "'a \<Rightarrow> real" and s t :: real
  assumes s: "0 \<le> s" and int: "integrable (measure_pmf p) (\<lambda>x. exp (s * f x))"
  shows "measure_pmf.prob p {x. t \<le> f x} \<le> exp (- s * t) * measure_pmf.expectation p (\<lambda>x. exp (s * f x))"
proof (cases "s = 0")
  case True
  thus ?thesis by simp
next
  case False
  hence sp: "0 < s" using s by simp
  have "measure_pmf.prob p {x \<in> UNIV. t \<le> f x}
      \<le> exp (- s * t) * set_lebesgue_integral (measure_pmf p) UNIV (\<lambda>x. exp (s * f x))"
    by (rule measure_pmf.Chernoff_ineq_ge[OF sp]) (use int in \<open>auto simp: set_integrable_def\<close>)
  thus ?thesis by (simp add: set_lebesgue_integral_def)
qed

lemma bern_exponent:
  fixes M T e v c :: real
  assumes "0 < M" "0 < T"
  shows "(M * T * e)^2 / (2 * (M * v + c * (M * T * e))) = M * e^2 / (2 * (v / T^2 + c / T * e))"
proof -
  have k: "M * T^2 \<noteq> 0" using assms by simp
  have T0: "T \<noteq> 0" using assms by simp
  have d: "2 * (M * v + c * (M * T * e)) = (M * T^2) * (2 * (v / T^2 + c / T * e))"
    using T0 by (simp add: field_simps power2_eq_square)
  have n: "(M * T * e)^2 = (M * T^2) * (M * e^2)"
    by (simp add: power2_eq_square algebra_simps)
  show ?thesis unfolding d n by (rule mult_divide_mult_cancel_left[OF k])
qed


subsection \<open>The chord and its summand\<close>

text \<open>
  The slope \<open>\<rho>\<close> of the chord of \<open>\<phi>\<close> over \<open>[a, x\<^sub>1]\<close> and the function \<open>h\<close> of
  Theorem 5 of the paper.
\<close>

definition chord_rho :: "real \<Rightarrow> real \<Rightarrow> real" where
  "chord_rho a x1 = (ertl_phi x1 - ertl_phi a) / (x1 - a)"

definition chord_h :: "real \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> real" where
  "chord_h a x1 k = (1/2)^k + chord_rho a x1 * (of_bool (k = 0) - a) + ertl_phi a"

lemma chord_rho_nonneg:
  assumes "0 \<le> a" "a < x1" "x1 < 1"
  shows "0 \<le> chord_rho a x1"
proof -
  have "ertl_phi a \<le> ertl_phi x1" using assms by (intro phi_mono) simp_all
  thus ?thesis unfolding chord_rho_def using assms by simp
qed

lemma chord_h_antimono:
  assumes a: "0 \<le> a" "a < x1" "x1 < 1" and k: "k \<le> k'"
  shows "chord_h a x1 k' \<le> chord_h a x1 k"
proof -
  have r: "0 \<le> chord_rho a x1" by (rule chord_rho_nonneg[OF a])
  have "(1/2 :: real)^k' \<le> (1/2)^k" using k by (intro power_decreasing) auto
  moreover have "chord_rho a x1 * (of_bool (k' = 0) - a) \<le> chord_rho a x1 * (of_bool (k = 0) - a)"
    using k r by (intro mult_left_mono) auto
  ultimately show ?thesis unfolding chord_h_def by linarith
qed

lemma chord_h_abs:
  assumes a: "0 \<le> a" "a < x1" "x1 < 1"
  shows "\<bar>chord_h a x1 k\<bar> \<le> 1 + chord_rho a x1 + ertl_phi a"
proof -
  define r where "r = chord_rho a x1"
  define u :: real where "u = of_bool (k = 0) - a"
  have r0: "0 \<le> r" unfolding r_def by (rule chord_rho_nonneg[OF a])
  have p0: "0 \<le> ertl_phi a" using a by (intro phi_nonneg) simp_all
  define H where "H = (1/2 :: real)^k"
  have h0: "0 \<le> H" and h1: "H \<le> 1" unfolding H_def by (simp_all add: power_le_one)
  have u1: "u \<le> 1" and u2: "- 1 \<le> u" unfolding u_def using a by (cases "k = 0"; simp)+
  have "r * u \<le> r * 1" using r0 u1 by (rule mult_left_mono[rotated])
  moreover have "r * (- 1) \<le> r * u" using r0 u2 by (rule mult_left_mono[rotated])
  ultimately have "- r \<le> r * u" "r * u \<le> r" by simp_all
  hence "\<bar>H + r * u + ertl_phi a\<bar> \<le> 1 + r + ertl_phi a"
    unfolding abs_le_iff using p0 h0 h1 by linarith
  thus ?thesis unfolding chord_h_def r_def u_def H_def .
qed

context hll
begin

text \<open>The moment generating function of a sum over the registers plus a multiple of the
  number of items, by tilting.\<close>

lemma pjoint_mgf_nn:
  fixes g :: "nat \<Rightarrow> real" and tau :: real
  shows "(\<integral>\<^sup>+y. ennreal (exp (g (snd y) + tau * (real (fst y) - lam))) \<partial>measure_pmf (pjoint lam))
       = ennreal (exp (- (tau * lam)) * exp (lam * (exp tau - 1)))
         * (\<integral>\<^sup>+M. ennreal (exp (g M)) \<partial>measure_pmf (preg_pmf (lam * exp tau)))"
proof -
  define z where "z = exp tau"
  define c1 where "c1 = exp (- (tau * lam))"
  define e1 where "e1 = exp (lam * (z - 1))"
  define f where "f M = ennreal (exp (g M))" for M :: nat
  have z0: "0 < z" by (simp add: z_def)
  have c10: "0 \<le> c1" by (simp add: c1_def)
  have e10: "0 \<le> e1" by (simp add: e1_def)
  have zk: "z^k = exp (tau * real k)" for k
  proof -
    have "z^k = exp (real k * tau)" unfolding z_def by (rule exp_of_nat_mult[symmetric])
    thus ?thesis by (simp add: mult.commute)
  qed
  have pt: "ennreal (exp (g (snd y) + tau * (real (fst y) - lam)))
      = ennreal c1 * (ennreal (z^(fst y)) * f (snd y))" for y :: "nat \<times> nat"
  proof -
    define E where "E = exp (g (snd y))"
    have zk0: "0 \<le> z^(fst y)" using z0 by simp
    have E0: "0 \<le> E" by (simp add: E_def)
    have "g (snd y) + tau * (real (fst y) - lam) = - (tau * lam) + (tau * real (fst y) + g (snd y))"
      by (simp add: algebra_simps)
    hence "exp (g (snd y) + tau * (real (fst y) - lam)) = c1 * (z^(fst y) * E)"
      by (simp only: exp_add c1_def zk E_def)
    hence "ennreal (exp (g (snd y) + tau * (real (fst y) - lam))) = ennreal (c1 * (z^(fst y) * E))"
      by simp
    also have "\<dots> = ennreal c1 * ennreal (z^(fst y) * E)"
      by (rule ennreal_mult[OF c10]) (use zk0 E0 in simp)
    also have "ennreal (z^(fst y) * E) = ennreal (z^(fst y)) * ennreal E"
      by (rule ennreal_mult[OF zk0 E0])
    finally show ?thesis by (simp only: f_def E_def)
  qed
  have "(\<integral>\<^sup>+y. ennreal (exp (g (snd y) + tau * (real (fst y) - lam))) \<partial>measure_pmf (pjoint lam))
      = (\<integral>\<^sup>+y. ennreal c1 * (ennreal (z^(fst y)) * f (snd y)) \<partial>measure_pmf (pjoint lam))"
    by (simp only: pt)
  also have "\<dots> = ennreal c1 * (\<integral>\<^sup>+y. ennreal (z^(fst y)) * f (snd y) \<partial>measure_pmf (pjoint lam))"
    by (rule nn_integral_cmult) simp
  also have "\<dots> = ennreal c1 * (ennreal e1 * (\<integral>\<^sup>+M. f M \<partial>measure_pmf (preg_pmf (lam * z))))"
    unfolding e1_def by (simp only: pjoint_tilt[OF lam_pos z0])
  also have "\<dots> = ennreal (c1 * e1) * (\<integral>\<^sup>+M. f M \<partial>measure_pmf (preg_pmf (lam * z)))"
    by (simp only: ennreal_mult[OF c10 e10] mult.assoc)
  finally show ?thesis unfolding c1_def e1_def z_def f_def .
qed

lemma joint_mgf_nn:
  fixes g :: "nat \<Rightarrow> real" and tau :: real
  shows "(\<integral>\<^sup>+x. ennreal (exp ((\<Sum>j<m. g (snd x j)) + tau * (real (fst x) - real n)))
            \<partial>measure_pmf (poi_joint m (real n)))
       = (\<integral>\<^sup>+y. ennreal (exp (g (snd y) + tau * (real (fst y) - lam))) \<partial>measure_pmf (pjoint lam))^m"
proof -
  let ?P = "poi_joint m (real n)"
  define z where "z = exp tau"
  define c1 where "c1 = exp (- (tau * lam))"
  define e1 where "e1 = exp (lam * (z - 1))"
  define f where "f M = ennreal (exp (g M))" for M :: nat
  define I where "I = (\<integral>\<^sup>+M. f M \<partial>measure_pmf (preg_pmf (lam * z)))"
  define G where "G v = (\<Prod>j<m. f (v j))" for v :: "nat \<Rightarrow> nat"
  have z0: "0 < z" by (simp add: z_def)
  have c10: "0 \<le> c1" by (simp add: c1_def)
  have e10: "0 \<le> e1" by (simp add: e1_def)
  have rn: "0 < real n" using n_pos by simp
  have ml: "real m * lam = real n" using m_pos by (simp add: lam_def)
  have zk: "z^k = exp (tau * real k)" for k
  proof -
    have "z^k = exp (real k * tau)" unfolding z_def by (rule exp_of_nat_mult[symmetric])
    thus ?thesis by (simp add: mult.commute)
  qed
  have cm: "c1^m = exp (- (tau * real n))"
  proof -
    have "c1^m = exp (real m * (- (tau * lam)))" unfolding c1_def by (rule exp_of_nat_mult[symmetric])
    also have "real m * (- (tau * lam)) = - (tau * (real m * lam))" by (simp add: algebra_simps)
    finally show ?thesis by (simp only: ml)
  qed
  have pt: "ennreal (exp ((\<Sum>j<m. g (snd x j)) + tau * (real (fst x) - real n)))
      = ennreal (c1^m) * (ennreal (z^(fst x)) * G (snd x))" for x :: "nat \<times> (nat \<Rightarrow> nat)"
  proof -
    define E where "E = (\<Prod>j<m. exp (g (snd x j)))"
    have zk0: "0 \<le> z^(fst x)" using z0 by simp
    have E0: "0 \<le> E" unfolding E_def by (intro prod_nonneg) simp
    have cm0: "0 \<le> c1^m" using c10 by simp
    have "(\<Sum>j<m. g (snd x j)) + tau * (real (fst x) - real n)
        = - (tau * real n) + (tau * real (fst x) + (\<Sum>j<m. g (snd x j)))"
      by (simp add: algebra_simps)
    hence "exp ((\<Sum>j<m. g (snd x j)) + tau * (real (fst x) - real n)) = c1^m * (z^(fst x) * E)"
      by (simp only: exp_add exp_sum[OF finite_lessThan] cm zk E_def)
    hence "ennreal (exp ((\<Sum>j<m. g (snd x j)) + tau * (real (fst x) - real n)))
        = ennreal (c1^m * (z^(fst x) * E))"
      by simp
    also have "\<dots> = ennreal (c1^m) * ennreal (z^(fst x) * E)"
      by (rule ennreal_mult[OF cm0]) (use zk0 E0 in simp)
    also have "ennreal (z^(fst x) * E) = ennreal (z^(fst x)) * ennreal E"
      by (rule ennreal_mult[OF zk0 E0])
    also have "ennreal E = G (snd x)"
      unfolding E_def G_def f_def by (rule prod_ennreal[symmetric]) simp
    finally show ?thesis .
  qed
  have nz: "real n * z = lam * z * real m" using ml by (simp add: mult_ac)
  have lz: "0 < lam * z" using lam_pos z0 by simp
  have "poi_regs m (lam * z * real m) = prod_pmf {..<m} (\<lambda>_. preg_pmf (lam * z))"
    by (rule poisson_registers_independent[OF m_pos lz])
  hence indep: "poi_regs m (real n * z) = prod_pmf {..<m} (\<lambda>_. preg_pmf (lam * z))"
    by (simp only: nz)
  have prodI: "(\<integral>\<^sup>+v. G v \<partial>measure_pmf (prod_pmf {..<m} (\<lambda>_. preg_pmf (lam * z)))) = I^m"
    unfolding G_def I_def
    using nn_integral_prod_Pi_pmf[where A = "{..<m}" and f = "\<lambda>_. f"
        and p = "\<lambda>_. preg_pmf (lam * z)" and dflt = undefined]
    by simp
  have en: "exp (real n * (z - 1)) = e1^m"
  proof -
    have "e1^m = exp (real m * (lam * (z - 1)))" unfolding e1_def by (rule exp_of_nat_mult[symmetric])
    also have "real m * (lam * (z - 1)) = real n * (z - 1)" using ml by (simp add: mult.assoc[symmetric])
    finally show ?thesis by simp
  qed
  have one: "(\<integral>\<^sup>+y. ennreal (exp (g (snd y) + tau * (real (fst y) - lam))) \<partial>measure_pmf (pjoint lam))
      = ennreal c1 * ennreal e1 * I"
    unfolding pjoint_mgf_nn I_def f_def z_def c1_def e1_def
    by (simp only: ennreal_mult[OF c10[unfolded c1_def] e10[unfolded e1_def z_def]])
  have "(\<integral>\<^sup>+x. ennreal (exp ((\<Sum>j<m. g (snd x j)) + tau * (real (fst x) - real n))) \<partial>measure_pmf ?P)
      = (\<integral>\<^sup>+x. ennreal (c1^m) * (ennreal (z^(fst x)) * G (snd x)) \<partial>measure_pmf ?P)"
    by (simp only: pt)
  also have "\<dots> = ennreal (c1^m) * (\<integral>\<^sup>+x. ennreal (z^(fst x)) * G (snd x) \<partial>measure_pmf ?P)"
    by (rule nn_integral_cmult) simp
  also have "\<dots> = ennreal (c1^m) * (ennreal (e1^m) * I^m)"
    by (simp only: poi_joint_tilt[OF rn z0] indep prodI en)
  also have "\<dots> = (ennreal c1)^m * ((ennreal e1)^m * I^m)"
    by (simp only: ennreal_power[OF c10] ennreal_power[OF e10])
  also have "\<dots> = (ennreal c1 * ennreal e1 * I)^m"
    by (simp only: power_mult_distrib mult.assoc)
  finally show ?thesis by (simp only: one)
qed

lemma joint_mgf:
  fixes g :: "nat \<Rightarrow> real" and tau C :: real
  assumes gb: "\<And>k. g k \<le> C"
  shows "integrable (measure_pmf (pjoint lam)) (\<lambda>y. exp (g (snd y) + tau * (real (fst y) - lam)))"
    and "integrable (measure_pmf (poi_joint m (real n)))
           (\<lambda>x. exp ((\<Sum>j<m. g (snd x j)) + tau * (real (fst x) - real n)))"
    and "measure_pmf.expectation (poi_joint m (real n))
           (\<lambda>x. exp ((\<Sum>j<m. g (snd x j)) + tau * (real (fst x) - real n)))
       = (measure_pmf.expectation (pjoint lam) (\<lambda>y. exp (g (snd y) + tau * (real (fst y) - lam))))^m"
    and "measure_pmf.expectation (pjoint lam) (\<lambda>y. exp (g (snd y) + tau * (real (fst y) - lam)))
       = exp (- (tau * lam)) * exp (lam * (exp tau - 1))
         * measure_pmf.expectation (preg_pmf (lam * exp tau)) (\<lambda>M. exp (g M))"
proof -
  define q where "q = preg_pmf (lam * exp tau)"
  define Ig where "Ig = measure_pmf.expectation q (\<lambda>M. exp (g M))"
  define K where "K = exp (- (tau * lam)) * exp (lam * (exp tau - 1))"
  have ig: "integrable (measure_pmf q) (\<lambda>M. exp (g M))"
    by (rule measure_pmf.integrable_const_bound[where B = "exp C"]) (use gb in auto)
  have Ig0: "0 \<le> Ig" unfolding Ig_def by (rule integral_nonneg_AE) simp
  have K0: "0 \<le> K" unfolding K_def by simp
  have nnI: "(\<integral>\<^sup>+M. ennreal (exp (g M)) \<partial>measure_pmf q) = ennreal Ig"
    unfolding Ig_def by (rule nn_integral_eq_integral[OF ig]) simp
  have one: "(\<integral>\<^sup>+y. ennreal (exp (g (snd y) + tau * (real (fst y) - lam))) \<partial>measure_pmf (pjoint lam))
      = ennreal (K * Ig)"
    unfolding pjoint_mgf_nn K_def[symmetric] q_def[symmetric] nnI
    by (rule ennreal_mult[symmetric, OF K0 Ig0])
  have nn1: "0 \<le> exp (g (snd y) + tau * (real (fst y) - lam))" for y :: "nat \<times> nat" by simp
  have KI: "0 \<le> K * Ig" using K0 Ig0 by simp
  show i1: "integrable (measure_pmf (pjoint lam)) (\<lambda>y. exp (g (snd y) + tau * (real (fst y) - lam)))"
    by (rule nn_integral_to_expectation(1)[OF nn1 KI one])
  have v1: "measure_pmf.expectation (pjoint lam) (\<lambda>y. exp (g (snd y) + tau * (real (fst y) - lam)))
      = K * Ig"
    by (rule nn_integral_to_expectation(2)[OF nn1 KI one])
  show "measure_pmf.expectation (pjoint lam) (\<lambda>y. exp (g (snd y) + tau * (real (fst y) - lam)))
       = exp (- (tau * lam)) * exp (lam * (exp tau - 1))
         * measure_pmf.expectation (preg_pmf (lam * exp tau)) (\<lambda>M. exp (g M))"
    unfolding v1 K_def Ig_def q_def ..
  have all: "(\<integral>\<^sup>+x. ennreal (exp ((\<Sum>j<m. g (snd x j)) + tau * (real (fst x) - real n)))
            \<partial>measure_pmf (poi_joint m (real n))) = ennreal ((K * Ig)^m)"
    unfolding joint_mgf_nn one by (rule ennreal_power[OF KI])
  have nn2: "0 \<le> exp ((\<Sum>j<m. g (snd x j)) + tau * (real (fst x) - real n))"
    for x :: "nat \<times> (nat \<Rightarrow> nat)" by simp
  have KIm: "0 \<le> (K * Ig)^m" using KI by simp
  show "integrable (measure_pmf (poi_joint m (real n)))
           (\<lambda>x. exp ((\<Sum>j<m. g (snd x j)) + tau * (real (fst x) - real n)))"
    by (rule nn_integral_to_expectation(1)[OF nn2 KIm all])
  show "measure_pmf.expectation (poi_joint m (real n))
           (\<lambda>x. exp ((\<Sum>j<m. g (snd x j)) + tau * (real (fst x) - real n)))
       = (measure_pmf.expectation (pjoint lam) (\<lambda>y. exp (g (snd y) + tau * (real (fst y) - lam))))^m"
    unfolding v1 by (rule nn_integral_to_expectation(2)[OF nn2 KIm all])
qed


subsection \<open>Theorem 5: underestimation\<close>

text \<open>
  The adjusted summand \<open>U\<close> of Theorem 5 for one register with its number
  of items, and the sum over the registers in the Poisson model, which
  involves the items only through their total number.
\<close>

definition under_U :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> nat \<times> nat \<Rightarrow> real" where
  "under_U a x1 \<theta> y = chord_h a x1 (snd y) + \<theta> * (real (fst y) - lam)"

definition under_S :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> nat \<times> (nat \<Rightarrow> nat) \<Rightarrow> real" where
  "under_S a x1 \<theta> x = (\<Sum>j<m. chord_h a x1 (snd x j)) + \<theta> * (real (fst x) - real n)"

lemma under_mgf:
  assumes a: "0 \<le> a" "a < x1" "x1 < 1" and s: "0 \<le> s"
  shows "integrable (measure_pmf (pjoint lam)) (\<lambda>y. exp (s * under_U a x1 \<theta> y))"
    and "integrable (measure_pmf (poi_joint m (real n))) (\<lambda>x. exp (s * under_S a x1 \<theta> x))"
    and "measure_pmf.expectation (poi_joint m (real n)) (\<lambda>x. exp (s * under_S a x1 \<theta> x))
       = (measure_pmf.expectation (pjoint lam) (\<lambda>y. exp (s * under_U a x1 \<theta> y)))^m"
proof -
  define C where "C = 1 + chord_rho a x1 + ertl_phi a"
  have gb: "s * chord_h a x1 k \<le> s * C" for k
  proof -
    have "chord_h a x1 k \<le> C" using chord_h_abs[OF a, of k] unfolding C_def by simp
    thus ?thesis using s by (rule mult_left_mono)
  qed
  have e1: "(\<lambda>y. exp (s * under_U a x1 \<theta> y))
      = (\<lambda>y. exp (s * chord_h a x1 (snd y) + s * \<theta> * (real (fst y) - lam)))"
    by (rule ext) (simp add: under_U_def algebra_simps)
  have e2: "(\<lambda>x. exp (s * under_S a x1 \<theta> x))
      = (\<lambda>x. exp ((\<Sum>j<m. s * chord_h a x1 (snd x j)) + s * \<theta> * (real (fst x) - real n)))"
    by (rule ext) (simp add: under_S_def algebra_simps sum_distrib_left)
  note J = joint_mgf[where g = "\<lambda>k. s * chord_h a x1 k" and C = "s * C" and tau = "s * \<theta>", OF gb]
  show "integrable (measure_pmf (pjoint lam)) (\<lambda>y. exp (s * under_U a x1 \<theta> y))"
    unfolding e1 by (rule J(1))
  show "integrable (measure_pmf (poi_joint m (real n))) (\<lambda>x. exp (s * under_S a x1 \<theta> x))"
    unfolding e2 by (rule J(2))
  show "measure_pmf.expectation (poi_joint m (real n)) (\<lambda>x. exp (s * under_S a x1 \<theta> x))
       = (measure_pmf.expectation (pjoint lam) (\<lambda>y. exp (s * under_U a x1 \<theta> y)))^m"
    unfolding e1 e2 by (rule J(3))
qed

text \<open>On the interval of the chord the linearised denominator bounds the denominator.\<close>

lemma ertl_D_le_chord:
  assumes \<omega>: "\<omega> \<in> set_pmf \<Omega>" and a: "0 \<le> a" "a < x1" "x1 < 1"
    and lo: "real m * a \<le> real (empty_registers \<omega>)"
    and hi: "real (empty_registers \<omega>) \<le> real m * x1"
  shows "ertl_D \<omega> \<le> (\<Sum>j<m. chord_h a x1 (reg j \<omega>))"
proof -
  define xh where "xh = real (empty_registers \<omega>) / real m"
  define r where "r = chord_rho a x1"
  have mpos: "0 < real m" using m_pos by simp
  have axh: "a \<le> xh" unfolding xh_def using lo mpos by (simp add: pos_le_divide_eq mult.commute)
  have xhx: "xh \<le> x1" unfolding xh_def using hi mpos by (simp add: pos_divide_le_eq mult.commute)
  have ch: "ertl_phi xh \<le> ertl_phi a + r * (xh - a)"
    unfolding r_def chord_rho_def by (rule phi_chord_general[OF a(1) axh xhx a(2) a(3)])
  have "(\<Sum>j<m. chord_h a x1 (reg j \<omega>))
      = (\<Sum>j<m. (1/2)^(reg j \<omega>)) + r * (\<Sum>j<m. of_bool (reg j \<omega> = 0))
        + real m * (ertl_phi a - r * a)"
    unfolding chord_h_def r_def[symmetric]
    by (simp add: sum.distrib sum_distrib_left sum_subtractf algebra_simps)
  also have "\<dots> = Z \<omega> + r * (real m * xh) + real m * (ertl_phi a - r * a)"
    unfolding Z_def empty_registers_sum[symmetric] xh_def using mpos by simp
  also have "\<dots> = Z \<omega> + real m * (ertl_phi a + r * (xh - a))" by (simp add: algebra_simps)
  finally have S: "(\<Sum>j<m. chord_h a x1 (reg j \<omega>)) = Z \<omega> + real m * (ertl_phi a + r * (xh - a))" .
  have "ertl_D \<omega> = Z \<omega> + real m * ertl_phi xh" by (simp only: ertl_D_def xh_def)
  also have "\<dots> \<le> Z \<omega> + real m * (ertl_phi a + r * (xh - a))"
    using ch mpos by (intro add_left_mono mult_left_mono) simp_all
  finally show ?thesis by (simp only: S)
qed

lemma under_event_D:
  fixes \<epsilon> :: real
  assumes eps: "0 < \<epsilon>" "\<epsilon> < 1" and \<omega>: "\<omega> \<in> set_pmf \<Omega>"
    and ev: "ertl_est \<omega> \<le> (1 - \<epsilon>) * ertl_centre"
  shows "real m * ertl_T / (1 - \<epsilon>) \<le> ertl_D \<omega>"
proof -
  have D: "0 < ertl_D \<omega>" by (rule ertl_D_pos[OF \<omega>])
  have mpos: "0 < real m" using m_pos by simp
  have am: "0 < alpha_inf * real m" using alpha_inf_pos mpos by simp
  have e1: "0 < 1 - \<epsilon>" using eps by simp
  have "alpha_inf * real m * real m / ertl_D \<omega> \<le> (1 - \<epsilon>) * (alpha_inf * real m / ertl_T)"
    using ev unfolding ertl_centre_def ertl_est_def by (simp add: power2_eq_square)
  hence "alpha_inf * real m * real m * ertl_T \<le> (1 - \<epsilon>) * (alpha_inf * real m) * ertl_D \<omega>"
    using D ertl_T_pos by (simp add: field_simps)
  hence "(alpha_inf * real m) * (real m * ertl_T) \<le> (alpha_inf * real m) * ((1 - \<epsilon>) * ertl_D \<omega>)"
    by (simp add: mult_ac)
  hence "real m * ertl_T \<le> (1 - \<epsilon>) * ertl_D \<omega>"
    by (simp only: mult_le_cancel_left_pos[OF am])
  thus ?thesis using e1 by (simp add: field_simps)
qed

text \<open>
  The reduction: underestimation is contained in the union of the two
  exceptional events and a decreasing event, which is transferred to the
  Poisson model with the window \<open>[n - w, n]\<close>.
\<close>

lemma under_core:
  fixes a x1 \<theta> \<epsilon> :: real and w :: nat
  assumes a: "0 \<le> a" "a < x1" "x1 < 1" and \<theta>: "0 \<le> \<theta>" and eps: "0 < \<epsilon>" "\<epsilon> < 1"
  shows "measure_pmf.prob \<Omega> {\<omega>. ertl_est \<omega> \<le> (1 - \<epsilon>) * ertl_centre}
       \<le> measure_pmf.prob \<Omega> {\<omega>. real m * x1 < real (empty_registers \<omega>)}
         + measure_pmf.prob \<Omega> {\<omega>. real (empty_registers \<omega>) < real m * a}
         + measure_pmf.prob (poi_joint m (real n))
             {x. real m * ertl_T / (1 - \<epsilon>) - \<theta> * real w \<le> under_S a x1 \<theta> x}
           / measure_pmf.prob (poisson_pmf (real n)) {n - w..n}"
proof -
  define d where "d = real m * ertl_T / (1 - \<epsilon>)"
  define A where "A = {v :: nat \<Rightarrow> nat. d \<le> (\<Sum>j<m. chord_h a x1 (v j))}"
  define E1 where "E1 = {\<omega>. real m * x1 < real (empty_registers \<omega>)}"
  define E2 where "E2 = {\<omega>. real (empty_registers \<omega>) < real m * a}"
  define E3 where "E3 = {\<omega>. (\<lambda>j\<in>{..<m}. reg j \<omega>) \<in> A}"
  define B where "B = {x :: nat \<times> (nat \<Rightarrow> nat). d - \<theta> * real w \<le> under_S a x1 \<theta> x}"
  define \<pi> where "\<pi> = measure_pmf.prob (poisson_pmf (real n)) {n - w..n}"
  define P where "P = measure_pmf.prob \<Omega> {\<omega>. ertl_est \<omega> \<le> (1 - \<epsilon>) * ertl_centre}"
  have down: "down_closed m A"
    unfolding down_closed_def
  proof (intro allI impI)
    fix f g :: "nat \<Rightarrow> nat"
    assume g: "g \<in> A" and fg: "\<forall>j<m. f j \<le> g j"
    have "(\<Sum>j<m. chord_h a x1 (g j)) \<le> (\<Sum>j<m. chord_h a x1 (f j))"
      using fg by (intro sum_mono chord_h_antimono[OF a]) simp
    thus "f \<in> A" using g unfolding A_def by simp
  qed
  have incl: "\<omega> \<in> E1 \<union> E2 \<union> E3"
    if \<omega>: "\<omega> \<in> set_pmf \<Omega>" and ev: "ertl_est \<omega> \<le> (1 - \<epsilon>) * ertl_centre" for \<omega>
  proof (cases "\<omega> \<in> E1 \<or> \<omega> \<in> E2")
    case True
    thus ?thesis by auto
  next
    case False
    hence lo: "real m * a \<le> real (empty_registers \<omega>)"
      and hi: "real (empty_registers \<omega>) \<le> real m * x1"
      by (auto simp: E1_def E2_def not_less)
    have "d \<le> ertl_D \<omega>" unfolding d_def by (rule under_event_D[OF eps \<omega> ev])
    also have "\<dots> \<le> (\<Sum>j<m. chord_h a x1 (reg j \<omega>))" by (rule ertl_D_le_chord[OF \<omega> a lo hi])
    also have "\<dots> = (\<Sum>j<m. chord_h a x1 ((\<lambda>j\<in>{..<m}. reg j \<omega>) j))"
      by (intro sum.cong refl) simp
    finally show ?thesis by (simp add: E3_def A_def)
  qed
  have "P \<le> measure_pmf.prob \<Omega> (E1 \<union> E2 \<union> E3)"
    unfolding P_def by (rule pmf_mono) (use incl in simp)
  also have "\<dots> \<le> measure_pmf.prob \<Omega> (E1 \<union> E2) + measure_pmf.prob \<Omega> E3"
    by (rule measure_Un_le) simp_all
  also have "\<dots> \<le> measure_pmf.prob \<Omega> E1 + measure_pmf.prob \<Omega> E2 + measure_pmf.prob \<Omega> E3"
    using measure_Un_le[of E1 "measure_pmf \<Omega>" E2] by simp
  finally have u: "P \<le> measure_pmf.prob \<Omega> E1 + measure_pmf.prob \<Omega> E2 + measure_pmf.prob \<Omega> E3" .
  have p3: "measure_pmf.prob \<Omega> E3 = measure_pmf.prob (regs_pmf m n) A"
    unfolding E3_def by (rule prob_regs)
  have AB: "(k, v) \<in> B" if k: "k \<in> {n - w..n}" and v: "v \<in> A" for k v
  proof -
    have "n \<le> k + w" using k by auto
    hence "real n \<le> real (k + w)" by (rule of_nat_mono)
    hence "- real w \<le> real k - real n" by simp
    hence "\<theta> * (- real w) \<le> \<theta> * (real k - real n)" using \<theta> by (rule mult_left_mono)
    moreover have "d \<le> (\<Sum>j<m. chord_h a x1 (v j))" using v by (simp add: A_def)
    ultimately show ?thesis unfolding B_def under_S_def by simp
  qed
  have tr: "measure_pmf.prob (regs_pmf m n) A * \<pi> \<le> measure_pmf.prob (poi_joint m (real n)) B"
    unfolding \<pi>_def by (rule transfer_window_down[OF down]) (auto intro: AB)
  have pi_pos: "0 < \<pi>"
    unfolding \<pi>_def by (rule measure_pmf_posI[of n]) (use n_pos in simp_all)
  have "measure_pmf.prob (regs_pmf m n) A \<le> measure_pmf.prob (poi_joint m (real n)) B / \<pi>"
    using tr pi_pos by (simp add: pos_le_divide_eq)
  hence "P \<le> measure_pmf.prob \<Omega> E1 + measure_pmf.prob \<Omega> E2
      + measure_pmf.prob (poi_joint m (real n)) B / \<pi>"
    using u unfolding p3 by linarith
  thus ?thesis unfolding P_def E1_def E2_def B_def d_def \<pi>_def .
qed

text \<open>
  Theorem 5 (i) of the paper, the Chernoff form, for every \<open>s \<ge> 0\<close>; the
  infimum over \<open>s\<close> in the paper is the same statement. The expectation is
  \<open>exp \<Lambda>(s)\<close>. For \<open>\<theta> = 0\<close> the width \<open>w = n\<close> gives the half-line window.
\<close>

theorem ertl_lower_tail_chernoff:
  fixes a x1 \<theta> \<epsilon> s :: real and w :: nat
  assumes a: "0 \<le> a" "a < x1" "x1 < 1" and \<theta>: "0 \<le> \<theta>" and eps: "0 < \<epsilon>" "\<epsilon> < 1"
    and s: "0 \<le> s"
  shows "measure_pmf.prob \<Omega> {\<omega>. ertl_est \<omega> \<le> (1 - \<epsilon>) * ertl_centre}
       \<le> measure_pmf.prob \<Omega> {\<omega>. real m * x1 < real (empty_registers \<omega>)}
         + measure_pmf.prob \<Omega> {\<omega>. real (empty_registers \<omega>) < real m * a}
         + exp (- s * (real m * ertl_T / (1 - \<epsilon>) - \<theta> * real w))
           * (measure_pmf.expectation (pjoint lam) (\<lambda>y. exp (s * under_U a x1 \<theta> y)))^m
           / measure_pmf.prob (poisson_pmf (real n)) {n - w..n}"
proof -
  define t where "t = real m * ertl_T / (1 - \<epsilon>) - \<theta> * real w"
  define \<pi> where "\<pi> = measure_pmf.prob (poisson_pmf (real n)) {n - w..n}"
  note M = under_mgf[OF a s, of \<theta>]
  have pi0: "0 \<le> \<pi>" unfolding \<pi>_def by simp
  have "measure_pmf.prob (poi_joint m (real n)) {x. t \<le> under_S a x1 \<theta> x}
      \<le> exp (- s * t) * measure_pmf.expectation (poi_joint m (real n)) (\<lambda>x. exp (s * under_S a x1 \<theta> x))"
    by (rule chernoff_pmf[OF s M(2)])
  hence "measure_pmf.prob (poi_joint m (real n)) {x. t \<le> under_S a x1 \<theta> x} / \<pi>
      \<le> exp (- s * t)
        * (measure_pmf.expectation (pjoint lam) (\<lambda>y. exp (s * under_U a x1 \<theta> y)))^m / \<pi>"
    unfolding M(3) using pi0 by (rule divide_right_mono)
  thus ?thesis using under_core[OF a \<theta> eps, of w] unfolding t_def \<pi>_def by linarith
qed

text \<open>
  The bound on the moment generating function of the adjusted summand that
  form (ii) rests on, under the moment condition.
\<close>

lemma under_mgf_bound:
  fixes a x1 \<theta> \<mu> v c s :: real
  assumes a: "0 \<le> a" "a < x1" "x1 < 1"
    and mean: "measure_pmf.expectation (pjoint lam) (under_U a x1 \<theta>) = \<mu>"
    and var: "measure_pmf.expectation (pjoint lam) (\<lambda>y. (under_U a x1 \<theta> y - \<mu>)^2) = v"
    and c: "0 < c"
    and mom: "\<And>q. 3 \<le> q \<Longrightarrow>
        measure_pmf.expectation (pjoint lam) (\<lambda>y. (max (under_U a x1 \<theta> y - \<mu>) 0)^q)
        \<le> 1/2 * fact q * v * c^(q - 2)"
    and s0: "0 \<le> s" and s1: "s < 1 / c"
  shows "measure_pmf.expectation (pjoint lam) (\<lambda>y. exp (s * under_U a x1 \<theta> y))
       \<le> exp (s * \<mu> + v * s^2 / (2 * (1 - c * s)))"
    and "0 \<le> v"
proof -
  let ?pj = "pjoint lam"
  define U where "U = under_U a x1 \<theta>"
  define X where "X y = U y - \<mu>" for y
  define N where "N y = real (fst y)" for y :: "nat \<times> nat"
  define C where "C = 1 + chord_rho a x1 + ertl_phi a"
  have hC: "\<bar>chord_h a x1 k\<bar> \<le> C" for k unfolding C_def by (rule chord_h_abs[OF a])
  have C0: "0 \<le> C" using hC[of 0] by simp
  have ih: "integrable (measure_pmf ?pj) (\<lambda>y. chord_h a x1 (snd y))"
  proof (rule iffD2[OF pjoint_snd(1)])
    show "integrable (measure_pmf (preg_pmf lam)) (chord_h a x1)"
      by (rule measure_pmf.integrable_const_bound[where B = C]) (use hC in auto)
  qed
  have iN: "integrable (measure_pmf ?pj) N"
    unfolding N_def pjoint_fst(1) by (rule poisson_moment1(1)[OF lam_pos])
  have iN2: "integrable (measure_pmf ?pj) (\<lambda>y. (N y)^2)"
    unfolding N_def pjoint_fst(1)[of lam "\<lambda>k. (real k)^2"] by (rule poisson_moment2(1)[OF lam_pos])
  have U_eq: "U = (\<lambda>y. chord_h a x1 (snd y) + \<theta> * (N y - lam))"
    by (rule ext) (simp add: U_def under_U_def N_def)
  have intU: "integrable (measure_pmf ?pj) U"
    unfolding U_eq
    by (intro Bochner_Integration.integrable_add Bochner_Integration.integrable_diff
          integrable_mult_right ih iN) simp
  have intX: "integrable (measure_pmf ?pj) X" unfolding X_def using intU by simp
  have mean0: "measure_pmf.expectation ?pj X = 0"
    unfolding X_def using intU mean by (simp add: U_def)
  have varX: "measure_pmf.expectation ?pj (\<lambda>y. (X y)^2) = v"
    unfolding X_def U_def by (rule var)
  have v0: "0 \<le> v" unfolding varX[symmetric] by (rule integral_nonneg_AE) simp
  have int2: "integrable (measure_pmf ?pj) (\<lambda>y. (X y)^2)"
  proof -
    define g where "g y = 2 * (C + \<bar>\<mu>\<bar>)^2 + 2 * \<theta>^2 * ((N y)^2 - 2 * lam * N y + lam^2)" for y
    have ig: "integrable (measure_pmf ?pj) g"
      unfolding g_def
      by (intro Bochner_Integration.integrable_add Bochner_Integration.integrable_diff
            integrable_mult_right iN iN2) simp_all
    have pt: "(X y)^2 \<le> g y" for y
    proof -
      define A where "A = chord_h a x1 (snd y) - \<mu>"
      define B where "B = \<theta> * (N y - lam)"
      have XA: "X y = A + B" by (simp add: X_def U_eq A_def B_def)
      have "0 \<le> (A - B)^2" by simp
      hence sq: "(A + B)^2 \<le> 2 * A^2 + 2 * B^2" by (simp add: power2_eq_square algebra_simps)
      have "\<bar>A\<bar> \<le> C + \<bar>\<mu>\<bar>" unfolding A_def using hC[of "snd y"] by linarith
      hence "\<bar>A\<bar>^2 \<le> (C + \<bar>\<mu>\<bar>)^2" by (intro power_mono) simp_all
      hence A2: "A^2 \<le> (C + \<bar>\<mu>\<bar>)^2" by simp
      have B2: "2 * B^2 = 2 * \<theta>^2 * ((N y)^2 - 2 * lam * N y + lam^2)"
        unfolding B_def by (simp add: power2_eq_square algebra_simps)
      show ?thesis unfolding XA g_def B2[symmetric] using sq A2 by linarith
    qed
    show ?thesis
    proof (rule Bochner_Integration.integrable_bound[OF ig])
      show "AE y in measure_pmf ?pj. norm ((X y)^2) \<le> norm (g y)"
      proof (rule AE_I2)
        fix y
        have "0 \<le> (X y)^2" by simp
        thus "norm ((X y)^2) \<le> norm (g y)" using pt[of y] by simp
      qed
    qed simp
  qed
  have iexp: "integrable (measure_pmf ?pj) (\<lambda>y. exp (1 * U y))"
    unfolding U_def by (rule under_mgf(1)[OF a]) simp
  have intq: "integrable (measure_pmf ?pj) (\<lambda>y. (max (X y) 0)^q)" for q :: nat
  proof -
    define g where "g y = fact q * (1 + exp (- \<mu>) * exp (1 * U y))" for y
    have ig: "integrable (measure_pmf ?pj) g"
      unfolding g_def by (intro integrable_mult_right Bochner_Integration.integrable_add iexp) simp
    have pt: "(max (X y) 0)^q \<le> g y" for y
    proof -
      have "(max (X y) 0)^q \<le> fact q * exp (max (X y) 0)" by (rule power_le_fact_exp) simp
      also have "exp (max (X y) 0) \<le> 1 + exp (X y)" by (cases "0 \<le> X y") (simp_all add: max_def)
      also have "exp (X y) = exp (- \<mu>) * exp (1 * U y)"
        unfolding X_def by (simp add: exp_add[symmetric])
      finally show ?thesis unfolding g_def by simp
    qed
    show ?thesis
    proof (rule Bochner_Integration.integrable_bound[OF ig])
      show "AE y in measure_pmf ?pj. norm ((max (X y) 0)^q) \<le> norm (g y)"
      proof (rule AE_I2)
        fix y
        have "0 \<le> (max (X y) 0)^q" by simp
        thus "norm ((max (X y) 0)^q) \<le> norm (g y)" using pt[of y] by simp
      qed
    qed simp
  qed
  have momX: "measure_pmf.expectation ?pj (\<lambda>y. (max (X y) 0)^q) \<le> 1/2 * fact q * v * c^(q - 2)"
    if "3 \<le> q" for q
    unfolding X_def U_def by (rule mom[OF that])
  show "0 \<le> v" by (rule v0)
  define \<Phi> where "\<Phi> = measure_pmf.expectation ?pj (\<lambda>y. exp (s * U y))"
  have one: "measure_pmf.expectation ?pj (\<lambda>y. exp (s * X y)) \<le> exp (v * s^2 / (2 * (1 - c * s)))"
    by (rule mgf_right_moments(2)[OF intX int2 mean0 varX c intq momX s0 s1])
  have "(\<lambda>y. exp (s * X y)) = (\<lambda>y. exp (- (s * \<mu>)) * exp (s * U y))"
    by (rule ext) (simp add: X_def exp_add[symmetric] algebra_simps)
  hence ex: "measure_pmf.expectation ?pj (\<lambda>y. exp (s * X y)) = exp (- (s * \<mu>)) * \<Phi>"
    unfolding \<Phi>_def by simp
  have inv: "exp (s * \<mu>) * exp (- (s * \<mu>)) = 1" by (simp add: exp_add[symmetric])
  have "\<Phi> = (exp (s * \<mu>) * exp (- (s * \<mu>))) * \<Phi>" by (simp only: inv mult_1)
  also have "\<dots> = exp (s * \<mu>) * (exp (- (s * \<mu>)) * \<Phi>)" by (rule mult.assoc)
  also have "\<dots> \<le> exp (s * \<mu>) * exp (v * s^2 / (2 * (1 - c * s)))"
    using one unfolding ex by (intro mult_left_mono) simp_all
  also have "\<dots> = exp (s * \<mu> + v * s^2 / (2 * (1 - c * s)))" by (rule exp_add[symmetric])
  finally show "measure_pmf.expectation (pjoint lam) (\<lambda>y. exp (s * under_U a x1 \<theta> y))
       \<le> exp (s * \<mu> + v * s^2 / (2 * (1 - c * s)))"
    unfolding \<Phi>_def U_def .
qed

text \<open>For a suitable \<open>s\<close> the Chernoff expression is at most the Bernstein expression.\<close>

lemma under_chernoff_bernstein:
  fixes a x1 \<theta> \<mu> v c xd :: real
  assumes a: "0 \<le> a" "a < x1" "x1 < 1"
    and mean: "measure_pmf.expectation (pjoint lam) (under_U a x1 \<theta>) = \<mu>"
    and var: "measure_pmf.expectation (pjoint lam) (\<lambda>y. (under_U a x1 \<theta> y - \<mu>)^2) = v"
    and c: "0 < c"
    and mom: "\<And>q. 3 \<le> q \<Longrightarrow>
        measure_pmf.expectation (pjoint lam) (\<lambda>y. (max (under_U a x1 \<theta> y - \<mu>) 0)^q)
        \<le> 1/2 * fact q * v * c^(q - 2)"
    and xd: "0 < xd"
  shows "\<exists>s\<ge>0. exp (- s * (real m * \<mu> + xd))
           * (measure_pmf.expectation (pjoint lam) (\<lambda>y. exp (s * under_U a x1 \<theta> y)))^m
         \<le> exp (- (xd^2) / (2 * (real m * v + c * xd)))"
proof -
  define V where "V = real m * v"
  have c1: "(0::real) < 1 / c" using c by simp
  have v0: "0 \<le> v" by (rule under_mgf_bound(2)[OF a mean var c mom order_refl c1])
  have V0: "0 \<le> V" unfolding V_def using v0 by simp
  obtain s where s0: "0 \<le> s" and s1: "s < 1 / c"
    and sx: "- s * xd + V * s^2 / (2 * (1 - c * s)) = - (xd^2) / (2 * (V + c * xd))"
  proof (cases "V = 0")
    case True
    show ?thesis
    proof (rule that[of "1 / (2 * c)"])
      show "0 \<le> 1 / (2 * c)" using c by simp
      show "1 / (2 * c) < 1 / c" using c by (simp add: field_simps)
      show "- (1 / (2 * c)) * xd + V * (1 / (2 * c))^2 / (2 * (1 - c * (1 / (2 * c))))
          = - (xd^2) / (2 * (V + c * xd))"
        unfolding True using c xd by (simp add: field_simps power2_eq_square)
    qed
  next
    case False
    hence Vp: "0 < V" using V0 by simp
    note e = bernstein_exponent[OF Vp c xd]
    show ?thesis by (rule that[of "xd / (V + c * xd)"]) (use e in simp_all)
  qed
  define \<Phi> where "\<Phi> = measure_pmf.expectation (pjoint lam) (\<lambda>y. exp (s * under_U a x1 \<theta> y))"
  define Q where "Q = v * s^2 / (2 * (1 - c * s))"
  have \<Phi>0: "0 \<le> \<Phi>" unfolding \<Phi>_def by (rule integral_nonneg_AE) simp
  have \<Phi>b: "\<Phi> \<le> exp (s * \<mu> + Q)"
    unfolding \<Phi>_def Q_def by (rule under_mgf_bound(1)[OF a mean var c mom s0 s1])
  have mQ: "real m * Q = V * s^2 / (2 * (1 - c * s))" unfolding Q_def V_def by simp
  have "\<Phi>^m \<le> (exp (s * \<mu> + Q))^m" by (rule power_mono[OF \<Phi>b \<Phi>0])
  also have "\<dots> = exp (real m * (s * \<mu> + Q))" by (rule exp_of_nat_mult[symmetric])
  finally have pm: "\<Phi>^m \<le> exp (real m * (s * \<mu> + Q))" .
  have "exp (- s * (real m * \<mu> + xd)) * \<Phi>^m
      \<le> exp (- s * (real m * \<mu> + xd)) * exp (real m * (s * \<mu> + Q))"
    using pm by (intro mult_left_mono) simp_all
  also have "\<dots> = exp (- s * (real m * \<mu> + xd) + real m * (s * \<mu> + Q))" by (rule exp_add[symmetric])
  also have "- s * (real m * \<mu> + xd) + real m * (s * \<mu> + Q) = - s * xd + real m * Q"
    by (simp add: algebra_simps)
  also have "\<dots> = - (xd^2) / (2 * (V + c * xd))" unfolding mQ by (rule sx)
  finally have "exp (- s * (real m * \<mu> + xd)) * \<Phi>^m \<le> exp (- (xd^2) / (2 * (V + c * xd)))" .
  thus ?thesis using s0 unfolding V_def \<Phi>_def by blast
qed

text \<open>
  Theorem 5 (ii) of the paper, the Bernstein form: the last term of form
  (i) is, for a suitable \<open>s\<close> and hence for the infimum, at most the
  Bernstein expression. Here \<open>dlt\<close> stands for the \<open>\<Delta>\<close> of the paper, defined
  by \<open>E U = T (1 + \<Delta>)\<close>, \<open>v\<close> is the variance of \<open>U\<close>, and \<open>c\<close> is any constant
  for which the positive part of \<open>U - E U\<close> satisfies the moment condition.
\<close>

theorem ertl_chernoff_le_bernstein:
  fixes a x1 \<theta> \<epsilon> dlt v c ec :: real and w :: nat
  assumes a: "0 \<le> a" "a < x1" "x1 < 1" and eps: "0 < \<epsilon>" "\<epsilon> < 1"
    and mean: "measure_pmf.expectation (pjoint lam) (under_U a x1 \<theta>) = ertl_T * (1 + dlt)"
    and var: "measure_pmf.expectation (pjoint lam)
        (\<lambda>y. (under_U a x1 \<theta> y - ertl_T * (1 + dlt))^2) = v"
    and c: "0 < c"
    and mom: "\<And>q. 3 \<le> q \<Longrightarrow>
        measure_pmf.expectation (pjoint lam)
          (\<lambda>y. (max (under_U a x1 \<theta> y - ertl_T * (1 + dlt)) 0)^q)
        \<le> 1/2 * fact q * v * c^(q - 2)"
    and ec_def: "ec = \<epsilon> / (1 - \<epsilon>) - dlt - \<theta> * real w / (real m * ertl_T)"
    and ec: "0 < ec"
  shows "\<exists>s\<ge>0. exp (- s * (real m * ertl_T / (1 - \<epsilon>) - \<theta> * real w))
           * (measure_pmf.expectation (pjoint lam) (\<lambda>y. exp (s * under_U a x1 \<theta> y)))^m
         \<le> exp (- (real m * ec^2 / (2 * (v / ertl_T^2 + c / ertl_T * ec))))"
proof -
  define \<mu> where "\<mu> = ertl_T * (1 + dlt)"
  define xd where "xd = real m * ertl_T * ec"
  define t where "t = real m * ertl_T / (1 - \<epsilon>) - \<theta> * real w"
  have mpos: "0 < real m" using m_pos by simp
  have e1: "1 - \<epsilon> \<noteq> 0" using eps by simp
  have mT: "real m * ertl_T \<noteq> 0" using mpos ertl_T_pos by simp
  have xd_pos: "0 < xd" unfolding xd_def using mpos ertl_T_pos ec by simp
  have aux: "M / E - W = M * (1 + D) + M * ((1 - E) / E - D - W / M)"
    if "E \<noteq> 0" "M \<noteq> 0" for M E W D :: real
    using that by (simp add: field_simps)
  have ee: "1 - (1 - \<epsilon>) = \<epsilon>" by simp
  have "real m * ertl_T / (1 - \<epsilon>) - \<theta> * real w
      = real m * ertl_T * (1 + dlt)
        + real m * ertl_T * ((1 - (1 - \<epsilon>)) / (1 - \<epsilon>) - dlt - \<theta> * real w / (real m * ertl_T))"
    by (rule aux[OF e1 mT])
  hence t_eq: "t = real m * \<mu> + xd"
    unfolding t_def \<mu>_def xd_def ec_def ee by (simp only: mult.assoc)
  have ex: "xd^2 / (2 * (real m * v + c * xd))
      = real m * ec^2 / (2 * (v / ertl_T^2 + c / ertl_T * ec))"
    unfolding xd_def by (rule bern_exponent[OF mpos ertl_T_pos])
  have "\<exists>s\<ge>0. exp (- s * (real m * \<mu> + xd))
           * (measure_pmf.expectation (pjoint lam) (\<lambda>y. exp (s * under_U a x1 \<theta> y)))^m
         \<le> exp (- (xd^2) / (2 * (real m * v + c * xd)))"
    by (rule under_chernoff_bernstein[OF a mean[folded \<mu>_def] var[folded \<mu>_def] c
          mom[folded \<mu>_def] xd_pos])
  thus ?thesis unfolding t_eq[symmetric] t_def by (simp only: minus_divide_left[symmetric] ex)
qed

text \<open>The resulting bound for underestimation.\<close>

theorem ertl_lower_tail_bernstein:
  fixes a x1 \<theta> \<epsilon> dlt v c ec :: real and w :: nat
  assumes a: "0 \<le> a" "a < x1" "x1 < 1" and \<theta>: "0 \<le> \<theta>" and eps: "0 < \<epsilon>" "\<epsilon> < 1"
    and mean: "measure_pmf.expectation (pjoint lam) (under_U a x1 \<theta>) = ertl_T * (1 + dlt)"
    and var: "measure_pmf.expectation (pjoint lam)
        (\<lambda>y. (under_U a x1 \<theta> y - ertl_T * (1 + dlt))^2) = v"
    and c: "0 < c"
    and mom: "\<And>q. 3 \<le> q \<Longrightarrow>
        measure_pmf.expectation (pjoint lam)
          (\<lambda>y. (max (under_U a x1 \<theta> y - ertl_T * (1 + dlt)) 0)^q)
        \<le> 1/2 * fact q * v * c^(q - 2)"
    and ec_def: "ec = \<epsilon> / (1 - \<epsilon>) - dlt - \<theta> * real w / (real m * ertl_T)"
    and ec: "0 < ec"
  shows "measure_pmf.prob \<Omega> {\<omega>. ertl_est \<omega> \<le> (1 - \<epsilon>) * ertl_centre}
       \<le> measure_pmf.prob \<Omega> {\<omega>. real m * x1 < real (empty_registers \<omega>)}
         + measure_pmf.prob \<Omega> {\<omega>. real (empty_registers \<omega>) < real m * a}
         + exp (- (real m * ec^2 / (2 * (v / ertl_T^2 + c / ertl_T * ec))))
           / measure_pmf.prob (poisson_pmf (real n)) {n - w..n}"
proof -
  define \<pi> where "\<pi> = measure_pmf.prob (poisson_pmf (real n)) {n - w..n}"
  have pi0: "0 \<le> \<pi>" unfolding \<pi>_def by simp
  obtain s where s0: "0 \<le> s"
    and b: "exp (- s * (real m * ertl_T / (1 - \<epsilon>) - \<theta> * real w))
           * (measure_pmf.expectation (pjoint lam) (\<lambda>y. exp (s * under_U a x1 \<theta> y)))^m
         \<le> exp (- (real m * ec^2 / (2 * (v / ertl_T^2 + c / ertl_T * ec))))"
    using ertl_chernoff_le_bernstein[OF a eps mean var c mom ec_def ec] by blast
  have "exp (- s * (real m * ertl_T / (1 - \<epsilon>) - \<theta> * real w))
           * (measure_pmf.expectation (pjoint lam) (\<lambda>y. exp (s * under_U a x1 \<theta> y)))^m / \<pi>
      \<le> exp (- (real m * ec^2 / (2 * (v / ertl_T^2 + c / ertl_T * ec)))) / \<pi>"
    using b pi0 by (rule divide_right_mono)
  thus ?thesis using ertl_lower_tail_chernoff[OF a \<theta> eps s0, of w] unfolding \<pi>_def by linarith
qed

end


subsection \<open>Lemma 11 (b): the number of empty registers, with an adjustment\<close>

text \<open>
  \<open>exp \<Lambda>\<^sub>0(\<sigma>)\<close> of the paper: the moment generating function of
  \<open>1{N\<^sub>1 = 0} - x\<^sub>0 + \<theta> (N\<^sub>1 - \<lambda>)\<close> for a Poisson variable \<open>N\<^sub>1\<close> with mean \<open>\<lambda>\<close>,
  where \<open>x\<^sub>0 = e\<^sup>-\<^sup>\<lambda>\<close>.
\<close>

definition empty_mgf :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "empty_mgf l \<theta> \<sigma> = exp (- (\<sigma> * (exp (- l) + \<theta> * l)))
     * (exp (- l) * (exp \<sigma> - 1) + exp (l * (exp (\<sigma> * \<theta>) - 1)))"

context hll
begin

definition empty_S :: "real \<Rightarrow> nat \<times> (nat \<Rightarrow> nat) \<Rightarrow> real" where
  "empty_S \<theta> x = (\<Sum>j<m. of_bool (snd x j = 0)) - real m * exp (- lam)
     + \<theta> * (real (fst x) - real n)"

lemma empty_mgf_joint:
  fixes \<sigma> \<theta> :: real
  shows "integrable (measure_pmf (poi_joint m (real n))) (\<lambda>x. exp (\<sigma> * empty_S \<theta> x))"
    and "measure_pmf.expectation (poi_joint m (real n)) (\<lambda>x. exp (\<sigma> * empty_S \<theta> x))
       = (empty_mgf lam \<theta> \<sigma>)^m"
proof -
  let ?P = "poi_joint m (real n)"
  define g where "g k = \<sigma> * (of_bool (k = 0) :: real)" for k :: nat
  define tau where "tau = \<sigma> * \<theta>"
  define z where "z = exp tau"
  define x0 where "x0 = exp (- lam)"
  define a1 where "a1 = exp (- (\<sigma> * x0))"
  define a2 where "a2 = exp (- (tau * lam))"
  define E1 where "E1 = exp (lam * (z - 1))"
  define qq where "qq = 1 + (exp \<sigma> - 1) * exp (- (lam * z))"
  define \<Phi> where "\<Phi> = measure_pmf.expectation (pjoint lam)
      (\<lambda>y. exp (g (snd y) + tau * (real (fst y) - lam)))"
  have gb: "g k \<le> \<bar>\<sigma>\<bar>" for k unfolding g_def by (cases "k = 0") simp_all
  note J = joint_mgf[where g = g and C = "\<bar>\<sigma>\<bar>" and tau = tau, OF gb]
  have lz: "0 < lam * z" unfolding z_def using lam_pos by simp
  have eg: "measure_pmf.expectation (preg_pmf (lam * z)) (\<lambda>M. exp (g M)) = qq"
  proof -
    let ?q = "preg_pmf (lam * z)"
    define h where "h = (\<lambda>M::nat. (exp \<sigma> - 1) * (of_bool (M = 0) :: real))"
    have fh: "(\<lambda>M. exp (g M)) = (\<lambda>M. 1 + h M)" by (rule ext) (simp add: g_def h_def)
    have ih: "integrable (measure_pmf ?q) h"
      by (rule measure_pmf.integrable_const_bound[where B = "\<bar>exp \<sigma> - 1\<bar>"]) (auto simp: h_def)
    have "measure_pmf.expectation ?q (\<lambda>M. 1 + h M)
        = measure_pmf.expectation ?q (\<lambda>M. 1) + measure_pmf.expectation ?q h"
      by (rule Bochner_Integration.integral_add[OF _ ih]) simp
    also have "measure_pmf.expectation ?q h = (exp \<sigma> - 1) * exp (- (lam * z))"
      unfolding h_def by (simp add: preg_zero_expectation[OF lz])
    finally show ?thesis unfolding fh qq_def by simp
  qed
  have \<Phi>v: "\<Phi> = a2 * E1 * qq"
    unfolding \<Phi>_def J(4) z_def[symmetric] eg a2_def E1_def ..
  have A: "a1 * a2 = exp (- (\<sigma> * (x0 + \<theta> * lam)))"
    unfolding a1_def a2_def tau_def by (simp add: exp_add[symmetric] algebra_simps)
  have "E1 * exp (- (lam * z)) = x0"
    unfolding E1_def x0_def by (simp add: exp_add[symmetric] algebra_simps)
  hence B: "E1 * qq = x0 * (exp \<sigma> - 1) + E1" unfolding qq_def by (simp add: algebra_simps)
  have "a1 * \<Phi> = (a1 * a2) * (E1 * qq)" unfolding \<Phi>v by (simp add: mult_ac)
  hence "a1 * \<Phi> = exp (- (\<sigma> * (x0 + \<theta> * lam))) * (x0 * (exp \<sigma> - 1) + E1)"
    by (simp only: A B)
  hence key: "a1 * \<Phi> = empty_mgf lam \<theta> \<sigma>"
    unfolding empty_mgf_def E1_def z_def tau_def x0_def .
  have fe: "(\<lambda>x. exp (\<sigma> * empty_S \<theta> x))
      = (\<lambda>x. a1^m * exp ((\<Sum>j<m. g (snd x j)) + tau * (real (fst x) - real n)))"
  proof (rule ext)
    fix x
    have "a1^m = exp (real m * (- (\<sigma> * x0)))" unfolding a1_def by (rule exp_of_nat_mult[symmetric])
    moreover have "\<sigma> * empty_S \<theta> x
        = real m * (- (\<sigma> * x0)) + ((\<Sum>j<m. g (snd x j)) + tau * (real (fst x) - real n))"
      unfolding empty_S_def g_def tau_def x0_def by (simp add: algebra_simps sum_distrib_left)
    ultimately show "exp (\<sigma> * empty_S \<theta> x)
        = a1^m * exp ((\<Sum>j<m. g (snd x j)) + tau * (real (fst x) - real n))"
      by (simp only: exp_add)
  qed
  show "integrable (measure_pmf ?P) (\<lambda>x. exp (\<sigma> * empty_S \<theta> x))"
    unfolding fe using J(2) by simp
  have "measure_pmf.expectation ?P (\<lambda>x. exp (\<sigma> * empty_S \<theta> x)) = a1^m * \<Phi>^m"
    unfolding fe \<Phi>_def using J(3) by simp
  also have "\<dots> = (a1 * \<Phi>)^m" by (rule power_mult_distrib[symmetric])
  finally show "measure_pmf.expectation ?P (\<lambda>x. exp (\<sigma> * empty_S \<theta> x)) = (empty_mgf lam \<theta> \<sigma>)^m"
    by (simp only: key)
qed

lemma empty_event:
  "{\<omega>. P (real (empty_registers \<omega>))}
     = {\<omega>. (\<lambda>j\<in>{..<m}. reg j \<omega>) \<in> {v. P (\<Sum>j<m. of_bool (v j = 0))}}"
proof -
  have e: "(\<Sum>j<m. of_bool ((\<lambda>j\<in>{..<m}. reg j \<omega>) j = 0)) = real (empty_registers \<omega>)" for \<omega>
  proof -
    have "(\<Sum>j<m. (of_bool ((\<lambda>j\<in>{..<m}. reg j \<omega>) j = 0) :: real))
        = (\<Sum>j<m. of_bool (reg j \<omega> = 0))"
      by (rule sum.cong[OF refl]) simp
    thus ?thesis by (simp only: empty_registers_sum)
  qed
  show ?thesis by (simp only: e mem_Collect_eq)
qed

lemma empty_upper_core:
  fixes \<theta> s q c :: real and W :: "nat set"
  assumes \<theta>: "0 \<le> \<theta>" and s: "0 \<le> s"
    and W: "\<And>k. k \<in> W \<Longrightarrow> k \<le> n"
    and Wc: "\<And>k. k \<in> W \<Longrightarrow> - c \<le> \<theta> * (real k - real n)"
    and nW: "n \<in> W"
  shows "measure_pmf.prob \<Omega> {\<omega>. real m * q \<le> real (empty_registers \<omega>)}
       \<le> exp (- s * (real m * (q - exp (- lam)) - c)) * (empty_mgf lam \<theta> s)^m
         / measure_pmf.prob (poisson_pmf (real n)) W"
proof -
  define A where "A = {v :: nat \<Rightarrow> nat. real m * q \<le> (\<Sum>j<m. of_bool (v j = 0))}"
  define t where "t = real m * (q - exp (- lam)) - c"
  define B where "B = {x :: nat \<times> (nat \<Rightarrow> nat). t \<le> empty_S \<theta> x}"
  define \<pi> where "\<pi> = measure_pmf.prob (poisson_pmf (real n)) W"
  have down: "down_closed m A"
    unfolding down_closed_def
  proof (intro allI impI)
    fix f g :: "nat \<Rightarrow> nat"
    assume g: "g \<in> A" and fg: "\<forall>j<m. f j \<le> g j"
    have "(\<Sum>j<m. of_bool (g j = 0) :: real) \<le> (\<Sum>j<m. of_bool (f j = 0))"
      using fg by (intro sum_mono) auto
    thus "f \<in> A" using g unfolding A_def by simp
  qed
  have ev: "measure_pmf.prob \<Omega> {\<omega>. real m * q \<le> real (empty_registers \<omega>)}
      = measure_pmf.prob (regs_pmf m n) A"
    unfolding A_def empty_event[of "\<lambda>x. real m * q \<le> x"] by (rule prob_regs)
  have AB: "(k, v) \<in> B" if k: "k \<in> W" and v: "v \<in> A" for k v
  proof -
    have "real m * q \<le> (\<Sum>j<m. of_bool (v j = 0))" using v by (simp add: A_def)
    thus ?thesis unfolding B_def t_def empty_S_def using Wc[OF k] by (simp add: algebra_simps)
  qed
  have tr: "measure_pmf.prob (regs_pmf m n) A * \<pi> \<le> measure_pmf.prob (poi_joint m (real n)) B"
    unfolding \<pi>_def by (rule transfer_window_down[OF down W]) (auto intro: AB)
  have pi_pos: "0 < \<pi>"
    unfolding \<pi>_def by (rule measure_pmf_posI[of n]) (use n_pos nW in simp_all)
  have "measure_pmf.prob (poi_joint m (real n)) B
      \<le> exp (- s * t) * measure_pmf.expectation (poi_joint m (real n)) (\<lambda>x. exp (s * empty_S \<theta> x))"
    unfolding B_def by (rule chernoff_pmf[OF s empty_mgf_joint(1)])
  hence "measure_pmf.prob (regs_pmf m n) A * \<pi> \<le> exp (- s * t) * (empty_mgf lam \<theta> s)^m"
    using tr unfolding empty_mgf_joint(2) by linarith
  hence "measure_pmf.prob (regs_pmf m n) A \<le> exp (- s * t) * (empty_mgf lam \<theta> s)^m / \<pi>"
    using pi_pos by (simp add: pos_le_divide_eq)
  thus ?thesis unfolding ev t_def \<pi>_def .
qed

lemma empty_lower_core:
  fixes \<theta> s q c :: real and W :: "nat set"
  assumes \<theta>: "0 \<le> \<theta>" and s: "0 \<le> s"
    and W: "\<And>k. k \<in> W \<Longrightarrow> n \<le> k"
    and Wc: "\<And>k. k \<in> W \<Longrightarrow> \<theta> * (real k - real n) \<le> c"
    and nW: "n \<in> W"
  shows "measure_pmf.prob \<Omega> {\<omega>. real (empty_registers \<omega>) \<le> real m * q}
       \<le> exp (s * (real m * (q - exp (- lam)) + c)) * (empty_mgf lam \<theta> (- s))^m
         / measure_pmf.prob (poisson_pmf (real n)) W"
proof -
  define A where "A = {v :: nat \<Rightarrow> nat. (\<Sum>j<m. of_bool (v j = 0)) \<le> real m * q}"
  define t where "t = real m * (q - exp (- lam)) + c"
  define B where "B = {x :: nat \<times> (nat \<Rightarrow> nat). - t \<le> - empty_S \<theta> x}"
  define \<pi> where "\<pi> = measure_pmf.prob (poisson_pmf (real n)) W"
  have up: "up_closed m A"
    unfolding up_closed_def
  proof (intro allI impI)
    fix f g :: "nat \<Rightarrow> nat"
    assume f: "f \<in> A" and fg: "\<forall>j<m. f j \<le> g j"
    have "(\<Sum>j<m. of_bool (g j = 0) :: real) \<le> (\<Sum>j<m. of_bool (f j = 0))"
      using fg by (intro sum_mono) auto
    thus "g \<in> A" using f unfolding A_def by simp
  qed
  have ev: "measure_pmf.prob \<Omega> {\<omega>. real (empty_registers \<omega>) \<le> real m * q}
      = measure_pmf.prob (regs_pmf m n) A"
    unfolding A_def empty_event[of "\<lambda>x. x \<le> real m * q"] by (rule prob_regs)
  have AB: "(k, v) \<in> B" if k: "k \<in> W" and v: "v \<in> A" for k v
  proof -
    have "(\<Sum>j<m. of_bool (v j = 0)) \<le> real m * q" using v by (simp add: A_def)
    thus ?thesis unfolding B_def t_def empty_S_def using Wc[OF k] by (simp add: algebra_simps)
  qed
  have tr: "measure_pmf.prob (regs_pmf m n) A * \<pi> \<le> measure_pmf.prob (poi_joint m (real n)) B"
    unfolding \<pi>_def by (rule transfer_window_up[OF up W]) (auto intro: AB)
  have pi_pos: "0 < \<pi>"
    unfolding \<pi>_def by (rule measure_pmf_posI[of n]) (use n_pos nW in simp_all)
  have fe: "(\<lambda>x. exp (s * - empty_S \<theta> x)) = (\<lambda>x. exp (- s * empty_S \<theta> x))" by simp
  have "measure_pmf.prob (poi_joint m (real n)) B
      \<le> exp (- s * - t)
        * measure_pmf.expectation (poi_joint m (real n)) (\<lambda>x. exp (s * - empty_S \<theta> x))"
    unfolding B_def by (rule chernoff_pmf[OF s]) (simp only: fe empty_mgf_joint(1))
  hence "measure_pmf.prob (regs_pmf m n) A * \<pi> \<le> exp (s * t) * (empty_mgf lam \<theta> (- s))^m"
    using tr unfolding fe empty_mgf_joint(2) by simp
  hence "measure_pmf.prob (regs_pmf m n) A \<le> exp (s * t) * (empty_mgf lam \<theta> (- s))^m / \<pi>"
    using pi_pos by (simp add: pos_le_divide_eq)
  thus ?thesis unfolding ev t_def \<pi>_def .
qed

text \<open>
  Lemma 11 (b) of the paper, for every \<open>s \<ge> 0\<close> and every real \<open>q\<close>: many
  empty registers (window to the left of \<open>n\<close>; the width \<open>w = n\<close> gives the
  half-line), and few empty registers (window to the right, and the
  half-line when \<open>\<theta> = 0\<close>).
\<close>

theorem empty_upper_tail:
  fixes \<theta> s q :: real and w :: nat
  assumes \<theta>: "0 \<le> \<theta>" and s: "0 \<le> s"
  shows "measure_pmf.prob \<Omega> {\<omega>. real m * q \<le> real (empty_registers \<omega>)}
       \<le> exp (- s * (real m * (q - exp (- lam)) - \<theta> * real w)) * (empty_mgf lam \<theta> s)^m
         / measure_pmf.prob (poisson_pmf (real n)) {n - w..n}"
proof (rule empty_upper_core[OF \<theta> s])
  fix k assume k: "k \<in> {n - w..n}"
  show "k \<le> n" using k by simp
  have "n \<le> k + w" using k by auto
  hence "real n \<le> real (k + w)" by (rule of_nat_mono)
  hence "- real w \<le> real k - real n" by simp
  hence "\<theta> * (- real w) \<le> \<theta> * (real k - real n)" using \<theta> by (rule mult_left_mono)
  thus "- (\<theta> * real w) \<le> \<theta> * (real k - real n)" by simp
qed simp

theorem empty_lower_tail:
  fixes \<theta> s q :: real and w :: nat
  assumes \<theta>: "0 \<le> \<theta>" and s: "0 \<le> s"
  shows "measure_pmf.prob \<Omega> {\<omega>. real (empty_registers \<omega>) \<le> real m * q}
       \<le> exp (s * (real m * (q - exp (- lam)) + \<theta> * real w)) * (empty_mgf lam \<theta> (- s))^m
         / measure_pmf.prob (poisson_pmf (real n)) {n..n + w}"
proof (rule empty_lower_core[OF \<theta> s])
  fix k assume k: "k \<in> {n..n + w}"
  show "n \<le> k" using k by simp
  have "real k \<le> real (n + w)" using k by (intro of_nat_mono) simp
  hence "real k - real n \<le> real w" by simp
  thus "\<theta> * (real k - real n) \<le> \<theta> * real w" using \<theta> by (rule mult_left_mono)
qed simp

theorem empty_lower_tail_halfline:
  fixes s q :: real
  assumes s: "0 \<le> s"
  shows "measure_pmf.prob \<Omega> {\<omega>. real (empty_registers \<omega>) \<le> real m * q}
       \<le> exp (s * (real m * (q - exp (- lam)))) * (empty_mgf lam 0 (- s))^m
         / measure_pmf.prob (poisson_pmf (real n)) {n..}"
  using empty_lower_core[of 0 s "{n..}" 0 q] s by simp

end

end
