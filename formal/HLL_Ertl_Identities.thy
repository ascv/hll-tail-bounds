section \<open>Ertl's estimator: two identities of Lemma 8 in full\<close>

text \<open>
  Two statements of Lemma 8 of the paper that the proofs of the tail
  bounds use only in a special form.

  \<^item> Lemma 8 (b), second identity. The theory \<open>HLL_Ertl\<close> defines the slope of
    the tangent of the correction function \<open>\<phi>\<close> at \<open>x\<^sub>0 = e\<^sup>-\<^sup>\<lambda>\<close> by the formula
    \<open>e\<^sup>\<lambda> H\<^sub>2(\<lambda>) / (2 \<lambda>\<^sup>2)\<close>. Here \<open>\<phi>\<close> is shown to be differentiable on
    \<open>(0, 1)\<close>, with that number as its derivative at \<open>x\<^sub>0\<close>, so that
    \<open>\<lambda>\<^sup>2 x\<^sub>0 \<phi>'(x\<^sub>0) = H\<^sub>2 / 2\<close>.
  \<^item> Lemma 8 (c). The theory \<open>HLL_Ertl_Adjusted\<close> proves the size-bias
    identity for nonnegative functions. Here it is proved for every
    bounded function \<open>g\<close>, in the form of the paper:
    \<open>Cov(g(M\<^sub>1), N\<^sub>1) = \<lambda> (E g(max(M\<^sub>1, R)) - E g(M\<^sub>1))\<close> with a rank \<open>R\<close>
    independent of \<open>M\<^sub>1\<close>, together with the two covariances that the
    paper derives from it.
\<close>

theory HLL_Ertl_Identities
  imports HLL_Ertl_Adjusted
begin

subsection \<open>The derivative of the correction function\<close>

text \<open>The terms of the differentiated series at \<open>x = e\<^sup>-\<^sup>l\<close>.\<close>

lemma phi_deriv_term:
  fixes l :: real
  assumes l: "0 < l"
  shows "2^k * (real (2^(Suc k)) * (exp (- l))^(2^(Suc k) - 1))
       = exp l / (2 * l^2) * dterm 2 (l * 2^(Suc k))"
proof -
  define N where "N = (2::nat)^(Suc k)"
  define c where "c = (2::real)^k"
  have N1: "1 \<le> N" unfolding N_def by simp
  have rN: "real N = 2 * c" unfolding N_def c_def by simp
  have "real (N - 1) = real N - 1" using N1 by (simp add: of_nat_diff)
  hence "(exp (- l))^(N - 1) = exp (- (l * real N) + l)"
    unfolding exp_neg_power by (simp add: algebra_simps)
  hence p: "(exp (- l))^(N - 1) = exp (- (l * real N)) * exp l" by (simp only: exp_add)
  have gen: "c * (2 * c * (E * X)) = X / (2 * l^2) * ((l * (2 * c))^2 * E)" for E X :: real
    using l by (simp add: field_simps power2_eq_square)
  have "c * (real N * (exp (- l))^(N - 1)) = exp l / (2 * l^2) * dterm 2 (l * real N)"
    unfolding p rN dterm_def by (rule gen)
  moreover have "real N = 2^(Suc k)" unfolding N_def by simp
  ultimately show ?thesis unfolding N_def c_def by simp
qed

text \<open>
  The series for \<open>\<phi>\<close> may be differentiated term by term on \<open>(0, 1)\<close>: on
  \<open>[0, b]\<close> with \<open>b < 1\<close> the differentiated series is dominated by a
  convergent series that does not depend on \<open>x\<close>.
\<close>

theorem phi_has_derivative_exp:
  fixes l :: real
  assumes l: "0 < l"
  shows "(ertl_phi has_real_derivative ertl_slope l) (at (exp (- l)))"
proof -
  define h where "h = l / 2"
  define b where "b = exp (- h)"
  define S where "S = {0..b}"
  define f where "f = (\<lambda>(k::nat) (x::real). 2^k * x^(2^(Suc k)))"
  define f' where "f' = (\<lambda>(k::nat) (x::real). 2^k * (real (2^(Suc k)) * x^(2^(Suc k) - 1)))"
  define M where "M = (\<lambda>k::nat. exp h / (2 * h^2) * dterm 2 (h * 2^(Suc k)))"
  have h: "0 < h" unfolding h_def using l by simp
  have b0: "0 < b" unfolding b_def by simp
  have x0: "exp (- l) \<in> interior S"
  proof -
    have "exp (- l) < b" unfolding b_def h_def using l by simp
    thus ?thesis unfolding S_def by simp
  qed
  have conv: "convex S" unfolding S_def by simp
  have d: "(f k has_field_derivative f' k x) (at x within S)" for k x
    unfolding f_def f'_def by (auto intro!: derivative_eq_intros)
  have sM: "summable M" unfolding M_def by (intro summable_mult summable_H h)
  have bound: "norm (f' k x) \<le> M k" if "x \<in> S" for k x
  proof -
    have x: "0 \<le> x" "x \<le> b" using that unfolding S_def by simp_all
    have nn: "0 \<le> f' k x" unfolding f'_def using x(1) by simp
    have "x^(2^(Suc k) - 1) \<le> b^(2^(Suc k) - 1)" by (rule power_mono[OF x(2) x(1)])
    hence "f' k x \<le> f' k b" unfolding f'_def by (intro mult_left_mono) simp_all
    also have "f' k b = M k" unfolding f'_def b_def M_def by (rule phi_deriv_term[OF h])
    finally show ?thesis using nn by simp
  qed
  have uc: "uniformly_convergent_on S (\<lambda>n x. \<Sum>i<n. f' i x)"
    by (rule Weierstrass_m_test'[OF bound sM])
  have z: "0 \<in> S" unfolding S_def using b0 by simp
  have s0: "summable (\<lambda>k. f k 0)" unfolding f_def by (simp add: power_0_left)
  note D = has_field_derivative_series'[OF conv d uc z s0 x0]
  have e1: "(\<lambda>x. \<Sum>n. f n x) = ertl_phi" by (rule ext) (simp add: f_def ertl_phi_def)
  have tm: "f' k (exp (- l)) = exp l / (2 * l^2) * dterm 2 (l * 2^(Suc k))" for k
    unfolding f'_def by (rule phi_deriv_term[OF l])
  have "(\<Sum>n. f' n (exp (- l))) = (\<Sum>k. exp l / (2 * l^2) * dterm 2 (l * 2^(Suc k)))"
    by (simp only: tm)
  also have "\<dots> = exp l / (2 * l^2) * (\<Sum>k. dterm 2 (l * 2^(Suc k)))"
    by (rule suminf_mult[OF summable_H[OF l]])
  finally have e2: "(\<Sum>n. f' n (exp (- l))) = ertl_slope l"
    by (simp add: ertl_slope_def dyadic_H_def)
  show ?thesis using D(2) unfolding e1 e2 .
qed

text \<open>The correction function is differentiable at every point of \<open>(0, 1)\<close>.\<close>

corollary phi_has_derivative:
  fixes x :: real
  assumes "0 < x" "x < 1"
  shows "(ertl_phi has_real_derivative ertl_slope (- ln x)) (at x)"
proof -
  have "0 < - ln x" using assms by simp
  from phi_has_derivative_exp[OF this] show ?thesis using assms by simp
qed

corollary phi_deriv_exp: "0 < l \<Longrightarrow> deriv ertl_phi (exp (- l)) = ertl_slope l"
  by (rule DERIV_imp_deriv[OF phi_has_derivative_exp])

text \<open>Lemma 8 (b) of the paper, second identity: \<open>\<lambda>\<^sup>2 x\<^sub>0 \<phi>'(x\<^sub>0) = H\<^sub>2(\<lambda>) / 2\<close>.\<close>

theorem phi_deriv_identity:
  fixes l :: real
  assumes l: "0 < l"
  shows "l^2 * exp (- l) * deriv ertl_phi (exp (- l)) = dyadic_H 2 l / 2"
proof -
  have gen: "l^2 * E * (X * H / (2 * l^2)) = H / 2" if "E * X = 1" for E X H :: real
  proof -
    have "l^2 * E * (X * H / (2 * l^2)) = (E * X) * H / 2" using l by (simp add: field_simps)
    thus ?thesis by (simp add: that)
  qed
  have "exp (- l) * exp l = (1::real)" by (simp add: exp_minus)
  thus ?thesis unfolding phi_deriv_exp[OF l] ertl_slope_def by (rule gen)
qed


subsection \<open>The register with one more item\<close>

text \<open>A law on the natural numbers is determined by its distribution function.\<close>

lemma nat_pmf_eqI_cdf:
  fixes p q :: "nat pmf"
  assumes "\<And>l. measure_pmf.prob p {..l} = measure_pmf.prob q {..l}"
  shows "p = q"
proof (rule pmf_eqI)
  fix k :: nat
  have pm: "pmf r k = measure_pmf.prob r {..k}
      - (if k = 0 then 0 else measure_pmf.prob r {..k - 1})" for r :: "nat pmf"
  proof (cases k)
    case 0
    have "{..0::nat} = {0}" by auto
    thus ?thesis using 0 by (simp add: measure_pmf_single)
  next
    case (Suc j)
    have "{..Suc j} = {Suc j} \<union> {..j}" by auto
    moreover have "measure_pmf.prob r ({Suc j} \<union> {..j})
        = measure_pmf.prob r {Suc j} + measure_pmf.prob r {..j}"
      by (rule measure_pmf.finite_measure_Union) auto
    ultimately show ?thesis using Suc by (simp add: measure_pmf_single)
  qed
  show "pmf p k = pmf q k" unfolding pm by (simp add: assms)
qed

lemma rank_cdf: "measure_pmf.prob rank_pmf {..l} = 1 - (1/2)^l"
proof -
  have "{..l} = space (measure_pmf rank_pmf) - {r. l < r}" by auto
  hence "measure_pmf.prob rank_pmf {..l} = 1 - measure_pmf.prob rank_pmf {r. l < r}"
    by (simp only: measure_pmf.prob_compl sets_measure_pmf UNIV_I)
  thus ?thesis by (simp only: rank_tail)
qed

text \<open>
  The law \<open>preg1_pmf \<nu>\<close> of the register with one more item is the law of
  \<open>max(M\<^sub>1, R)\<close>, where \<open>R\<close> is a rank independent of the register \<open>M\<^sub>1\<close>.
\<close>

lemma preg1_eq_max:
  assumes \<nu>: "0 < \<nu>"
  shows "preg1_pmf \<nu> = map_pmf (\<lambda>y. max (fst y) (snd y)) (pair_pmf (preg_pmf \<nu>) rank_pmf)"
proof (rule nat_pmf_eqI_cdf)
  fix l :: nat
  have v: "(\<lambda>y::nat \<times> nat. max (fst y) (snd y)) -` {..l} = {..l} \<times> {..l}" by auto
  have "measure_pmf.prob (map_pmf (\<lambda>y. max (fst y) (snd y)) (pair_pmf (preg_pmf \<nu>) rank_pmf)) {..l}
      = measure_pmf.prob (pair_pmf (preg_pmf \<nu>) rank_pmf) ({..l} \<times> {..l})"
    by (simp add: v)
  also have "\<dots> = measure_pmf.prob (preg_pmf \<nu>) {..l} * measure_pmf.prob rank_pmf {..l}"
    by (rule measure_pair_pmf)
  also have "\<dots> = exp (- (\<nu> * (1/2)^l)) * (1 - (1/2)^l)"
    by (simp only: preg_cdf[OF \<nu>] rank_cdf)
  finally show "measure_pmf.prob (preg1_pmf \<nu>) {..l}
      = measure_pmf.prob (map_pmf (\<lambda>y. max (fst y) (snd y)) (pair_pmf (preg_pmf \<nu>) rank_pmf)) {..l}"
    by (simp add: preg1_cdf[OF \<nu>] mult.commute)
qed


subsection \<open>Lemma 8 (c): the covariance with the number of items\<close>

text \<open>The size-bias identity for a bounded function.\<close>

lemma pjoint_size_bias_bounded:
  fixes g :: "nat \<Rightarrow> real"
  assumes \<nu>: "0 < \<nu>" and g: "\<And>k. \<bar>g k\<bar> \<le> C"
  shows "integrable (measure_pmf (pjoint \<nu>)) (\<lambda>x. real (fst x) * g (snd x))"
    and "measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. real (fst x) * g (snd x))
       = \<nu> * measure_pmf.expectation (preg1_pmf \<nu>) g"
proof -
  let ?q = "preg1_pmf \<nu>" and ?pj = "pjoint \<nu>"
  define h where "h k = g k + C" for k
  define c where "c = measure_pmf.expectation ?q h"
  have h0: "0 \<le> h k" for k unfolding h_def using g[of k] by linarith
  have hb: "h k \<le> 2 * C" for k unfolding h_def using g[of k] by linarith
  have ig: "integrable (measure_pmf ?q) g"
    by (rule measure_pmf.integrable_const_bound[where B = C]) (simp_all add: g)
  have ih: "integrable (measure_pmf ?q) h"
    unfolding h_def by (intro Bochner_Integration.integrable_add ig) simp
  have c0: "0 \<le> c" unfolding c_def by (rule integral_nonneg_AE) (simp add: h0)
  have c_eq: "c = measure_pmf.expectation ?q g + C"
    unfolding c_def h_def by (simp add: Bochner_Integration.integral_add[OF ig])
  have nnh: "(\<integral>\<^sup>+M. ennreal (h M) \<partial>measure_pmf ?q) = ennreal c"
    unfolding c_def by (rule nn_integral_eq_integral[OF ih]) (simp add: h0)
  have "(\<integral>\<^sup>+x. ennreal (real (fst x) * h (snd x)) \<partial>measure_pmf ?pj)
      = (\<integral>\<^sup>+x. ennreal (real (fst x)) * ennreal (h (snd x)) \<partial>measure_pmf ?pj)"
    by (intro nn_integral_cong) (simp add: ennreal_mult h0)
  also have "\<dots> = ennreal \<nu> * (\<integral>\<^sup>+M. ennreal (h M) \<partial>measure_pmf ?q)"
    by (rule pjoint_size_bias[OF \<nu>])
  also have "\<dots> = ennreal \<nu> * ennreal c" by (simp only: nnh)
  also have "\<dots> = ennreal (\<nu> * c)"
    by (rule ennreal_mult[symmetric]) (use \<nu> c0 in simp_all)
  finally have e: "(\<integral>\<^sup>+x. ennreal (real (fst x) * h (snd x)) \<partial>measure_pmf ?pj)
      = ennreal (\<nu> * c)" .
  have nn: "0 \<le> real (fst x) * h (snd x)" for x :: "nat \<times> nat" using h0 by simp
  have lc: "0 \<le> \<nu> * c" using \<nu> c0 by simp
  have iNh: "integrable (measure_pmf ?pj) (\<lambda>x. real (fst x) * h (snd x))"
    by (rule nn_integral_to_expectation(1)[OF nn lc e])
  have eNh: "measure_pmf.expectation ?pj (\<lambda>x. real (fst x) * h (snd x)) = \<nu> * c"
    by (rule nn_integral_to_expectation(2)[OF nn lc e])
  have iN: "integrable (measure_pmf ?pj) (\<lambda>x. real (fst x))"
    by (rule iffD2[OF pjoint_fst(1) poisson_moment1(1)[OF \<nu>]])
  have eN: "measure_pmf.expectation ?pj (\<lambda>x. real (fst x)) = \<nu>"
    by (simp only: pjoint_fst(2) poisson_moment1(2)[OF \<nu>])
  have iCN: "integrable (measure_pmf ?pj) (\<lambda>x. C * real (fst x))"
    by (rule integrable_mult_right[OF iN])
  have split: "(\<lambda>x::nat \<times> nat. real (fst x) * g (snd x))
      = (\<lambda>x. real (fst x) * h (snd x) - C * real (fst x))"
    by (rule ext) (simp add: h_def algebra_simps)
  show "integrable (measure_pmf ?pj) (\<lambda>x. real (fst x) * g (snd x))"
    unfolding split by (rule Bochner_Integration.integrable_diff[OF iNh iCN])
  have "measure_pmf.expectation ?pj (\<lambda>x. real (fst x) * g (snd x))
      = measure_pmf.expectation ?pj (\<lambda>x. real (fst x) * h (snd x))
        - measure_pmf.expectation ?pj (\<lambda>x. C * real (fst x))"
    unfolding split by (rule Bochner_Integration.integral_diff[OF iNh iCN])
  also have "\<dots> = \<nu> * c - C * \<nu>" by (simp add: eNh eN)
  also have "\<dots> = \<nu> * measure_pmf.expectation ?q g" unfolding c_eq by (simp add: algebra_simps)
  finally show "measure_pmf.expectation ?pj (\<lambda>x. real (fst x) * g (snd x))
      = \<nu> * measure_pmf.expectation ?q g" .
qed

text \<open>
  Lemma 8 (c) of the paper. The pair \<open>(N\<^sub>1, M\<^sub>1)\<close> has the law \<open>pjoint \<nu>\<close>, and
  the covariance is written out as \<open>E[g(M\<^sub>1) N\<^sub>1] - E[g(M\<^sub>1)] E[N\<^sub>1]\<close>.
\<close>

theorem pjoint_covariance:
  fixes g :: "nat \<Rightarrow> real"
  assumes \<nu>: "0 < \<nu>" and g: "\<And>k. \<bar>g k\<bar> \<le> C"
  shows "measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. g (snd x) * real (fst x))
         - measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. g (snd x))
           * measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. real (fst x))
       = \<nu> * (measure_pmf.expectation (pair_pmf (preg_pmf \<nu>) rank_pmf)
                (\<lambda>y. g (max (fst y) (snd y)))
             - measure_pmf.expectation (preg_pmf \<nu>) g)"
proof -
  have e1: "measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. g (snd x) * real (fst x))
      = \<nu> * measure_pmf.expectation (preg1_pmf \<nu>) g"
    using pjoint_size_bias_bounded(2)[OF \<nu> g] by (simp add: mult.commute)
  have e2: "measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. g (snd x))
      = measure_pmf.expectation (preg_pmf \<nu>) g"
    by (rule pjoint_snd(2))
  have e3: "measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. real (fst x)) = \<nu>"
    by (simp only: pjoint_fst(2) poisson_moment1(2)[OF \<nu>])
  have e4: "measure_pmf.expectation (preg1_pmf \<nu>) g
      = measure_pmf.expectation (pair_pmf (preg_pmf \<nu>) rank_pmf) (\<lambda>y. g (max (fst y) (snd y)))"
    unfolding preg1_eq_max[OF \<nu>] by (rule integral_map_pmf)
  show ?thesis unfolding e1 e2 e3 e4 by (simp add: algebra_simps)
qed

text \<open>
  The two consequences stated in the paper:
  \<open>Cov(2\<^sup>-\<^sup>M, N\<^sub>1) = - G\<^sub>2 / (2 \<lambda>)\<close> and \<open>Cov(1{M\<^sub>1 = 0}, N\<^sub>1) = - \<lambda> x\<^sub>0\<close>.
\<close>

lemma pjoint_cov_preg1:
  fixes g :: "nat \<Rightarrow> real"
  assumes \<nu>: "0 < \<nu>" and g: "\<And>k. \<bar>g k\<bar> \<le> C"
  shows "measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. g (snd x) * real (fst x))
         - measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. g (snd x))
           * measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. real (fst x))
       = \<nu> * (measure_pmf.expectation (preg1_pmf \<nu>) g - measure_pmf.expectation (preg_pmf \<nu>) g)"
proof -
  have "measure_pmf.expectation (preg1_pmf \<nu>) g
      = measure_pmf.expectation (pair_pmf (preg_pmf \<nu>) rank_pmf) (\<lambda>y. g (max (fst y) (snd y)))"
    unfolding preg1_eq_max[OF \<nu>] by (rule integral_map_pmf)
  thus ?thesis using pjoint_covariance[OF \<nu> g] by simp
qed

corollary pjoint_cov_half:
  assumes \<nu>: "0 < \<nu>"
  shows "measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. (1/2)^(snd x) * real (fst x))
         - measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. (1/2)^(snd x))
           * measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. real (fst x))
       = - dyadic_G 2 \<nu> / (2 * \<nu>)"
proof -
  have b: "\<bar>(1/2 :: real)^k\<bar> \<le> 1" for k :: nat by (simp add: power_le_one)
  have gen: "v * (a / (2 * v) - b / (2 * v^2) - a / (2 * v)) = - b / (2 * v)" if "0 < v"
    for v a b :: real
    using that by (simp add: field_simps power2_eq_square)
  have "measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. (1/2)^(snd x) * real (fst x))
      - measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. (1/2)^(snd x))
        * measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. real (fst x))
      = \<nu> * (measure_pmf.expectation (preg1_pmf \<nu>) (\<lambda>k. (1/2)^k)
          - measure_pmf.expectation (preg_pmf \<nu>) (\<lambda>k. (1/2)^k))"
    by (rule pjoint_cov_preg1[OF \<nu> b])
  also have "\<dots> = - dyadic_G 2 \<nu> / (2 * \<nu>)"
    unfolding preg1_half[OF \<nu>] preg_half[OF \<nu>] by (rule gen[OF \<nu>])
  finally show ?thesis .
qed

corollary pjoint_cov_zero:
  assumes \<nu>: "0 < \<nu>"
  shows "measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. of_bool (snd x = 0) * real (fst x))
         - measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. of_bool (snd x = 0))
           * measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. real (fst x))
       = - (\<nu> * exp (- \<nu>))"
proof -
  have b: "\<bar>of_bool (k = 0) :: real\<bar> \<le> 1" for k :: nat by simp
  have "measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. of_bool (snd x = 0) * real (fst x))
      - measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. of_bool (snd x = 0))
        * measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. real (fst x))
      = \<nu> * (measure_pmf.expectation (preg1_pmf \<nu>) (\<lambda>k. of_bool (k = 0))
          - measure_pmf.expectation (preg_pmf \<nu>) (\<lambda>k. of_bool (k = 0)))"
    by (rule pjoint_cov_preg1[OF \<nu> b])
  also have "\<dots> = - (\<nu> * exp (- \<nu>))"
    unfolding preg1_zero[OF \<nu>] preg_zero_expectation[OF \<nu>] by simp
  finally show ?thesis .
qed

end
