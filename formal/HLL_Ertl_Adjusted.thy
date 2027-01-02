section \<open>Ertl's estimator: the regression adjustment and Theorem 4\<close>

text \<open>
  This theory proves Theorem 4 of the paper for every adjustment fraction
  \<open>t \<in> [0, 1]\<close> and every finite window \<open>[n, n + w]\<close>. The summand of
  register \<open>j\<close> is \<open>W(M\<^sub>j) + \<theta> (N\<^sub>j - 1)\<close>, where \<open>N\<^sub>j\<close> is the number of items
  of the register, so the sum over the registers is
  \<open>\<Sum> W(M\<^sub>j) + \<theta> (N - m)\<close> and involves the items only through their total
  number \<open>N\<close>. Its moment generating function in the Poisson model is
  computed with the tilting identity of the theory \<open>HLL_Window\<close>, which
  shows that it is the \<open>m\<close>-th power of the moment generating function of
  one summand; no joint law of all the pairs \<open>(N\<^sub>j, M\<^sub>j)\<close> is needed. The
  mean, the variance and the lower bound of one summand are Lemma 9 of
  the paper; the covariance with the number of items is computed from the
  size-bias identity for the Poisson law (Lemma 8 (c)).
\<close>

theory HLL_Ertl_Adjusted
  imports HLL_Window HLL_Ertl
begin

subsection \<open>The left bound for a summand that need not be bounded\<close>

text \<open>
  The left bound of Lemma 4 for a variable that is nonnegative and has a
  finite second moment and a positive mean; boundedness is not needed.
\<close>

lemma mgf_left_general:
  fixes Y :: "'a \<Rightarrow> real" and mu var s :: real
  assumes nonneg: "\<And>\<omega>. \<omega> \<in> set_pmf p \<Longrightarrow> 0 \<le> Y \<omega>"
    and intY: "integrable (measure_pmf p) Y"
    and int2: "integrable (measure_pmf p) (\<lambda>\<omega>. (Y \<omega> - mu)^2)"
    and mu: "measure_pmf.expectation p Y = mu" and mu_pos: "0 < mu"
    and var: "measure_pmf.expectation p (\<lambda>\<omega>. (Y \<omega> - mu)^2) = var"
    and s: "0 \<le> s" "s * mu < 3"
  shows "integrable (measure_pmf p) (\<lambda>\<omega>. exp (- s * (Y \<omega> - mu)))"
    and "measure_pmf.expectation p (\<lambda>\<omega>. exp (- s * (Y \<omega> - mu)))
       \<le> exp (var * s^2 / (2 * (1 - (mu/3) * s)))"
proof -
  have var0: "0 \<le> var" unfolding var[symmetric] by (rule integral_nonneg_AE) simp
  show intE: "integrable (measure_pmf p) (\<lambda>\<omega>. exp (- s * (Y \<omega> - mu)))"
  proof (rule measure_pmf.integrable_const_bound[where B = "exp (s * mu)"])
    show "AE \<omega> in measure_pmf p. norm (exp (- s * (Y \<omega> - mu))) \<le> exp (s * mu)"
    proof (subst AE_measure_pmf_iff, intro ballI)
      fix \<omega> assume w: "\<omega> \<in> set_pmf p"
      have "0 \<le> s * Y \<omega>" using nonneg[OF w] s(1) by simp
      hence "- s * (Y \<omega> - mu) \<le> s * mu" by (simp add: algebra_simps)
      thus "norm (exp (- s * (Y \<omega> - mu))) \<le> exp (s * mu)" by simp
    qed
  qed simp
  show "measure_pmf.expectation p (\<lambda>\<omega>. exp (- s * (Y \<omega> - mu)))
       \<le> exp (var * s^2 / (2 * (1 - (mu/3) * s)))"
  proof (cases "s = 0")
    case True
    thus ?thesis by simp
  next
    case False
    hence sp: "0 < s" using s by simp
    define \<psi> where "\<psi> = (exp (s * mu) - 1 - s * mu) / (s * mu)^2"
    have sm: "0 < s * mu" using sp mu_pos by simp
    have ptw: "exp (- s * (Y \<omega> - mu)) \<le> 1 + (- s) * (Y \<omega> - mu) + (s^2 * \<psi>) * (Y \<omega> - mu)^2"
      if w: "\<omega> \<in> set_pmf p" for \<omega>
    proof -
      have "0 \<le> s * Y \<omega>" using nonneg[OF w] s(1) by simp
      hence le: "- s * (Y \<omega> - mu) \<le> s * mu" by (simp add: algebra_simps)
      have "exp (- s * (Y \<omega> - mu)) \<le> 1 + (- s * (Y \<omega> - mu)) + (- s * (Y \<omega> - mu))^2 * \<psi>"
        unfolding \<psi>_def by (rule bennett_pointwise[OF sm le])
      also have "(- s * (Y \<omega> - mu))^2 * \<psi> = (s^2 * \<psi>) * (Y \<omega> - mu)^2"
        by (simp add: power_mult_distrib)
      finally show ?thesis by simp
    qed
    have intc: "integrable (measure_pmf p) (\<lambda>\<omega>. Y \<omega> - mu)" using intY by simp
    have cm: "measure_pmf.expectation p (\<lambda>\<omega>. Y \<omega> - mu) = 0" using intY mu by simp
    have "measure_pmf.expectation p (\<lambda>\<omega>. exp (- s * (Y \<omega> - mu)))
        \<le> measure_pmf.expectation p (\<lambda>\<omega>. 1 + (- s) * (Y \<omega> - mu) + (s^2 * \<psi>) * (Y \<omega> - mu)^2)"
    proof (rule integral_mono_AE[OF intE])
      show "integrable (measure_pmf p) (\<lambda>\<omega>. 1 + (- s) * (Y \<omega> - mu) + (s^2 * \<psi>) * (Y \<omega> - mu)^2)"
        by (intro Bochner_Integration.integrable_add integrable_mult_right intc int2) simp
      show "AE \<omega> in measure_pmf p. exp (- s * (Y \<omega> - mu))
              \<le> 1 + (- s) * (Y \<omega> - mu) + (s^2 * \<psi>) * (Y \<omega> - mu)^2"
        using ptw by (simp add: AE_measure_pmf_iff)
    qed
    also have "\<dots> = 1 + (- s) * measure_pmf.expectation p (\<lambda>\<omega>. Y \<omega> - mu)
                    + (s^2 * \<psi>) * measure_pmf.expectation p (\<lambda>\<omega>. (Y \<omega> - mu)^2)"
      using intc int2 by simp
    also have "\<dots> = 1 + var / mu^2 * (exp (s * mu) - 1 - s * mu)"
      using sm sp mu_pos by (simp add: cm var \<psi>_def power_mult_distrib)
    also have "\<dots> \<le> exp (var / mu^2 * (exp (s * mu) - 1 - s * mu))"
      using exp_ge_add_one_self[of "var / mu^2 * (exp (s * mu) - 1 - s * mu)"] by simp
    also have "\<dots> \<le> exp (var * s^2 / (2 * (1 - (mu/3) * s)))"
    proof -
      have "exp (s * mu) - 1 - s * mu \<le> (s * mu)^2 / (2 * (1 - s * mu / 3))"
        using s sm by (intro exp_bernstein_bound) auto
      hence "var / mu^2 * (exp (s * mu) - 1 - s * mu)
          \<le> var / mu^2 * ((s * mu)^2 / (2 * (1 - s * mu / 3)))"
        using var0 by (intro mult_left_mono) auto
      also have "\<dots> = var * s^2 / (2 * (1 - (mu/3) * s))"
        using mu_pos by (simp add: power_mult_distrib field_simps)
      finally show ?thesis by simp
    qed
    finally show ?thesis .
  qed
qed

text \<open>The optimisation of the Chernoff bound when the variance may vanish.\<close>

lemma bernstein_from_mgf0:
  fixes S :: "'a \<Rightarrow> real" and V c x :: real
  assumes V: "0 \<le> V" and c: "0 < c" and x: "0 < x"
    and int: "\<And>s. 0 \<le> s \<Longrightarrow> integrable (measure_pmf p) (\<lambda>\<omega>. exp (s * S \<omega>))"
    and mgf: "\<And>s. 0 \<le> s \<Longrightarrow> s < 1 / c \<Longrightarrow>
        measure_pmf.expectation p (\<lambda>\<omega>. exp (s * S \<omega>)) \<le> exp (V * s^2 / (2 * (1 - c * s)))"
  shows "measure_pmf.prob p {\<omega>. x \<le> S \<omega>} \<le> exp (- (x^2) / (2 * (V + c * x)))"
proof (cases "V = 0")
  case False
  hence Vp: "0 < V" using V by simp
  show ?thesis by (rule bernstein_from_mgf[OF Vp c x int mgf])
next
  case True
  define s where "s = 1 / (2 * c)"
  have s0: "0 < s" unfolding s_def using c by simp
  have s1: "s < 1 / c" unfolding s_def using c by (simp add: field_simps)
  have "measure_pmf.prob p {\<omega> \<in> UNIV. x \<le> S \<omega>}
      \<le> exp (- s * x) * set_lebesgue_integral (measure_pmf p) UNIV (\<lambda>\<omega>. exp (s * S \<omega>))"
    by (rule measure_pmf.Chernoff_ineq_ge[OF s0]) (use int s0 in \<open>auto simp: set_integrable_def\<close>)
  hence "measure_pmf.prob p {\<omega>. x \<le> S \<omega>}
      \<le> exp (- s * x) * measure_pmf.expectation p (\<lambda>\<omega>. exp (s * S \<omega>))"
    by (simp add: set_lebesgue_integral_def)
  also have "\<dots> \<le> exp (- s * x) * exp (V * s^2 / (2 * (1 - c * s)))"
    using mgf[of s] s0 s1 by (intro mult_left_mono) auto
  also have "\<dots> = exp (- s * x)" by (simp add: True)
  also have "- s * x = - (x^2) / (2 * (V + c * x))"
    unfolding True s_def using c x by (simp add: field_simps power2_eq_square)
  finally show ?thesis .
qed


subsection \<open>Two bounds on the dyadic sums \<open>G\<^sub>r\<close>\<close>

lemma dyadic_G_le_geometric:
  assumes l: "0 < l" and r: "0 < r"
  shows "dyadic_G r l \<le> l^r / (1 - (1/2)^r)"
proof -
  have q: "norm ((1/2 :: real)^r) < 1" using half_power_less_one[OF r] by simp
  have sg: "summable (\<lambda>k. l^r * ((1/2)^r)^k)" by (intro summable_mult summable_geometric q)
  have "dyadic_G r l \<le> (\<Sum>k. l^r * ((1/2)^r)^k)"
    unfolding dyadic_G_def
  proof (rule suminf_le[OF _ summable_G[OF l r] sg])
    fix k :: nat
    have "0 \<le> l * (1/2)^k" using l by simp
    hence "dterm r (l * (1/2)^k) \<le> (l * (1/2)^k)^r" by (rule dterm_le_power)
    thus "dterm r (l * (1/2)^k) \<le> l^r * ((1/2)^r)^k" by (simp only: scaled_power)
  qed
  also have "\<dots> = l^r * (\<Sum>k. ((1/2)^r)^k)" by (rule suminf_mult[OF summable_geometric[OF q]])
  also have "\<dots> = l^r * (1 / (1 - (1/2)^r))" by (simp only: suminf_geometric[OF q])
  finally show ?thesis by simp
qed

lemma dyadic_G2_le_square: "0 < l \<Longrightarrow> dyadic_G 2 l \<le> 4/3 * l^2"
  using dyadic_G_le_geometric[of l 2] by (simp add: power2_eq_square)

lemma dyadic_G1_le_linear: "0 < l \<Longrightarrow> dyadic_G 1 l \<le> 2 * l"
  using dyadic_G_le_geometric[of l 1] by simp

lemma dyadic_G2_le_G1:
  assumes l: "0 < l"
  shows "dyadic_G 2 l \<le> l * dyadic_G 1 l"
proof -
  have s1: "summable (\<lambda>k. dterm 1 (l * (1/2)^k))" by (rule summable_G[OF l]) simp
  have s2: "summable (\<lambda>k. dterm 2 (l * (1/2)^k))" by (rule summable_G[OF l]) simp
  have "dyadic_G 2 l \<le> (\<Sum>k. l * dterm 1 (l * (1/2)^k))"
    unfolding dyadic_G_def
  proof (rule suminf_le[OF _ s2 summable_mult[OF s1]])
    fix k :: nat
    define u where "u = l * (1/2)^k"
    have u0: "0 \<le> u" unfolding u_def using l by simp
    have "u \<le> l * 1" unfolding u_def using l by (intro mult_left_mono) (simp_all add: power_le_one)
    hence ul: "u \<le> l" by simp
    have "dterm 2 u = u * (u * exp (- u))" by (simp add: dterm_def power2_eq_square)
    also have "\<dots> \<le> l * (u * exp (- u))" using ul u0 by (intro mult_right_mono) simp_all
    finally show "dterm 2 (l * (1/2)^k) \<le> l * dterm 1 (l * (1/2)^k)"
      by (simp add: dterm_def u_def)
  qed
  also have "\<dots> = l * dyadic_G 1 l" unfolding dyadic_G_def by (rule suminf_mult[OF s1])
  finally show ?thesis .
qed


subsection \<open>One register of the Poisson model together with its number of items\<close>

text \<open>
  The pair \<open>(N\<^sub>1, M\<^sub>1)\<close> of the paper: the number of items is Poisson with
  mean \<open>\<nu>\<close>, and the register is that of the model with one register and
  that many items. The second law is that of the register when one item is
  added; by the size-bias identity it is the law of \<open>M\<^sub>1\<close> weighted by
  \<open>N\<^sub>1 / \<nu>\<close>.
\<close>

definition pjoint :: "real \<Rightarrow> (nat \<times> nat) pmf" where
  "pjoint \<nu> = map_pmf (\<lambda>x. (fst x, snd x 0)) (poi_joint 1 \<nu>)"

definition preg1_pmf :: "real \<Rightarrow> nat pmf" where
  "preg1_pmf \<nu> = bind_pmf (poisson_pmf \<nu>) (\<lambda>k. map_pmf (\<lambda>v. v 0) (regs_pmf 1 (Suc k)))"

lemma map_fst_poi_joint: "map_pmf fst (poi_joint m a) = poisson_pmf a"
  by (simp add: poi_joint_def map_bind_pmf map_pmf_comp bind_return_pmf')

lemma map_fst_pjoint: "map_pmf fst (pjoint \<nu>) = poisson_pmf \<nu>"
  by (simp add: pjoint_def map_pmf_comp map_fst_poi_joint)

lemma map_snd_pjoint: "map_pmf snd (pjoint \<nu>) = preg_pmf \<nu>"
  by (simp add: pjoint_def preg_pmf_def poi_regs_eq map_pmf_comp)

lemma pjoint_fst:
  fixes f :: "nat \<Rightarrow> real"
  shows "integrable (measure_pmf (pjoint \<nu>)) (\<lambda>x. f (fst x))
       \<longleftrightarrow> integrable (measure_pmf (poisson_pmf \<nu>)) f"
    and "measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. f (fst x))
       = measure_pmf.expectation (poisson_pmf \<nu>) f"
proof -
  have "integrable (measure_pmf (map_pmf fst (pjoint \<nu>))) f
      \<longleftrightarrow> integrable (measure_pmf (pjoint \<nu>)) (\<lambda>x. f (fst x))"
    by (rule integrable_map_pmf_eq)
  thus "integrable (measure_pmf (pjoint \<nu>)) (\<lambda>x. f (fst x))
       \<longleftrightarrow> integrable (measure_pmf (poisson_pmf \<nu>)) f"
    by (simp only: map_fst_pjoint)
  have "measure_pmf.expectation (map_pmf fst (pjoint \<nu>)) f
      = measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. f (fst x))"
    by (rule integral_map_pmf)
  thus "measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. f (fst x))
       = measure_pmf.expectation (poisson_pmf \<nu>) f"
    by (simp only: map_fst_pjoint)
qed

lemma pjoint_snd:
  fixes f :: "nat \<Rightarrow> real"
  shows "integrable (measure_pmf (pjoint \<nu>)) (\<lambda>x. f (snd x))
       \<longleftrightarrow> integrable (measure_pmf (preg_pmf \<nu>)) f"
    and "measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. f (snd x))
       = measure_pmf.expectation (preg_pmf \<nu>) f"
proof -
  have "integrable (measure_pmf (map_pmf snd (pjoint \<nu>))) f
      \<longleftrightarrow> integrable (measure_pmf (pjoint \<nu>)) (\<lambda>x. f (snd x))"
    by (rule integrable_map_pmf_eq)
  thus "integrable (measure_pmf (pjoint \<nu>)) (\<lambda>x. f (snd x))
       \<longleftrightarrow> integrable (measure_pmf (preg_pmf \<nu>)) f"
    by (simp only: map_snd_pjoint)
  have "measure_pmf.expectation (map_pmf snd (pjoint \<nu>)) f
      = measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. f (snd x))"
    by (rule integral_map_pmf)
  thus "measure_pmf.expectation (pjoint \<nu>) (\<lambda>x. f (snd x))
       = measure_pmf.expectation (preg_pmf \<nu>) f"
    by (simp only: map_snd_pjoint)
qed

text \<open>A register without items is empty.\<close>

lemma regs_pmf_zero: "v \<in> set_pmf (regs_pmf 1 0) \<Longrightarrow> v 0 = 0"
  by (auto simp: regs_pmf_def regv_def)

lemma pjoint_support:
  assumes "x \<in> set_pmf (pjoint \<nu>)" "fst x = 0"
  shows "snd x = 0"
proof -
  from assms(1) obtain k v where kv: "v \<in> set_pmf (regs_pmf 1 k)" "x = (k, v 0)"
    by (auto simp: pjoint_def poi_joint_def)
  with assms(2) have "k = 0" by simp
  with kv show ?thesis by (simp add: regs_pmf_zero)
qed

text \<open>Tilting, for one register.\<close>

lemma pjoint_tilt:
  fixes g :: "nat \<Rightarrow> ennreal"
  assumes "0 < \<nu>" "0 < z"
  shows "(\<integral>\<^sup>+x. ennreal (z^(fst x)) * g (snd x) \<partial>measure_pmf (pjoint \<nu>))
       = ennreal (exp (\<nu> * (z - 1))) * (\<integral>\<^sup>+M. g M \<partial>measure_pmf (preg_pmf (\<nu> * z)))"
  unfolding pjoint_def preg_pmf_def
  using poi_joint_tilt[OF assms, where G = "\<lambda>v. g (v 0)" and m = 1] by simp

text \<open>
  The size-bias identity, for one register and a nonnegative function
  (Lemma 8 (c) of the paper; for a bounded function see the theory
  \<open>HLL_Ertl_Identities\<close>).
\<close>

lemma pjoint_size_bias:
  fixes g :: "nat \<Rightarrow> ennreal"
  assumes \<nu>: "0 < \<nu>"
  shows "(\<integral>\<^sup>+x. ennreal (real (fst x)) * g (snd x) \<partial>measure_pmf (pjoint \<nu>))
       = ennreal \<nu> * (\<integral>\<^sup>+M. g M \<partial>measure_pmf (preg1_pmf \<nu>))"
proof -
  define E where "E k = (\<integral>\<^sup>+v. g (v 0) \<partial>measure_pmf (regs_pmf 1 k))" for k
  have "(\<integral>\<^sup>+x. ennreal (real (fst x)) * g (snd x) \<partial>measure_pmf (pjoint \<nu>))
      = (\<integral>\<^sup>+k. ennreal (real k) * E k \<partial>measure_pmf (poisson_pmf \<nu>))"
    unfolding pjoint_def poi_joint_def E_def by (simp add: nn_integral_cmult)
  also have "\<dots> = ennreal \<nu> * (\<integral>\<^sup>+k. E (Suc k) \<partial>measure_pmf (poisson_pmf \<nu>))"
    by (rule poisson_shift_nn[OF \<nu>])
  also have "\<dots> = ennreal \<nu> * (\<integral>\<^sup>+M. g M \<partial>measure_pmf (preg1_pmf \<nu>))"
    unfolding preg1_pmf_def E_def by simp
  finally show ?thesis .
qed

text \<open>The distribution function and two moments of the size-biased register.\<close>

lemma preg1_cdf:
  assumes \<nu>: "0 < \<nu>"
  shows "measure_pmf.prob (preg1_pmf \<nu>) {..l} = (1 - (1/2)^l) * exp (- (\<nu> * (1/2)^l))"
proof -
  define q where "q = 1 - (1/2 :: real)^l"
  have q0: "0 \<le> q" unfolding q_def by (simp add: power_le_one)
  have vi: "(\<lambda>v::nat \<Rightarrow> nat. v 0) -` {..l} = {v. \<forall>j<1. v j \<le> (\<lambda>_. l) j}" by auto
  have r: "measure_pmf.prob (map_pmf (\<lambda>v. v 0) (regs_pmf 1 k)) {..l} = q^k" for k
    using regs_cdf[of 1 k "\<lambda>_. l"] by (simp add: q_def vi)
  have "measure_pmf.prob (preg1_pmf \<nu>) {..l}
      = measure_pmf.expectation (poisson_pmf \<nu>) (\<lambda>k. q^(Suc k))"
    unfolding preg1_pmf_def prob_bind_pmf by (simp only: r)
  also have "\<dots> = q * measure_pmf.expectation (poisson_pmf \<nu>) (\<lambda>k. q^k)" by simp
  also have "\<dots> = q * exp (- (\<nu> * (1 - q)))" by (simp only: poisson_pgf[OF \<nu> q0])
  finally show ?thesis by (simp add: q_def)
qed

lemma preg1_half:
  assumes \<nu>: "0 < \<nu>"
  shows "measure_pmf.expectation (preg1_pmf \<nu>) (\<lambda>M. (1/2)^M)
       = dyadic_G 1 \<nu> / (2 * \<nu>) - dyadic_G 2 \<nu> / (2 * \<nu>^2)"
proof -
  define P where "P k = measure_pmf.prob (preg1_pmf \<nu>) {..k}" for k :: nat
  have h0: "(0::real) < 1/2" and h1: "(1/2::real) < 1" by simp_all
  have e: "measure_pmf.expectation (preg1_pmf \<nu>) (\<lambda>M. (1/2)^M) = (1 - 1/2) * (\<Sum>k. (1/2)^k * P k)"
    unfolding P_def by (rule nat_pmf_power_expectation(2)[OF h0 h1])
  have Pk: "P k = (1 - (1/2)^k) * exp (- (\<nu> * (1/2)^k))" for k
    unfolding P_def by (rule preg1_cdf[OF \<nu>])
  have aux: "h * ((1 - h) * e) = (\<nu> * h)^1 * e / \<nu> - (\<nu> * h)^2 * e / \<nu>^2" for h e :: real
    using \<nu> by (simp add: field_simps power2_eq_square)
  have tm: "(1/2)^k * P k = dterm 1 (\<nu> * (1/2)^k) / \<nu> - dterm 2 (\<nu> * (1/2)^k) / \<nu>^2" for k
    unfolding Pk dterm_def by (rule aux)
  have s1: "summable (\<lambda>k. dterm 1 (\<nu> * (1/2)^k))" by (rule summable_G[OF \<nu>]) simp
  have s2: "summable (\<lambda>k. dterm 2 (\<nu> * (1/2)^k))" by (rule summable_G[OF \<nu>]) simp
  have "(\<Sum>k. (1/2)^k * P k)
      = (\<Sum>k. dterm 1 (\<nu> * (1/2)^k) / \<nu> - dterm 2 (\<nu> * (1/2)^k) / \<nu>^2)"
    by (simp only: tm)
  also have "\<dots> = (\<Sum>k. dterm 1 (\<nu> * (1/2)^k) / \<nu>) - (\<Sum>k. dterm 2 (\<nu> * (1/2)^k) / \<nu>^2)"
    by (rule suminf_diff[symmetric]) (intro summable_divide s1 s2)+
  also have "\<dots> = dyadic_G 1 \<nu> / \<nu> - dyadic_G 2 \<nu> / \<nu>^2"
    by (simp only: dyadic_G_def suminf_divide[OF s1] suminf_divide[OF s2])
  finally have "(\<Sum>k. (1/2)^k * P k) = dyadic_G 1 \<nu> / \<nu> - dyadic_G 2 \<nu> / \<nu>^2" .
  thus ?thesis unfolding e by (simp add: field_simps)
qed

lemma preg1_zero:
  assumes \<nu>: "0 < \<nu>"
  shows "measure_pmf.expectation (preg1_pmf \<nu>) (\<lambda>M. of_bool (M = 0)) = (0 :: real)"
proof -
  have "(\<lambda>M::nat. of_bool (M = 0) :: real) = (\<lambda>M. indicator {..0} M)"
    by (rule ext) (simp add: indicator_def)
  hence "measure_pmf.expectation (preg1_pmf \<nu>) (\<lambda>M. of_bool (M = 0))
      = measure_pmf.prob (preg1_pmf \<nu>) {..0}"
    by simp
  moreover have "measure_pmf.prob (preg1_pmf \<nu>) {..0} = 0"
    using preg1_cdf[OF \<nu>, of 0] by simp
  ultimately show ?thesis by (rule trans)
qed


subsection \<open>The constants with adjustment\<close>

text \<open>
  The variance constant \<open>\<beta>\<^sub>t\<^sup>2\<close> and the scale constant \<open>\<kappa>\<^sub>t\<close> of the paper for an
  adjustment fraction \<open>t\<close>; the fully adjusted constants are the case
  \<open>t = 1\<close>.
\<close>

definition beta_t2 :: "real \<Rightarrow> real \<Rightarrow> real" where
  "beta_t2 t l = beta_E2 l - t * (2 - t) * (dyadic_F 2 l)^2 / (l * (dyadic_F 1 l)^2)"

definition kappa_t :: "real \<Rightarrow> real \<Rightarrow> real" where
  "kappa_t t l = kappa_E l + t * (dyadic_F 2 l / dyadic_F 1 l) * (1 - 1 / l)"

lemma beta_t2_zero: "beta_t2 0 l = beta_E2 l" by (simp add: beta_t2_def)

lemma kappa_t_zero: "kappa_t 0 l = kappa_E l" by (simp add: kappa_t_def)

lemma window_exponent:
  fixes M T e b k :: real
  assumes "0 < M" "0 < T"
  shows "(M * T * e)^2 / (2 * (M * (b * T^2) + k * T / 3 * (M * T * e)))
       = M * e^2 / (2 * (b + k / 3 * e))"
proof -
  have c: "M * T^2 \<noteq> 0" using assms by simp
  have d: "2 * (M * (b * T^2) + k * T / 3 * (M * T * e)) = (M * T^2) * (2 * (b + k / 3 * e))"
    by (simp add: algebra_simps power2_eq_square)
  have n: "(M * T * e)^2 = (M * T^2) * (M * e^2)"
    by (simp add: power2_eq_square algebra_simps)
  show ?thesis unfolding d n by (rule mult_divide_mult_cancel_left[OF c])
qed


subsection \<open>The adjusted summand\<close>

context hll
begin

interpretation PW: one_summand "preg_pmf lam" ertl_W "1 + ertl_slope lam"
  by (rule ertl_W_summand)

text \<open>The coefficient \<open>\<theta>\<^sup>*\<close> of the full adjustment.\<close>

definition ertl_theta :: real where
  "ertl_theta = dyadic_F 2 lam / (2 * lam^2)"

lemma ertl_theta_nonneg: "0 \<le> ertl_theta"
proof -
  have "0 \<le> dyadic_F 2 lam"
    unfolding dyadic_F_def
    using dyadic_G_pos[OF lam_pos, of 2] dyadic_H_nonneg[OF lam_pos, of 2] by simp
  thus ?thesis unfolding ertl_theta_def using lam_pos by simp
qed

lemma ertl_theta_le: "ertl_theta \<le> 2/3 + ertl_slope lam"
proof -
  have l2: "0 < 2 * lam^2" using lam_pos by simp
  have "dyadic_G 2 lam / (2 * lam^2) \<le> (4/3 * lam^2) / (2 * lam^2)"
    using dyadic_G2_le_square[OF lam_pos] l2 by (intro divide_right_mono) simp_all
  also have "\<dots> = 2/3" using lam_pos by simp
  finally have g: "dyadic_G 2 lam / (2 * lam^2) \<le> 2/3" .
  have "dyadic_H 2 lam / (2 * lam^2) = ertl_slope lam * exp (- lam)" by (rule slope_exp[symmetric])
  also have "\<dots> \<le> ertl_slope lam * 1"
    using ertl_slope_nonneg[OF lam_pos] lam_pos by (intro mult_left_mono) simp_all
  finally have h: "dyadic_H 2 lam / (2 * lam^2) \<le> ertl_slope lam" by simp
  have "ertl_theta = dyadic_G 2 lam / (2 * lam^2) + dyadic_H 2 lam / (2 * lam^2)"
    unfolding ertl_theta_def dyadic_F_def by (simp add: add_divide_distrib)
  thus ?thesis using g h by linarith
qed

text \<open>The mean of \<open>W\<close> for the size-biased register.\<close>

lemma preg1_W:
  "measure_pmf.expectation (preg1_pmf lam) ertl_W
     = dyadic_G 1 lam / (2 * lam) - dyadic_G 2 lam / (2 * lam^2)"
proof -
  let ?q = "preg1_pmf lam"
  have i1: "integrable (measure_pmf ?q) (\<lambda>M. (1/2 :: real)^M)"
    by (rule measure_pmf.integrable_const_bound[where B = 1]) (simp_all add: power_le_one)
  have i2: "integrable (measure_pmf ?q) (\<lambda>M. ertl_slope lam * of_bool (M = 0))"
    by (rule measure_pmf.integrable_const_bound[where B = "ertl_slope lam"])
       (use ertl_slope_nonneg[OF lam_pos] in auto)
  have "measure_pmf.expectation ?q ertl_W
      = measure_pmf.expectation ?q (\<lambda>M. (1/2)^M + ertl_slope lam * of_bool (M = 0))"
    unfolding ertl_W_def ..
  also have "\<dots> = measure_pmf.expectation ?q (\<lambda>M. (1/2)^M)
      + measure_pmf.expectation ?q (\<lambda>M. ertl_slope lam * of_bool (M = 0))"
    by (rule Bochner_Integration.integral_add[OF i1 i2])
  also have "measure_pmf.expectation ?q (\<lambda>M. ertl_slope lam * of_bool (M = 0)) = 0"
    by (simp add: preg1_zero[OF lam_pos])
  finally show ?thesis by (simp add: preg1_half[OF lam_pos])
qed

lemma preg1_W_eq: "measure_pmf.expectation (preg1_pmf lam) ertl_W = PW.mu - ertl_theta"
  unfolding preg1_W PW_mu ertl_theta_def dyadic_F_def
  by (simp add: add_divide_distrib)

text \<open>
  The summand \<open>W(M\<^sub>1) + \<theta> (N\<^sub>1 - 1)\<close>: the adjusted summand \<open>U(\<theta>)\<close> of the
  paper minus its lower bound. Its mean and variance are Lemma 9 (a), (b).
\<close>

definition adj_Y :: "real \<Rightarrow> nat \<times> nat \<Rightarrow> real" where
  "adj_Y \<theta> x = ertl_W (snd x) + \<theta> * (real (fst x) - 1)"

definition adj_mu :: "real \<Rightarrow> real" where
  "adj_mu \<theta> = PW.mu + \<theta> * (lam - 1)"

definition adj_var :: "real \<Rightarrow> real" where
  "adj_var \<theta> = PW.var - 2 * \<theta> * lam * ertl_theta + \<theta>^2 * lam"

lemma pj_NW:
  shows "integrable (measure_pmf (pjoint lam)) (\<lambda>x. real (fst x) * ertl_W (snd x))"
    and "measure_pmf.expectation (pjoint lam) (\<lambda>x. real (fst x) * ertl_W (snd x))
       = lam * (PW.mu - ertl_theta)"
proof -
  let ?q = "preg1_pmf lam" and ?pj = "pjoint lam"
  define c where "c = measure_pmf.expectation ?q ertl_W"
  have W0: "0 \<le> ertl_W k" for k by (rule less_imp_le[OF ertl_W_pos])
  have iW: "integrable (measure_pmf ?q) ertl_W"
  proof (rule measure_pmf.integrable_const_bound[where B = "1 + ertl_slope lam"])
    show "AE M in measure_pmf ?q. norm (ertl_W M) \<le> 1 + ertl_slope lam"
      using W0 ertl_W_le by (intro AE_I2) simp
  qed simp
  have c0: "0 \<le> c" unfolding c_def by (rule integral_nonneg_AE) (simp add: W0)
  have nnW: "(\<integral>\<^sup>+M. ennreal (ertl_W M) \<partial>measure_pmf ?q) = ennreal c"
    unfolding c_def by (rule nn_integral_eq_integral[OF iW]) (simp add: W0)
  have "(\<integral>\<^sup>+x. ennreal (real (fst x) * ertl_W (snd x)) \<partial>measure_pmf ?pj)
      = (\<integral>\<^sup>+x. ennreal (real (fst x)) * ennreal (ertl_W (snd x)) \<partial>measure_pmf ?pj)"
    by (intro nn_integral_cong) (simp add: ennreal_mult W0)
  also have "\<dots> = ennreal lam * (\<integral>\<^sup>+M. ennreal (ertl_W M) \<partial>measure_pmf ?q)"
    by (rule pjoint_size_bias[OF lam_pos])
  also have "\<dots> = ennreal lam * ennreal c" by (simp only: nnW)
  also have "\<dots> = ennreal (lam * c)"
    by (rule ennreal_mult[symmetric]) (use lam_pos c0 in simp_all)
  finally have e: "(\<integral>\<^sup>+x. ennreal (real (fst x) * ertl_W (snd x)) \<partial>measure_pmf ?pj)
      = ennreal (lam * c)" .
  have nn: "0 \<le> real (fst x) * ertl_W (snd x)" for x :: "nat \<times> nat" using W0 by simp
  have lc: "0 \<le> lam * c" using lam_pos c0 by simp
  have ceq: "c = PW.mu - ertl_theta" unfolding c_def by (rule preg1_W_eq)
  show "integrable (measure_pmf ?pj) (\<lambda>x. real (fst x) * ertl_W (snd x))"
    by (rule nn_integral_to_expectation(1)[OF nn lc e])
  show "measure_pmf.expectation ?pj (\<lambda>x. real (fst x) * ertl_W (snd x)) = lam * (PW.mu - ertl_theta)"
    unfolding ceq[symmetric] by (rule nn_integral_to_expectation(2)[OF nn lc e])
qed

lemma adj_moments:
  shows "integrable (measure_pmf (pjoint lam)) (adj_Y \<theta>)"
    and "measure_pmf.expectation (pjoint lam) (adj_Y \<theta>) = adj_mu \<theta>"
    and "integrable (measure_pmf (pjoint lam)) (\<lambda>x. (adj_Y \<theta> x - adj_mu \<theta>)^2)"
    and "measure_pmf.expectation (pjoint lam) (\<lambda>x. (adj_Y \<theta> x - adj_mu \<theta>)^2) = adj_var \<theta>"
proof -
  let ?pj = "pjoint lam"
  define N where "N x = real (fst x)" for x :: "nat \<times> nat"
  define W where "W x = ertl_W (snd x)" for x :: "nat \<times> nat"
  define a where "a = PW.mu"
  define c where "c = a + \<theta> * lam"
  have iN: "integrable (measure_pmf ?pj) N"
    unfolding N_def pjoint_fst(1) by (rule poisson_moment1(1)[OF lam_pos])
  have eN: "measure_pmf.expectation ?pj N = lam"
    unfolding N_def pjoint_fst(2) by (rule poisson_moment1(2)[OF lam_pos])
  have iN2: "integrable (measure_pmf ?pj) (\<lambda>x. (N x)^2)"
    unfolding N_def pjoint_fst(1)[of lam "\<lambda>k. (real k)^2"] by (rule poisson_moment2(1)[OF lam_pos])
  have eN2: "measure_pmf.expectation ?pj (\<lambda>x. (N x)^2) = lam^2 + lam"
    unfolding N_def pjoint_fst(2)[of lam "\<lambda>k. (real k)^2"] by (rule poisson_moment2(2)[OF lam_pos])
  have iW: "integrable (measure_pmf ?pj) W"
    unfolding W_def pjoint_snd(1) by (rule PW.integrable_Y)
  have eW: "measure_pmf.expectation ?pj W = a"
    unfolding W_def pjoint_snd(2) a_def PW.mu_def ..
  have iW2': "integrable (measure_pmf (preg_pmf lam)) (\<lambda>M. (ertl_W M)^2)"
    using PW.integrable_poly[of 0 2] by simp
  have iW2: "integrable (measure_pmf ?pj) (\<lambda>x. (W x)^2)"
    unfolding W_def pjoint_snd(1)[of lam "\<lambda>M. (ertl_W M)^2"] by (rule iW2')
  have eW2: "measure_pmf.expectation ?pj (\<lambda>x. (W x)^2) = PW.var + a^2"
    unfolding W_def pjoint_snd(2)[of lam "\<lambda>M. (ertl_W M)^2"] a_def using PW.var_eq by simp
  have iNW: "integrable (measure_pmf ?pj) (\<lambda>x. N x * W x)"
    unfolding N_def W_def by (rule pj_NW(1))
  have eNW: "measure_pmf.expectation ?pj (\<lambda>x. N x * W x) = lam * (a - ertl_theta)"
    unfolding N_def W_def a_def by (rule pj_NW(2))
  have Y_eq: "adj_Y \<theta> = (\<lambda>x. W x + \<theta> * N x - \<theta>)"
    by (rule ext) (simp add: adj_Y_def N_def W_def algebra_simps)
  show "integrable (measure_pmf ?pj) (adj_Y \<theta>)"
    unfolding Y_eq
    by (intro Bochner_Integration.integrable_add Bochner_Integration.integrable_diff
          integrable_mult_right iN iW) simp
  have "measure_pmf.expectation ?pj (adj_Y \<theta>)
      = measure_pmf.expectation ?pj W + \<theta> * measure_pmf.expectation ?pj N - \<theta>"
    unfolding Y_eq using iN iW by simp
  thus "measure_pmf.expectation ?pj (adj_Y \<theta>) = adj_mu \<theta>"
    unfolding eN eW adj_mu_def a_def by (simp add: algebra_simps)
  have sq_eq: "(\<lambda>x. (adj_Y \<theta> x - adj_mu \<theta>)^2)
      = (\<lambda>x. (W x)^2 + \<theta>^2 * (N x)^2 + 2 * \<theta> * (N x * W x) - 2 * c * W x
              - 2 * \<theta> * c * N x + c^2)"
    by (rule ext)
       (simp add: adj_Y_def adj_mu_def N_def W_def c_def a_def power2_eq_square algebra_simps)
  show "integrable (measure_pmf ?pj) (\<lambda>x. (adj_Y \<theta> x - adj_mu \<theta>)^2)"
    unfolding sq_eq
    by (intro Bochner_Integration.integrable_add Bochner_Integration.integrable_diff
          integrable_mult_right iN iW iN2 iW2 iNW) simp
  have "measure_pmf.expectation ?pj (\<lambda>x. (adj_Y \<theta> x - adj_mu \<theta>)^2)
      = measure_pmf.expectation ?pj (\<lambda>x. (W x)^2)
        + \<theta>^2 * measure_pmf.expectation ?pj (\<lambda>x. (N x)^2)
        + 2 * \<theta> * measure_pmf.expectation ?pj (\<lambda>x. N x * W x)
        - 2 * c * measure_pmf.expectation ?pj W
        - 2 * \<theta> * c * measure_pmf.expectation ?pj N + c^2"
    unfolding sq_eq using iN iW iN2 iW2 iNW by simp
  also have "\<dots> = (PW.var + a^2) + \<theta>^2 * (lam^2 + lam) + 2 * \<theta> * (lam * (a - ertl_theta))
        - 2 * c * a - 2 * \<theta> * c * lam + c^2"
    by (simp only: eN eW eN2 eW2 eNW)
  also have "\<dots> = adj_var \<theta>"
    unfolding adj_var_def c_def by (simp add: power2_eq_square algebra_simps)
  finally show "measure_pmf.expectation ?pj (\<lambda>x. (adj_Y \<theta> x - adj_mu \<theta>)^2) = adj_var \<theta>" .
qed

text \<open>The lower bound of Lemma 9 (c): the summand is nonnegative.\<close>

lemma adj_Y_nonneg:
  assumes "0 \<le> \<theta>" "\<theta> \<le> ertl_theta" "x \<in> set_pmf (pjoint lam)"
  shows "0 \<le> adj_Y \<theta> x"
proof (cases "fst x = 0")
  case True
  have "snd x = 0" by (rule pjoint_support[OF assms(3) True])
  hence "adj_Y \<theta> x = 1 + ertl_slope lam - \<theta>" using True by (simp add: adj_Y_def ertl_W_def)
  moreover have "\<theta> \<le> 2/3 + ertl_slope lam" using assms(2) ertl_theta_le by simp
  ultimately show ?thesis by simp
next
  case False
  hence "1 \<le> real (fst x)" by simp
  hence "0 \<le> \<theta> * (real (fst x) - 1)" using assms(1) by simp
  moreover have "0 < ertl_W (snd x)" by (rule ertl_W_pos)
  ultimately show ?thesis unfolding adj_Y_def by linarith
qed

text \<open>The mean is positive (Lemma 9 (c)).\<close>

lemma adj_mu_pos:
  assumes "0 \<le> \<theta>" "\<theta> \<le> ertl_theta"
  shows "0 < adj_mu \<theta>"
proof (cases "1 \<le> lam")
  case True
  hence "0 \<le> \<theta> * (lam - 1)" using assms(1) by simp
  thus ?thesis unfolding adj_mu_def using PW_mu_pos by linarith
next
  case False
  hence l1: "lam < 1" by simp
  define G1 where "G1 = dyadic_G 1 lam"
  define G2 where "G2 = dyadic_G 2 lam"
  define H2 where "H2 = dyadic_H 2 lam"
  have G2_pos: "0 < G2" unfolding G2_def by (rule dyadic_G_pos[OF lam_pos]) simp
  have H2_0: "0 \<le> H2" unfolding H2_def by (rule dyadic_H_nonneg[OF lam_pos])
  have G21: "G2 \<le> lam * G1" unfolding G1_def G2_def by (rule dyadic_G2_le_G1[OF lam_pos])
  have "\<theta> * (1 - lam) \<le> ertl_theta * (1 - lam)" using assms(2) l1 by (intro mult_right_mono) simp_all
  hence ge: "PW.mu - ertl_theta * (1 - lam) \<le> adj_mu \<theta>"
    unfolding adj_mu_def by (simp add: algebra_simps)
  have eq: "PW.mu - ertl_theta * (1 - lam) = (lam * G1 - G2 + lam * (G2 + H2)) / (2 * lam^2)"
    unfolding PW_mu ertl_theta_def dyadic_F_def G1_def[symmetric] G2_def[symmetric] H2_def[symmetric]
    using lam_pos by (simp add: field_simps power2_eq_square)
  have "0 < lam * (G2 + H2)" using lam_pos G2_pos H2_0 by (intro mult_pos_pos) simp_all
  hence "0 < lam * G1 - G2 + lam * (G2 + H2)" using G21 by linarith
  hence "0 < (lam * G1 - G2 + lam * (G2 + H2)) / (2 * lam^2)" using lam_pos by simp
  thus ?thesis using ge unfolding eq by linarith
qed

lemma adj_var_nonneg: "0 \<le> adj_var \<theta>"
  unfolding adj_moments(4)[symmetric] by (rule integral_nonneg_AE) simp

text \<open>The constants in the form of the paper, for \<open>\<theta> = t \<theta>\<^sup>*\<close>.\<close>

lemma adj_mu_kappa: "adj_mu (t * ertl_theta) = kappa_t t lam * ertl_T"
proof -
  define F1 where "F1 = dyadic_F 1 lam"
  define F2 where "F2 = dyadic_F 2 lam"
  have F1: "F1 \<noteq> 0" unfolding F1_def using dyadic_F1_pos[OF lam_pos] by simp
  have l0: "lam \<noteq> 0" using lam_pos by simp
  have "t * (F2 / (2 * lam^2)) * (lam - 1) = t * (F2 / F1) * (1 - 1 / lam) * (F1 / (2 * lam))"
    using F1 l0 by (simp add: field_simps power2_eq_square)
  thus ?thesis
    unfolding adj_mu_def kappa_t_def PW_mu_kappa ertl_theta_def ertl_T_def F1_def F2_def
    by (simp add: algebra_simps)
qed

lemma adj_var_beta: "adj_var (t * ertl_theta) = beta_t2 t lam * ertl_T^2"
proof -
  define F1 where "F1 = dyadic_F 1 lam"
  define F2 where "F2 = dyadic_F 2 lam"
  define th where "th = F2 / (2 * lam^2)"
  have F1: "F1 \<noteq> 0" unfolding F1_def using dyadic_F1_pos[OF lam_pos] by simp
  have l0: "lam \<noteq> 0" using lam_pos by simp
  have a: "- 2 * (t * th) * lam * th + (t * th)^2 * lam = - (t * (2 - t)) * (lam * th^2)"
    by (simp add: power2_eq_square algebra_simps)
  have b: "lam * th^2 = F2^2 / (lam * F1^2) * (F1 / (2 * lam))^2"
    unfolding th_def using F1 l0 by (simp add: field_simps power2_eq_square)
  have "adj_var (t * th) = beta_E2 lam * (F1 / (2 * lam))^2 - (t * (2 - t)) * (lam * th^2)"
    unfolding adj_var_def PW_var ertl_T_def ertl_theta_def F1_def[symmetric] F2_def[symmetric]
      th_def[symmetric]
    using a by simp
  also have "\<dots> = (beta_E2 lam - t * (2 - t) * F2^2 / (lam * F1^2)) * (F1 / (2 * lam))^2"
    unfolding b by (simp add: algebra_simps)
  finally show ?thesis
    unfolding beta_t2_def ertl_T_def th_def ertl_theta_def F1_def F2_def .
qed


lemma beta_t2_nonneg: "0 \<le> beta_t2 t lam"
proof -
  have "0 \<le> beta_t2 t lam * ertl_T^2" using adj_var_nonneg[of "t * ertl_theta"] by (simp only: adj_var_beta)
  thus ?thesis using ertl_T_pos by (simp add: zero_le_mult_iff)
qed

lemma kappa_t_pos:
  assumes "0 \<le> t" "t \<le> 1"
  shows "0 < kappa_t t lam"
proof -
  have a: "0 \<le> t * ertl_theta" using assms(1) ertl_theta_nonneg by simp
  have "t * ertl_theta \<le> 1 * ertl_theta" using assms(2) ertl_theta_nonneg by (intro mult_right_mono)
  hence b: "t * ertl_theta \<le> ertl_theta" by simp
  have "0 < kappa_t t lam * ertl_T" using adj_mu_pos[OF a b] by (simp only: adj_mu_kappa)
  thus ?thesis using ertl_T_pos by (simp add: zero_less_mult_iff)
qed


subsection \<open>The moment generating function of the adjusted sum\<close>

text \<open>
  The sum of the adjusted summands over the registers, centred. It
  depends on the numbers of items of the registers only through their
  total, the first component of the Poisson model.
\<close>

definition adj_S :: "real \<Rightarrow> nat \<times> (nat \<Rightarrow> nat) \<Rightarrow> real" where
  "adj_S \<theta> x = (\<Sum>j<m. ertl_W (snd x j)) + \<theta> * (real (fst x) - real m) - real m * adj_mu \<theta>"

lemma adj_mgf:
  assumes \<theta>: "0 \<le> \<theta>" "\<theta> \<le> ertl_theta" and s: "0 \<le> s"
  shows "integrable (measure_pmf (poi_joint m (real n))) (\<lambda>x. exp (- s * adj_S \<theta> x))"
    and "measure_pmf.expectation (poi_joint m (real n)) (\<lambda>x. exp (- s * adj_S \<theta> x))
       = (measure_pmf.expectation (pjoint lam) (\<lambda>y. exp (- s * (adj_Y \<theta> y - adj_mu \<theta>))))^m"
proof -
  let ?pj = "pjoint lam" and ?P = "poi_joint m (real n)"
  define z where "z = exp (- (s * \<theta>))"
  define c1 where "c1 = exp (s * adj_mu \<theta> + s * \<theta>)"
  define e1 where "e1 = exp (lam * (z - 1))"
  define f where "f M = ennreal (exp (- (s * ertl_W M)))" for M :: nat
  define I where "I = (\<integral>\<^sup>+M. f M \<partial>measure_pmf (preg_pmf (lam * z)))"
  have z0: "0 < z" by (simp add: z_def)
  have c10: "0 \<le> c1" by (simp add: c1_def)
  have e10: "0 \<le> e1" by (simp add: e1_def)
  have zk: "z^k = exp (- (s * \<theta> * real k))" for k
  proof -
    have "z^k = exp (real k * (- (s * \<theta>)))" unfolding z_def by (rule exp_of_nat_mult[symmetric])
    thus ?thesis by (simp add: mult.commute)
  qed
  have rn: "0 < real n" using n_pos by simp
  have ml: "real m * lam = real n" using m_pos by (simp add: lam_def)
  \<comment> \<open>one register\<close>
  have one: "(\<integral>\<^sup>+y. ennreal (exp (- s * (adj_Y \<theta> y - adj_mu \<theta>))) \<partial>measure_pmf ?pj)
      = ennreal c1 * ennreal e1 * I"
  proof -
    have pt: "ennreal (exp (- s * (adj_Y \<theta> y - adj_mu \<theta>)))
        = ennreal c1 * (ennreal (z^(fst y)) * f (snd y))" for y :: "nat \<times> nat"
    proof -
      define E where "E = exp (- (s * ertl_W (snd y)))"
      have zk0: "0 \<le> z^(fst y)" using z0 by simp
      have E0: "0 \<le> E" by (simp add: E_def)
      have "- s * (adj_Y \<theta> y - adj_mu \<theta>)
          = (s * adj_mu \<theta> + s * \<theta>) + (- (s * \<theta> * real (fst y)) + - (s * ertl_W (snd y)))"
        by (simp add: adj_Y_def algebra_simps)
      hence "exp (- s * (adj_Y \<theta> y - adj_mu \<theta>)) = c1 * (z^(fst y) * E)"
        by (simp only: exp_add c1_def zk E_def)
      hence "ennreal (exp (- s * (adj_Y \<theta> y - adj_mu \<theta>))) = ennreal (c1 * (z^(fst y) * E))"
        by simp
      also have "\<dots> = ennreal c1 * ennreal (z^(fst y) * E)"
        by (rule ennreal_mult[OF c10]) (use zk0 E0 in simp)
      also have "ennreal (z^(fst y) * E) = ennreal (z^(fst y)) * ennreal E"
        by (rule ennreal_mult[OF zk0 E0])
      finally show ?thesis by (simp only: f_def E_def)
    qed
    have "(\<integral>\<^sup>+y. ennreal (exp (- s * (adj_Y \<theta> y - adj_mu \<theta>))) \<partial>measure_pmf ?pj)
        = (\<integral>\<^sup>+y. ennreal c1 * (ennreal (z^(fst y)) * f (snd y)) \<partial>measure_pmf ?pj)"
      by (simp only: pt)
    also have "\<dots> = ennreal c1 * (\<integral>\<^sup>+y. ennreal (z^(fst y)) * f (snd y) \<partial>measure_pmf ?pj)"
      by (rule nn_integral_cmult) simp
    also have "\<dots> = ennreal c1 * (ennreal e1 * I)"
      unfolding e1_def I_def by (simp only: pjoint_tilt[OF lam_pos z0])
    finally show ?thesis by (simp only: mult.assoc)
  qed
  \<comment> \<open>all registers\<close>
  have all: "(\<integral>\<^sup>+x. ennreal (exp (- s * adj_S \<theta> x)) \<partial>measure_pmf ?P)
      = (ennreal c1 * ennreal e1 * I)^m"
  proof -
    define G where "G v = (\<Prod>j<m. f (v j))" for v :: "nat \<Rightarrow> nat"
    have pt: "ennreal (exp (- s * adj_S \<theta> x)) = ennreal (c1^m) * (ennreal (z^(fst x)) * G (snd x))"
      for x :: "nat \<times> (nat \<Rightarrow> nat)"
    proof -
      define E where "E = (\<Prod>j<m. exp (- (s * ertl_W (snd x j))))"
      have zk0: "0 \<le> z^(fst x)" using z0 by simp
      have E0: "0 \<le> E" unfolding E_def by (intro prod_nonneg) simp
      have cm0: "0 \<le> c1^m" using c10 by simp
      have "- s * adj_S \<theta> x
          = real m * (s * adj_mu \<theta> + s * \<theta>)
            + (- (s * \<theta> * real (fst x)) + (\<Sum>j<m. - (s * ertl_W (snd x j))))"
        by (simp add: adj_S_def algebra_simps sum_negf sum_distrib_left)
      hence "exp (- s * adj_S \<theta> x) = c1^m * (z^(fst x) * E)"
        by (simp only: exp_add exp_sum[OF finite_lessThan] c1_def zk E_def exp_of_nat_mult)
      hence "ennreal (exp (- s * adj_S \<theta> x)) = ennreal (c1^m * (z^(fst x) * E))" by simp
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
    have "(\<integral>\<^sup>+x. ennreal (exp (- s * adj_S \<theta> x)) \<partial>measure_pmf ?P)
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
    finally show ?thesis .
  qed
  define \<Phi> where "\<Phi> = measure_pmf.expectation ?pj (\<lambda>y. exp (- s * (adj_Y \<theta> y - adj_mu \<theta>)))"
  have int\<Phi>: "integrable (measure_pmf ?pj) (\<lambda>y. exp (- s * (adj_Y \<theta> y - adj_mu \<theta>)))"
  proof (rule measure_pmf.integrable_const_bound[where B = "exp (s * adj_mu \<theta>)"])
    show "AE y in measure_pmf ?pj. norm (exp (- s * (adj_Y \<theta> y - adj_mu \<theta>))) \<le> exp (s * adj_mu \<theta>)"
    proof (subst AE_measure_pmf_iff, intro ballI)
      fix y assume y: "y \<in> set_pmf ?pj"
      have "0 \<le> s * adj_Y \<theta> y" using adj_Y_nonneg[OF \<theta> y] s by simp
      hence "- s * (adj_Y \<theta> y - adj_mu \<theta>) \<le> s * adj_mu \<theta>" by (simp add: algebra_simps)
      thus "norm (exp (- s * (adj_Y \<theta> y - adj_mu \<theta>))) \<le> exp (s * adj_mu \<theta>)" by simp
    qed
  qed simp
  have \<Phi>0: "0 \<le> \<Phi>" unfolding \<Phi>_def by (rule integral_nonneg_AE) simp
  have "(\<integral>\<^sup>+y. ennreal (exp (- s * (adj_Y \<theta> y - adj_mu \<theta>))) \<partial>measure_pmf ?pj) = ennreal \<Phi>"
    unfolding \<Phi>_def by (rule nn_integral_eq_integral[OF int\<Phi>]) simp
  hence "ennreal c1 * ennreal e1 * I = ennreal \<Phi>" using one by simp
  hence e: "(\<integral>\<^sup>+x. ennreal (exp (- s * adj_S \<theta> x)) \<partial>measure_pmf ?P) = ennreal (\<Phi>^m)"
    using all by (simp add: ennreal_power[OF \<Phi>0])
  have nn: "0 \<le> exp (- s * adj_S \<theta> x)" for x by simp
  have pm: "0 \<le> \<Phi>^m" using \<Phi>0 by simp
  show "integrable (measure_pmf ?P) (\<lambda>x. exp (- s * adj_S \<theta> x))"
    by (rule nn_integral_to_expectation(1)[OF nn pm e])
  show "measure_pmf.expectation ?P (\<lambda>x. exp (- s * adj_S \<theta> x))
       = (measure_pmf.expectation ?pj (\<lambda>y. exp (- s * (adj_Y \<theta> y - adj_mu \<theta>))))^m"
    unfolding \<Phi>_def[symmetric] by (rule nn_integral_to_expectation(2)[OF nn pm e])
qed

text \<open>Bernstein's bound for the lower tail of the adjusted sum in the Poisson model.\<close>

lemma adj_lower_tail:
  assumes \<theta>: "0 \<le> \<theta>" "\<theta> \<le> ertl_theta" and x: "0 < x"
  shows "measure_pmf.prob (poi_joint m (real n)) {z. adj_S \<theta> z \<le> - x}
       \<le> exp (- (x^2) / (2 * (real m * adj_var \<theta> + adj_mu \<theta> / 3 * x)))"
proof -
  let ?P = "poi_joint m (real n)" and ?pj = "pjoint lam"
  have mu_pos: "0 < adj_mu \<theta>" by (rule adj_mu_pos[OF \<theta>])
  have V: "0 \<le> real m * adj_var \<theta>" using adj_var_nonneg by simp
  have c3: "0 < adj_mu \<theta> / 3" using mu_pos by simp
  have "measure_pmf.prob ?P {z. x \<le> - adj_S \<theta> z}
      \<le> exp (- (x^2) / (2 * (real m * adj_var \<theta> + adj_mu \<theta> / 3 * x)))"
  proof (rule bernstein_from_mgf0[OF V c3 x])
    fix s :: real
    assume s0: "0 \<le> s"
    have fe: "(\<lambda>z. exp (s * - adj_S \<theta> z)) = (\<lambda>z. exp (- s * adj_S \<theta> z))" by simp
    show "integrable (measure_pmf ?P) (\<lambda>z. exp (s * - adj_S \<theta> z))"
      unfolding fe by (rule adj_mgf(1)[OF \<theta> s0])
    assume s1: "s < 1 / (adj_mu \<theta> / 3)"
    hence s3: "s * adj_mu \<theta> < 3" using mu_pos by (simp add: field_simps)
    note M = adj_moments[of \<theta>]
    have "measure_pmf.expectation ?pj (\<lambda>y. exp (- s * (adj_Y \<theta> y - adj_mu \<theta>)))
        \<le> exp (adj_var \<theta> * s^2 / (2 * (1 - (adj_mu \<theta> / 3) * s)))"
      by (rule mgf_left_general(2)[OF adj_Y_nonneg[OF \<theta>] M(1) M(3) M(2) mu_pos M(4) s0 s3])
    moreover have "0 \<le> measure_pmf.expectation ?pj (\<lambda>y. exp (- s * (adj_Y \<theta> y - adj_mu \<theta>)))"
      by (intro integral_nonneg_AE) simp
    ultimately have "(measure_pmf.expectation ?pj (\<lambda>y. exp (- s * (adj_Y \<theta> y - adj_mu \<theta>))))^m
        \<le> (exp (adj_var \<theta> * s^2 / (2 * (1 - (adj_mu \<theta> / 3) * s))))^m"
      by (intro power_mono)
    also have "\<dots> = exp (real m * adj_var \<theta> * s^2 / (2 * (1 - adj_mu \<theta> / 3 * s)))"
      by (simp add: exp_of_nat_mult[symmetric] mult.assoc)
    finally show "measure_pmf.expectation ?P (\<lambda>z. exp (s * - adj_S \<theta> z))
        \<le> exp (real m * adj_var \<theta> * s^2 / (2 * (1 - adj_mu \<theta> / 3 * s)))"
      unfolding fe adj_mgf(2)[OF \<theta> s0] .
  qed
  moreover have "{z. adj_S \<theta> z \<le> - x} = {z. x \<le> - adj_S \<theta> z}" by auto
  ultimately show ?thesis by simp
qed


subsection \<open>Theorem 4\<close>

text \<open>
  Theorem 4 of the paper for an adjustment fraction \<open>t \<in> [0, 1]\<close> and a
  finite window \<open>[n, n + w]\<close>, for every \<open>n, m \<ge> 1\<close> and \<open>\<epsilon> > 0\<close>. The
  probability of the window under the Poisson law with mean \<open>n\<close> is the
  quantity \<open>\<pi>\<^sup>+\<close> of the paper.
\<close>

theorem ertl_upper_tail_window:
  fixes \<epsilon> t ew :: real and w :: nat
  assumes eps: "0 < \<epsilon>" and t: "0 \<le> t" "t \<le> 1"
    and ew_def: "ew = \<epsilon> / (1 + \<epsilon>) - t * (dyadic_F 2 lam / dyadic_F 1 lam) * (real w / real n)"
    and ew: "0 < ew"
  shows "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>}
       \<le> exp (- (real m * ew^2 / (2 * (beta_t2 t lam + kappa_t t lam / 3 * ew))))
         / measure_pmf.prob (poisson_pmf (real n)) {n..n + w}"
proof -
  define \<theta> where "\<theta> = t * ertl_theta"
  define x0 where "x0 = real m * ertl_T * \<epsilon> / (1 + \<epsilon>)"
  define x where "x = x0 - \<theta> * real w"
  define B where "B = {z :: nat \<times> (nat \<Rightarrow> nat). adj_S \<theta> z \<le> - x}"
  define \<pi> where "\<pi> = measure_pmf.prob (poisson_pmf (real n)) {n..n + w}"
  let ?ev = "{\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>}"
  have mpos: "0 < real m" using m_pos by simp
  have rn: "0 < real n" using n_pos by simp
  have ml: "real m * lam = real n" using m_pos by (simp add: lam_def)
  have \<theta>0: "0 \<le> \<theta>" unfolding \<theta>_def using t(1) ertl_theta_nonneg by simp
  have \<theta>1: "\<theta> \<le> ertl_theta"
  proof -
    have "t * ertl_theta \<le> 1 * ertl_theta" using t(2) ertl_theta_nonneg by (intro mult_right_mono)
    thus ?thesis by (simp add: \<theta>_def)
  qed
  have AB: "(k, v) \<in> B" if k: "k \<in> {n..n + w}" and v: "v \<in> over_set x0" for k v
  proof -
    have k1: "0 \<le> real k - real n" and k2: "real k - real n \<le> real w" using k by auto
    have "adj_S \<theta> (k, v)
        = ((\<Sum>j<m. ertl_W (v j)) - real m * PW.mu) + \<theta> * (real k - real m * lam)"
      by (simp add: adj_S_def adj_mu_def algebra_simps)
    also have "\<dots> = ((\<Sum>j<m. ertl_W (v j)) - real m * PW.mu) + \<theta> * (real k - real n)"
      by (simp only: ml)
    also have "\<dots> \<le> - x0 + \<theta> * real w"
      using v k2 \<theta>0 by (intro add_mono mult_left_mono) (simp_all add: over_set_def)
    finally show ?thesis by (simp add: B_def x_def)
  qed
  have tr: "measure_pmf.prob (regs_pmf m n) (over_set x0) * \<pi>
      \<le> measure_pmf.prob (poi_joint m (real n)) B"
    unfolding \<pi>_def by (rule transfer_window_up[OF over_set_up]) (auto intro: AB)
  have x_eq: "x = real m * ertl_T * ew"
  proof -
    define F1 where "F1 = dyadic_F 1 lam"
    define F2 where "F2 = dyadic_F 2 lam"
    have F1: "F1 \<noteq> 0" unfolding F1_def using dyadic_F1_pos[OF lam_pos] by simp
    have l0: "lam \<noteq> 0" using lam_pos by simp
    have m0: "real m \<noteq> 0" using m_pos by simp
    have aux: "t * (F2 / (2 * lam^2)) * W = M * (F1 / (2 * lam)) * (t * (F2 / F1) * (W / (M * lam)))"
      if "F1 \<noteq> 0" "lam \<noteq> 0" "M \<noteq> 0" for W M :: real
      using that by (simp add: field_simps power2_eq_square)
    have "\<theta> * real w = real m * ertl_T * (t * (F2 / F1) * (real w / real n))"
      unfolding \<theta>_def ertl_theta_def ertl_T_def F1_def[symmetric] F2_def[symmetric] ml[symmetric]
      by (rule aux[OF F1 l0 m0])
    thus ?thesis
      unfolding x_def x0_def ew_def F1_def F2_def by (simp add: algebra_simps)
  qed
  have x_pos: "0 < x" unfolding x_eq using mpos ertl_T_pos ew by simp
  have pb0: "measure_pmf.prob (poi_joint m (real n)) B
      \<le> exp (- (x^2) / (2 * (real m * adj_var \<theta> + adj_mu \<theta> / 3 * x)))"
    unfolding B_def by (rule adj_lower_tail[OF \<theta>0 \<theta>1 x_pos])
  have ex: "x^2 / (2 * (real m * adj_var \<theta> + adj_mu \<theta> / 3 * x))
      = real m * ew^2 / (2 * (beta_t2 t lam + kappa_t t lam / 3 * ew))"
    unfolding x_eq \<theta>_def adj_var_beta adj_mu_kappa
    by (rule window_exponent[OF mpos ertl_T_pos])
  have pb: "measure_pmf.prob (poi_joint m (real n)) B
      \<le> exp (- (real m * ew^2 / (2 * (beta_t2 t lam + kappa_t t lam / 3 * ew))))"
    using pb0 by (simp only: minus_divide_left[symmetric] ex)
  have pi_pos: "0 < \<pi>"
    unfolding \<pi>_def by (rule measure_pmf_posI[of n]) (use rn in simp_all)
  have "measure_pmf.prob \<Omega> ?ev * \<pi> \<le> measure_pmf.prob (regs_pmf m n) (over_set x0) * \<pi>"
    unfolding x0_def using pi_pos by (intro mult_right_mono over_event_le[OF eps]) simp
  also have "\<dots> \<le> exp (- (real m * ew^2 / (2 * (beta_t2 t lam + kappa_t t lam / 3 * ew))))"
    by (rule order_trans[OF tr pb])
  finally show ?thesis unfolding \<pi>_def[symmetric] using pi_pos by (simp add: pos_le_divide_eq)
qed

end

end
