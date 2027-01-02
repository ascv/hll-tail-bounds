section \<open>Dyadic sums and the moments of one register\<close>

text \<open>
  Section 6 of the paper expresses the first two moments of the rescaled
  weight of a register as series over the dyadic scale \<open>u\<^sub>k = \<lambda> 2\<^sup>-\<^sup>k\<close>, and
  compares them with the dyadic sums
  \<open>F\<^sub>r(\<lambda>) = \<Sum>\<^sub>k u\<^sub>k\<^sup>r exp (- u\<^sub>k)\<close> over all integers \<open>k\<close>.

  This theory defines the dyadic sums, states the numerical bounds of
  Lemma 5 as a predicate \<open>dyadic_sum_bounds\<close>, and proves the purely analytic
  part of Lemma 6: bounds on the two series under that predicate.
  Lemma 5 is not proved in this theory: every result here that depends on
  it carries \<open>dyadic_sum_bounds\<close> as an explicit hypothesis. The theory
  \<open>HLL_Lemma5\<close> proves \<open>dyadic_sum_bounds\<close>.
\<close>

theory HLL_Dyadic
  imports
    "HOL-Analysis.Analysis"
    "HOL-Decision_Procs.Approximation"
begin

subsection \<open>The summand \<open>u\<^sup>r exp (- u)\<close>\<close>

definition dterm :: "nat \<Rightarrow> real \<Rightarrow> real" where
  "dterm r u = u^r * exp (- u)"

lemma dterm_nonneg: "0 \<le> u \<Longrightarrow> 0 \<le> dterm r u"
  by (simp add: dterm_def)

lemma dterm_le_power: "0 \<le> u \<Longrightarrow> dterm r u \<le> u^r"
  by (simp add: dterm_def mult_left_le)

lemma power_le_fact_exp:
  fixes x :: real
  assumes "0 \<le> x"
  shows "x^k \<le> fact k * exp x"
proof -
  have s: "(\<lambda>j. x^j /\<^sub>R fact j) sums exp x" by (rule exp_converges)
  have "(\<Sum>j\<in>{k}. x^j /\<^sub>R fact j) \<le> (\<Sum>j. x^j /\<^sub>R fact j)"
    by (rule sum_le_suminf) (use assms sums_summable[OF s] in auto)
  also have "\<dots> = exp x" by (rule sums_unique[OF s, symmetric])
  finally have "x^k / fact k \<le> exp x" by (simp add: divide_inverse mult.commute)
  thus ?thesis using fact_gt_zero[of k, where 'a = real] by (simp add: pos_divide_le_eq mult.commute)
qed

lemma dterm_le_inverse:
  assumes "0 < u"
  shows "dterm r u \<le> fact (Suc r) / u"
proof -
  define C where "C = (fact (Suc r) :: real)"
  have "u^(Suc r) \<le> C * exp u"
    unfolding C_def using assms by (intro power_le_fact_exp) simp
  hence h1: "u^(Suc r) * exp (- u) \<le> C * exp u * exp (- u)"
    by (intro mult_right_mono) auto
  have h2: "C * exp u * exp (- u) = C"
  proof -
    have "exp u * exp (- u) = (1::real)" by (simp add: exp_minus)
    hence "C * (exp u * exp (- u)) = C" by (simp only: mult_1_right)
    thus ?thesis by (simp only: mult.assoc)
  qed
  have h3: "u^(Suc r) * exp (- u) = u * dterm r u" by (simp add: dterm_def mult.assoc)
  have "u * dterm r u \<le> C" using h1 unfolding h2 h3 .
  hence "dterm r u \<le> C / u" using assms by (simp add: pos_le_divide_eq mult.commute)
  thus ?thesis by (simp only: C_def)
qed

text \<open>The summand is nonincreasing to the right of \<open>r\<close>.\<close>

lemma dterm_antimono:
  assumes "real r \<le> u" "u \<le> v"
  shows "dterm r v \<le> dterm r u"
proof (cases "u = 0")
  case True
  hence "r = 0" using assms(1) by simp
  thus ?thesis using assms True by (simp add: dterm_def)
next
  case False
  have "0 \<le> u" using assms(1) of_nat_0_le_iff[of r] by linarith
  hence u: "0 < u" using False by simp
  define t where "t = (v - u) / u"
  have t: "0 \<le> t" unfolding t_def using u assms(2) by simp
  have ut: "u * t = v - u" unfolding t_def using u by simp
  have v_eq: "v = u * (1 + t)" using ut by (simp add: algebra_simps)
  have "(1 + t)^r \<le> (exp t)^r"
    using t by (intro power_mono) auto
  also have "(exp t)^r = exp (real r * t)" by (simp add: exp_of_nat_mult)
  also have "\<dots> \<le> exp (v - u)"
  proof -
    have "real r * t \<le> u * t" using assms(1) t by (intro mult_right_mono)
    thus ?thesis by (simp add: ut)
  qed
  finally have p1: "(1 + t)^r \<le> exp (v - u)" .
  have "v^r = u^r * (1 + t)^r" by (simp add: v_eq power_mult_distrib)
  hence "v^r \<le> u^r * exp (v - u)" using p1 u by (simp add: mult_left_mono)
  hence "v^r * exp (- v) \<le> u^r * exp (v - u) * exp (- v)"
    by (intro mult_right_mono) auto
  moreover have "exp (v - u) * exp (- v) = exp (- u)" by (simp add: exp_add[symmetric])
  ultimately have "v^r * exp (- v) \<le> u^r * exp (- u)" by (simp add: mult.assoc)
  thus ?thesis by (simp add: dterm_def)
qed

lemma dterm_le_exp_half:
  assumes "r \<le> 2" "40 \<le> u"
  shows "dterm r u \<le> exp (- u / 2)"
proof -
  have u1: "1 \<le> u" using assms(2) by simp
  have "u^r \<le> u^2" using assms(1) u1 by (intro power_increasing) auto
  also have "u^2 \<le> exp (u / 2)"
  proof -
    have "(u/2)^4 \<le> fact 4 * exp (u/2)" using assms(2) by (intro power_le_fact_exp) simp
    hence h: "u^4 \<le> 384 * exp (u/2)" by (simp add: power_divide fact_numeral)
    have "(40::real)^2 \<le> u^2" using assms(2) by (intro power_mono) auto
    hence "384 \<le> u^2" by simp
    hence "384 * u^2 \<le> u^2 * u^2" by (intro mult_right_mono) auto
    also have "u^2 * u^2 = u^4" by (simp add: power2_eq_square power4_eq_xxxx)
    finally have "384 * u^2 \<le> 384 * exp (u/2)" using h by simp
    thus ?thesis by simp
  qed
  finally have "u^r \<le> exp (u / 2)" .
  hence "u^r * exp (- u) \<le> exp (u / 2) * exp (- u)"
    by (intro mult_right_mono) auto
  moreover have "exp (u / 2) * exp (- u) = exp (- u / 2)" by (simp add: exp_add[symmetric])
  ultimately show ?thesis by (simp add: dterm_def)
qed


subsection \<open>The dyadic sums\<close>

text \<open>
  \<open>G\<^sub>r\<close> is the part of the sum with \<open>k \<ge> 0\<close>, where \<open>u\<^sub>k = \<lambda> 2\<^sup>-\<^sup>k\<close>, and \<open>H\<^sub>r\<close> is
  the part with \<open>k < 0\<close>, where \<open>u\<^sub>k = \<lambda> 2, \<lambda> 4, \<dots>\<close>. The full sum is
  \<open>F\<^sub>r = G\<^sub>r + H\<^sub>r\<close>.
\<close>

definition dyadic_G :: "nat \<Rightarrow> real \<Rightarrow> real" where
  "dyadic_G r lam = (\<Sum>k. dterm r (lam * (1/2)^k))"

definition dyadic_H :: "nat \<Rightarrow> real \<Rightarrow> real" where
  "dyadic_H r lam = (\<Sum>k. dterm r (lam * 2^(Suc k)))"

definition dyadic_F :: "nat \<Rightarrow> real \<Rightarrow> real" where
  "dyadic_F r lam = dyadic_G r lam + dyadic_H r lam"

text \<open>
  The numerical part of Lemma 5 of the paper: \<open>F\<^sub>r(\<lambda>) = \<Gamma>(r) / ln 2 \<cdot> (1 + \<omega>\<^sub>r(\<lambda>))\<close>
  with the stated bounds on \<open>\<omega>\<^sub>r\<close> for \<open>r = 1, 2, 3, 4\<close>, where
  \<open>\<Gamma>(r) = 1, 1, 2, 6\<close>.
\<close>

definition dyadic_sum_bounds :: bool where
  "dyadic_sum_bounds \<longleftrightarrow> (\<forall>lam>0.
      \<bar>dyadic_F 1 lam * ln 2 - 1\<bar> \<le> 9.9 / 10^6 \<and>
      \<bar>dyadic_F 2 lam * ln 2 - 1\<bar> \<le> 9.02 / 10^5 \<and>
      \<bar>dyadic_F 3 lam * ln 2 / 2 - 1\<bar> \<le> 4.19 / 10^4 \<and>
      \<bar>dyadic_F 4 lam * ln 2 / 6 - 1\<bar> \<le> 1.34 / 10^3)"

lemma power_commute_exponents: "((a::real)^i)^j = (a^j)^i"
  by (simp add: power_mult[symmetric] mult.commute)

lemma scaled_power: "(lam * (1/2)^k)^r = lam^r * ((1/2)^r)^k" for lam :: real
  by (simp only: power_mult_distrib power_commute_exponents[of "1/2" k r])

lemma half_power_less_one: "0 < r \<Longrightarrow> (1/2 :: real)^r < 1"
  using power_strict_decreasing[of 0 r "1/2 :: real"] by simp

lemma summable_scaled_power:
  assumes "0 < r"
  shows "summable (\<lambda>k. (lam * (1/2)^k)^r :: real)"
proof -
  have "norm ((1/2 :: real)^r) < 1" using half_power_less_one[OF assms] by simp
  hence "summable (\<lambda>k. lam^r * ((1/2)^r)^k)"
    by (intro summable_mult summable_geometric)
  thus ?thesis by (simp only: scaled_power)
qed

lemma summable_G:
  assumes "0 < lam" "0 < r"
  shows "summable (\<lambda>k. dterm r (lam * (1/2)^k))"
proof (rule summable_comparison_test'[where N = 0])
  show "summable (\<lambda>k. (lam * (1/2)^k)^r)" by (rule summable_scaled_power[OF assms(2)])
  fix k :: nat
  have "0 \<le> lam * (1/2)^k" using assms(1) by simp
  thus "norm (dterm r (lam * (1/2)^k)) \<le> (lam * (1/2)^k)^r"
    using dterm_le_power[of "lam * (1/2)^k" r] dterm_nonneg[of "lam * (1/2)^k" r] by simp
qed

lemma summable_H:
  assumes "0 < lam"
  shows "summable (\<lambda>k. dterm r (lam * 2^(Suc k)))"
proof (rule summable_comparison_test'[where N = 0])
  define C where "C = (fact (Suc r) :: real)"
  show "summable (\<lambda>k. C / (2 * lam) * (1/2)^k)"
    by (intro summable_mult summable_geometric) simp
  fix k :: nat
  have pos: "0 < lam * 2^(Suc k)" using assms by simp
  have "dterm r (lam * 2^(Suc k)) \<le> C / (lam * 2^(Suc k))"
    unfolding C_def by (rule dterm_le_inverse[OF pos])
  also have "C / (lam * 2^(Suc k)) = C / (2 * lam) * (1/2)^k"
    by (simp add: power_one_over)
  finally show "norm (dterm r (lam * 2^(Suc k))) \<le> C / (2 * lam) * (1/2)^k"
    using dterm_nonneg[of "lam * 2^(Suc k)" r] pos by simp
qed

lemma dyadic_H_nonneg: "0 < lam \<Longrightarrow> 0 \<le> dyadic_H r lam"
  unfolding dyadic_H_def by (intro suminf_nonneg summable_H dterm_nonneg) auto

lemma dyadic_G_le_F: "0 < lam \<Longrightarrow> dyadic_G r lam \<le> dyadic_F r lam"
  unfolding dyadic_F_def using dyadic_H_nonneg[of lam r] by simp

text \<open>
  For \<open>\<lambda> \<ge> 5\<close> the missing part \<open>H\<^sub>r\<close> is at most its first two terms at
  \<open>\<lambda> = 5\<close> plus a geometric remainder (\<open>r = 1, 2\<close>).
\<close>

lemma dyadic_H_le:
  assumes "r = 1 \<or> r = 2" "5 \<le> lam"
  shows "dyadic_H r lam \<le> dterm r 10 + dterm r 20 + exp (- 20) / (1 - exp (- 20))"
proof -
  define f where "f k = dterm r (lam * 2^(Suc k))" for k :: nat
  have lam: "0 < lam" using assms(2) by simp
  have r2: "r \<le> 2" using assms(1) by auto
  have sm: "summable f" unfolding f_def by (rule summable_H[OF lam])
  have split: "suminf f = (\<Sum>k. f (k + 2)) + (\<Sum>i<2. f i)"
    by (rule suminf_split_initial_segment[OF sm])
  have head: "(\<Sum>i<2. f i) \<le> dterm r 10 + dterm r 20"
  proof -
    have "{..<2::nat} = {0, 1}" by auto
    hence "(\<Sum>i<2. f i) = f 0 + f 1" by simp
    moreover have "f 0 \<le> dterm r 10"
      unfolding f_def by (rule dterm_antimono) (use assms in auto)
    moreover have "f 1 \<le> dterm r 20"
      unfolding f_def by (rule dterm_antimono) (use assms in auto)
    ultimately show ?thesis by simp
  qed
  define q where "q = exp (- 20 :: real)"
  have q0: "0 < q" and q1: "q < 1" unfolding q_def by simp_all
  have qn: "norm q < 1" using q0 q1 by simp
  have tail: "(\<Sum>k. f (k + 2)) \<le> q / (1 - q)"
  proof -
    have sg: "summable (\<lambda>k. q * q^k)" by (intro summable_mult summable_geometric qn)
    have "(\<Sum>k. f (k + 2)) \<le> (\<Sum>k. q * q^k)"
    proof (rule suminf_le)
      show "summable (\<lambda>k. f (k + 2))" by (rule summable_ignore_initial_segment[OF sm])
      show "summable (\<lambda>k. q * q^k)" by (rule sg)
      fix k :: nat
      define u where "u = lam * 2^(Suc (k + 2))"
      have "Suc k \<le> 2^k" by (rule Suc_leI[OF less_exp])
      hence "real (Suc k) \<le> real (2^k)" by (rule of_nat_mono)
      hence k2: "real k + 1 \<le> 2^k" by simp
      have "40 * (real k + 1) \<le> 5 * (8 * 2^k)" using k2 by simp
      also have "\<dots> \<le> lam * (8 * 2^k)" using assms(2) by (intro mult_right_mono) auto
      also have "\<dots> = u" by (simp add: u_def power_add)
      finally have big: "40 * (real k + 1) \<le> u" .
      have "(40::real) \<le> 40 * (real k + 1)" by simp
      hence u40: "40 \<le> u" using big by (rule order_trans)
      have "f (k + 2) = dterm r u" by (simp add: f_def u_def)
      also have "\<dots> \<le> exp (- u / 2)" by (rule dterm_le_exp_half[OF r2 u40])
      also have "\<dots> \<le> exp (- 20 * (real k + 1))" using big by simp
      also have "\<dots> = q * q^k"
      proof -
        have "q^k = exp (real k * (- 20))" unfolding q_def by (rule exp_of_nat_mult[symmetric])
        hence "q * q^k = exp (- 20 + real k * (- 20))" unfolding q_def by (simp only: exp_add)
        moreover have "- 20 + real k * (- 20) = - 20 * (real k + 1)" by (simp add: algebra_simps)
        ultimately show ?thesis by simp
      qed
      finally show "f (k + 2) \<le> q * q^k" .
    qed
    moreover have "(\<Sum>k. q * q^k) = q * (\<Sum>k. q^k)"
      by (rule suminf_mult[OF summable_geometric[OF qn]])
    moreover have "(\<Sum>k. q^k) = 1 / (1 - q)" by (rule suminf_geometric[OF qn])
    ultimately show ?thesis by simp
  qed
  have "f = (\<lambda>k. dterm r (lam * 2^(Suc k)))" by (rule ext) (rule f_def)
  hence "dyadic_H r lam = suminf f" by (simp only: dyadic_H_def)
  thus ?thesis using split head tail by (simp add: q_def)
qed


subsection \<open>The probability that a register stays below a level\<close>

text \<open>
  \<open>(1 - x)\<^sup>n\<close> is at most \<open>exp (- n x)\<close>, and for \<open>x \<le> 1/16\<close> it is at least
  \<open>exp (- n x) (1 - \<gamma> n x\<^sup>2)\<close> with \<open>\<gamma> = 8/15\<close>.
\<close>

lemma one_minus_power_le_exp:
  fixes x :: real
  assumes "0 \<le> x" "x \<le> 1"
  shows "(1 - x)^n \<le> exp (- (real n * x))"
proof -
  have "(1 - x)^n \<le> (exp (- x))^n"
    using assms exp_ge_add_one_self[of "- x"] by (intro power_mono) auto
  thus ?thesis by (simp add: exp_of_nat_mult[symmetric])
qed

lemma ln_one_minus_lower:
  fixes x :: real
  assumes "0 \<le> x" "x \<le> 1/16"
  shows "- x - (8/15) * x^2 \<le> ln (1 - x)"
proof -
  define f where "f = (\<lambda>t::real. ln (1 - t) + (t + (8/15) * t^2))"
  have "f 0 \<le> f x"
  proof (rule DERIV_nonneg_imp_nondecreasing[OF assms(1)])
    fix t :: real
    assume t: "0 \<le> t" "t \<le> x"
    hence t1: "t \<le> 1/16" using assms(2) by simp
    have d1: "((\<lambda>t. ln (1 - t)) has_real_derivative (- 1 / (1 - t))) (at t)"
      using t1 by (auto intro!: derivative_eq_intros simp: divide_simps)
    have d2: "((\<lambda>t. t + (8/15) * t^2) has_real_derivative (1 + (8/15) * (2 * t))) (at t)"
      by (auto intro!: derivative_eq_intros)
    have d: "(f has_real_derivative (- 1 / (1 - t) + (1 + (8/15) * (2 * t)))) (at t)"
      unfolding f_def by (rule DERIV_add[OF d1 d2])
    have "- 1 / (1 - t) + (1 + (8/15) * (2 * t)) = t * (1 - 16 * t) / (15 * (1 - t))"
      using t1 by (simp add: field_simps)
    moreover have "0 \<le> t * (1 - 16 * t) / (15 * (1 - t))"
      using t(1) t1 by (intro divide_nonneg_nonneg mult_nonneg_nonneg) auto
    ultimately have "0 \<le> - 1 / (1 - t) + (1 + (8/15) * (2 * t))" by simp
    with d show "\<exists>y. (f has_real_derivative y) (at t) \<and> 0 \<le> y" by blast
  qed
  thus ?thesis by (simp add: f_def)
qed

lemma one_minus_power_ge:
  fixes x :: real
  assumes "0 \<le> x" "x \<le> 1/16"
  shows "exp (- (real n * x)) * (1 - (8/15) * (real n * x^2)) \<le> (1 - x)^n"
proof -
  define a where "a = (8/15) * (real n * x^2)"
  have pos: "0 < 1 - x" using assms by simp
  have e1: "(1 - x)^n = exp (real n * ln (1 - x))"
    using pos by (simp add: exp_of_nat_mult)
  have "real n * (- x - (8/15) * x^2) \<le> real n * ln (1 - x)"
    by (intro mult_left_mono ln_one_minus_lower[OF assms]) simp
  moreover have "real n * (- x - (8/15) * x^2) = - (real n * x) + (- a)"
    by (simp add: a_def algebra_simps)
  ultimately have "exp (- (real n * x) + (- a)) \<le> (1 - x)^n"
    by (simp add: e1)
  hence e2: "exp (- (real n * x)) * exp (- a) \<le> (1 - x)^n" by (simp only: exp_add)
  have "1 - a \<le> exp (- a)" by (rule order_trans[OF _ exp_ge_add_one_self]) simp
  hence e3: "exp (- (real n * x)) * (1 - a) \<le> exp (- (real n * x)) * exp (- a)"
    by (intro mult_left_mono) auto
  have "exp (- (real n * x)) * (1 - a) \<le> (1 - x)^n" by (rule order_trans[OF e3 e2])
  thus ?thesis by (simp only: a_def)
qed


subsection \<open>The series for the moments, and Lemma 6\<close>

text \<open>
  With \<open>\<lambda> = n / m\<close> and \<open>u\<^sub>k = \<lambda> 2\<^sup>-\<^sup>k\<close>, the \<open>r\<close>-th moment of the rescaled weight of
  a register is \<open>(1 - 2\<^sup>-\<^sup>r)\<close> times the series \<open>\<Sum>\<^sub>k u\<^sub>k\<^sup>r (1 - 2\<^sup>-\<^sup>k / m)\<^sup>n\<close> (this is
  proved in the theory \<open>HLL_Corollaries\<close>). Here the series is compared with
  the dyadic sums.
\<close>

definition occ_sum :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "occ_sum r n m = (\<Sum>k. (real n / real m * (1/2)^k)^r * (1 - (1/2)^k / real m)^n)"

lemma occ_sum_bounds:
  assumes "0 < n" "16 \<le> m" "0 < r"
  defines "lam \<equiv> real n / real m"
  shows "occ_sum r n m \<le> dyadic_F r lam"
    and "dyadic_F r lam - dyadic_H r lam - (8/15) / real n * dyadic_F (r + 2) lam \<le> occ_sum r n m"
proof -
  let ?u = "\<lambda>k::nat. lam * (1/2)^k"
  let ?x = "\<lambda>k::nat. (1/2)^k / real m"
  let ?t = "\<lambda>k::nat. (?u k)^r * (1 - ?x k)^n"
  define g where "g = (8/15) / real n"
  have m_pos: "0 < real m" using assms(2) by simp
  have n_pos: "0 < real n" using assms(1) by simp
  have lam: "0 < lam" unfolding lam_def using m_pos n_pos by simp
  have g0: "0 \<le> g" unfolding g_def by simp
  have u_pos: "0 < ?u k" for k using lam by simp
  have x0: "0 \<le> ?x k" for k by simp
  have x16: "?x k \<le> 1/16" for k
  proof -
    have "(1/2 :: real)^k \<le> 1" by (simp add: power_le_one)
    moreover have "16 \<le> real m" using assms(2) by simp
    ultimately show ?thesis by (intro frac_le) auto
  qed
  have x1: "?x k \<le> 1" for k by (rule order_trans[OF x16]) simp
  have nx: "real n * ?x k = ?u k" for k by (simp add: lam_def)
  have nx2: "real n * (?x k)^2 = (?u k)^2 / real n" for k
  proof -
    have "?x k = ?u k / real n" using nx[of k] n_pos by (simp add: field_simps)
    hence "real n * (?x k)^2 = real n * (?u k / real n)^2" by simp
    also have "\<dots> = (?u k)^2 / real n" using n_pos by (simp add: power2_eq_square)
    finally show ?thesis .
  qed
  have p0: "0 \<le> (1 - ?x k)^n" for k using x1[of k] by simp
  have p1: "(1 - ?x k)^n \<le> 1" for k using x0[of k] x1[of k] by (intro power_le_one) auto
  have t_nonneg: "0 \<le> ?t k" for k using u_pos[of k] p0[of k] by simp
  have sm_t: "summable ?t"
  proof (rule summable_comparison_test'[where N = 0])
    show "summable (\<lambda>k. (?u k)^r)" by (rule summable_scaled_power[OF assms(3)])
    fix k :: nat
    have "?t k \<le> (?u k)^r * 1" using u_pos[of k] p1[of k] by (intro mult_left_mono) auto
    thus "norm (?t k) \<le> (?u k)^r" using t_nonneg[of k] by simp
  qed
  have sG: "summable (\<lambda>k. dterm r (?u k))" by (rule summable_G[OF lam assms(3)])
  have sG2: "summable (\<lambda>k. dterm (r + 2) (?u k))" by (rule summable_G[OF lam]) simp
  have occ: "occ_sum r n m = suminf ?t" by (simp add: occ_sum_def lam_def)

  have upper: "?t k \<le> dterm r (?u k)" for k
  proof -
    have "(1 - ?x k)^n \<le> exp (- (real n * ?x k))" by (rule one_minus_power_le_exp[OF x0 x1])
    hence "(1 - ?x k)^n \<le> exp (- ?u k)" by (simp only: nx)
    thus ?thesis unfolding dterm_def using u_pos[of k] by (intro mult_left_mono) auto
  qed
  have "suminf ?t \<le> (\<Sum>k. dterm r (?u k))" by (intro suminf_le upper sm_t sG)
  also have "\<dots> = dyadic_G r lam" by (simp add: dyadic_G_def)
  also have "\<dots> \<le> dyadic_F r lam" by (rule dyadic_G_le_F[OF lam])
  finally show "occ_sum r n m \<le> dyadic_F r lam" by (simp only: occ)

  have lower: "dterm r (?u k) - g * dterm (r + 2) (?u k) \<le> ?t k" for k
  proof -
    have "exp (- (real n * ?x k)) * (1 - (8/15) * (real n * (?x k)^2)) \<le> (1 - ?x k)^n"
      by (rule one_minus_power_ge[OF x0 x16])
    hence "exp (- ?u k) * (1 - (8/15) * ((?u k)^2 / real n)) \<le> (1 - ?x k)^n"
      by (simp only: nx nx2)
    moreover have "(8/15) * ((?u k)^2 / real n) = g * (?u k)^2" by (simp add: g_def)
    ultimately have "exp (- ?u k) * (1 - g * (?u k)^2) \<le> (1 - ?x k)^n" by simp
    hence "(?u k)^r * (exp (- ?u k) * (1 - g * (?u k)^2)) \<le> ?t k"
      using u_pos[of k] by (intro mult_left_mono) auto
    moreover have gen: "U^r * (E * (1 - g * U^2)) = U^r * E - g * (U^(r + 2) * E)" for U E :: real
      by (simp add: power_add power2_eq_square algebra_simps)
    ultimately show ?thesis by (simp only: dterm_def gen)
  qed
  have sm_d: "summable (\<lambda>k. dterm r (?u k) - g * dterm (r + 2) (?u k))"
    by (intro summable_diff summable_mult sG sG2)
  have d1: "(\<Sum>k. dterm r (?u k) - g * dterm (r + 2) (?u k))
      = (\<Sum>k. dterm r (?u k)) - (\<Sum>k. g * dterm (r + 2) (?u k))"
    by (rule suminf_diff[symmetric, OF sG summable_mult[OF sG2]])
  have d2: "(\<Sum>k. g * dterm (r + 2) (?u k)) = g * (\<Sum>k. dterm (r + 2) (?u k))"
    by (rule suminf_mult[OF sG2])
  have "dyadic_G r lam - g * dyadic_G (r + 2) lam
      = (\<Sum>k. dterm r (?u k) - g * dterm (r + 2) (?u k))"
    by (simp only: d1 d2 dyadic_G_def)
  also have "\<dots> \<le> suminf ?t" by (intro suminf_le lower sm_d sm_t)
  finally have low: "dyadic_G r lam - g * dyadic_G (r + 2) lam \<le> occ_sum r n m"
    by (simp only: occ)
  have "g * dyadic_G (r + 2) lam \<le> g * dyadic_F (r + 2) lam"
    by (intro mult_left_mono dyadic_G_le_F[OF lam] g0)
  moreover have "dyadic_G r lam = dyadic_F r lam - dyadic_H r lam"
    by (simp add: dyadic_F_def)
  ultimately show "dyadic_F r lam - dyadic_H r lam - (8/15) / real n * dyadic_F (r + 2) lam
      \<le> occ_sum r n m"
    using low by (simp add: g_def)
qed

text \<open>
  Lemma 6 of the paper, in terms of the two series: \<open>\<mu>\<close> is half of the
  first and \<open>E[Y\<^sup>2]\<close> is three quarters of the second.
\<close>

lemma dyadic_bounds_at:
  assumes "dyadic_sum_bounds" "0 < lam"
  shows "(1 - 9.9 / 10^6) / ln 2 \<le> dyadic_F 1 lam"
    and "dyadic_F 1 lam \<le> (1 + 9.9 / 10^6) / ln 2"
    and "(1 - 9.02 / 10^5) / ln 2 \<le> dyadic_F 2 lam"
    and "dyadic_F 2 lam \<le> (1 + 9.02 / 10^5) / ln 2"
    and "dyadic_F 3 lam \<le> 2 * (1 + 4.19 / 10^4) / ln 2"
    and "dyadic_F 4 lam \<le> 6 * (1 + 1.34 / 10^3) / ln 2"
proof -
  have L: "0 < ln (2::real)" by simp
  have h: "\<bar>dyadic_F 1 lam * ln 2 - 1\<bar> \<le> 9.9 / 10^6"
    "\<bar>dyadic_F 2 lam * ln 2 - 1\<bar> \<le> 9.02 / 10^5"
    "\<bar>dyadic_F 3 lam * ln 2 / 2 - 1\<bar> \<le> 4.19 / 10^4"
    "\<bar>dyadic_F 4 lam * ln 2 / 6 - 1\<bar> \<le> 1.34 / 10^3"
    using assms unfolding dyadic_sum_bounds_def by blast+
  have up: "a \<le> (1 + e) / ln 2" and lo: "(1 - e) / ln 2 \<le> a"
    if "\<bar>a * ln 2 - 1\<bar> \<le> e" for a e :: real
  proof -
    have "a * ln 2 \<le> 1 + e" "1 - e \<le> a * ln 2" using that by linarith+
    thus "a \<le> (1 + e) / ln 2" "(1 - e) / ln 2 \<le> a"
      using L by (simp_all add: pos_le_divide_eq pos_divide_le_eq)
  qed
  show "(1 - 9.9 / 10^6) / ln 2 \<le> dyadic_F 1 lam" by (rule lo[OF h(1)])
  show "dyadic_F 1 lam \<le> (1 + 9.9 / 10^6) / ln 2" by (rule up[OF h(1)])
  show "(1 - 9.02 / 10^5) / ln 2 \<le> dyadic_F 2 lam" by (rule lo[OF h(2)])
  show "dyadic_F 2 lam \<le> (1 + 9.02 / 10^5) / ln 2" by (rule up[OF h(2)])
  have "\<bar>(dyadic_F 3 lam / 2) * ln 2 - 1\<bar> \<le> 4.19 / 10^4" using h(3) by simp
  from up[OF this] show "dyadic_F 3 lam \<le> 2 * (1 + 4.19 / 10^4) / ln 2" by simp
  have "\<bar>(dyadic_F 4 lam / 6) * ln 2 - 1\<bar> \<le> 1.34 / 10^3" using h(4) by simp
  from up[OF this] show "dyadic_F 4 lam \<le> 6 * (1 + 1.34 / 10^3) / ln 2" by simp
qed

lemma occ_sum_1_bounds:
  assumes "dyadic_sum_bounds" "16 \<le> m" "5 * m \<le> n"
  shows "2 * (0.721113 - 0.77 / real n) \<le> occ_sum 1 n m"
    and "occ_sum 1 n m \<le> 2 * 0.721355"
proof -
  define lam where "lam = real n / real m"
  have m_pos: "0 < real m" using assms(2) by simp
  have n_pos: "0 < n" using assms(2,3) by simp
  have "5 * real m \<le> real n" using assms(3) by (metis of_nat_mono of_nat_mult of_nat_numeral)
  hence lam5: "5 \<le> lam" unfolding lam_def using m_pos by (simp add: pos_le_divide_eq)
  hence lam: "0 < lam" by simp
  note F = dyadic_bounds_at[OF assms(1) lam]
  have one: "(0::nat) < 1" and three: "(1::nat) + 2 = 3" by simp_all
  note occ = occ_sum_bounds[OF n_pos assms(2) one, folded lam_def, unfolded three]
  have "occ_sum 1 n m \<le> dyadic_F 1 lam" by (rule occ(1))
  also have "\<dots> \<le> (1 + 9.9 / 10^6) / ln 2" by (rule F(2))
  also have "\<dots> \<le> 2 * 0.721355" by (approximation 40)
  finally show "occ_sum 1 n m \<le> 2 * 0.721355" .
  have H: "dyadic_H 1 lam \<le> 10 * exp (- 10) + 20 * exp (- 20) + exp (- 20) / (1 - exp (- 20))"
    using dyadic_H_le[of 1 lam] lam5 by (simp add: dterm_def)
  have A: "2 * 0.721113 \<le> (1 - 9.9 / 10^6) / ln 2
      - (10 * exp (- 10) + 20 * exp (- 20) + exp (- 20) / (1 - exp (- 20)) :: real)"
    by (approximation 40)
  have B: "(8/15) * (2 * (1 + 4.19 / 10^4) / ln 2) \<le> (2 * 0.77 :: real)"
    by (approximation 40)
  have "(8/15) / real n * dyadic_F 3 lam = (8/15) * dyadic_F 3 lam / real n" by simp
  also have "\<dots> \<le> (2 * 0.77) / real n"
  proof (rule divide_right_mono)
    have "(8/15) * dyadic_F 3 lam \<le> (8/15) * (2 * (1 + 4.19 / 10^4) / ln 2)"
      by (intro mult_left_mono F(5)) simp
    thus "(8/15) * dyadic_F 3 lam \<le> 2 * 0.77" using B by linarith
  qed simp
  finally have C: "(8/15) / real n * dyadic_F 3 lam \<le> (2 * 0.77) / real n" .
  have "2 * (0.721113 - 0.77 / real n) = 2 * 0.721113 - (2 * 0.77) / real n" by simp
  also have "\<dots> \<le> dyadic_F 1 lam - dyadic_H 1 lam - (8/15) / real n * dyadic_F 3 lam"
    using A F(1) H C by linarith
  also have "\<dots> \<le> occ_sum 1 n m" by (rule occ(2))
  finally show "2 * (0.721113 - 0.77 / real n) \<le> occ_sum 1 n m" .
qed

lemma occ_sum_2_bounds:
  assumes "dyadic_sum_bounds" "16 \<le> m" "5 * m \<le> n"
  shows "4/3 * (1.078517 - 3.468 / real n) \<le> occ_sum 2 n m"
    and "occ_sum 2 n m \<le> 4/3 * 1.082119"
proof -
  define lam where "lam = real n / real m"
  have m_pos: "0 < real m" using assms(2) by simp
  have n_pos: "0 < n" using assms(2,3) by simp
  have "5 * real m \<le> real n" using assms(3) by (metis of_nat_mono of_nat_mult of_nat_numeral)
  hence lam5: "5 \<le> lam" unfolding lam_def using m_pos by (simp add: pos_le_divide_eq)
  hence lam: "0 < lam" by simp
  note F = dyadic_bounds_at[OF assms(1) lam]
  have two: "(0::nat) < 2" and four: "(2::nat) + 2 = 4" by simp_all
  note occ = occ_sum_bounds[OF n_pos assms(2) two, folded lam_def, unfolded four]
  have "occ_sum 2 n m \<le> dyadic_F 2 lam" by (rule occ(1))
  also have "\<dots> \<le> (1 + 9.02 / 10^5) / ln 2" by (rule F(4))
  also have "\<dots> \<le> 4/3 * 1.082119" by (approximation 40)
  finally show "occ_sum 2 n m \<le> 4/3 * 1.082119" .
  have H: "dyadic_H 2 lam \<le> 100 * exp (- 10) + 400 * exp (- 20) + exp (- 20) / (1 - exp (- 20))"
    using dyadic_H_le[of 2 lam] lam5 by (simp add: dterm_def)
  have A: "4/3 * 1.078517 \<le> (1 - 9.02 / 10^5) / ln 2
      - (100 * exp (- 10) + 400 * exp (- 20) + exp (- 20) / (1 - exp (- 20)) :: real)"
    by (approximation 40)
  have B: "(8/15) * (6 * (1 + 1.34 / 10^3) / ln 2) \<le> (4/3 * 3.468 :: real)"
    by (approximation 40)
  have "(8/15) / real n * dyadic_F 4 lam = (8/15) * dyadic_F 4 lam / real n" by simp
  also have "\<dots> \<le> (4/3 * 3.468) / real n"
  proof (rule divide_right_mono)
    have "(8/15) * dyadic_F 4 lam \<le> (8/15) * (6 * (1 + 1.34 / 10^3) / ln 2)"
      by (intro mult_left_mono F(6)) simp
    thus "(8/15) * dyadic_F 4 lam \<le> 4/3 * 3.468" using B by linarith
  qed simp
  finally have C: "(8/15) / real n * dyadic_F 4 lam \<le> (4/3 * 3.468) / real n" .
  have "4/3 * (1.078517 - 3.468 / real n) = 4/3 * 1.078517 - (4/3 * 3.468) / real n" by simp
  also have "\<dots> \<le> dyadic_F 2 lam - dyadic_H 2 lam - (8/15) / real n * dyadic_F 4 lam"
    using A F(3) H C by linarith
  also have "\<dots> \<le> occ_sum 2 n m" by (rule occ(2))
  finally show "4/3 * (1.078517 - 3.468 / real n) \<le> occ_sum 2 n m" .
qed

end
