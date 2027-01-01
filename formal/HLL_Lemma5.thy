section \<open>Lemma 5: the numerical bounds for the dyadic sums\<close>

text \<open>
  This theory proves the predicate \<open>dyadic_sum_bounds\<close>, the numerical part
  of Lemma 5 of the paper: for \<open>r = 1, 2, 3, 4\<close> and every \<open>\<lambda> > 0\<close> the dyadic
  sum \<open>F\<^sub>r(\<lambda>)\<close> differs from \<open>\<Gamma>(r) / ln 2\<close> by a relative amount of at most
  \<open>9.9 \<cdot> 10\<^sup>-\<^sup>6\<close>, \<open>9.02 \<cdot> 10\<^sup>-\<^sup>5\<close>, \<open>4.19 \<cdot> 10\<^sup>-\<^sup>4\<close> and \<open>1.34 \<cdot> 10\<^sup>-\<^sup>3\<close>.

  The proof is not the one in the paper. The paper obtains the bounds from
  the Fourier expansion of \<open>F\<^sub>r\<close> given by the Poisson summation formula;
  that expansion, which holds for every real \<open>r \<ge> 1\<close>, is not formalised.
  Here the four bounds are verified directly: \<open>F\<^sub>r(2 \<lambda>) = F\<^sub>r(\<lambda>)\<close>, so it is
  enough to consider \<open>1 \<le> \<lambda> \<le> 2\<close>; there the sum is split into twenty
  explicit terms and two tails, the tails are bounded by hand, and the
  explicit part is enclosed by interval arithmetic in the theory
  \<open>HLL_Lemma5_Numeric\<close>.
\<close>

theory HLL_Lemma5
  imports HLL_Lemma5_Numeric
begin

subsection \<open>Periodicity\<close>

lemma dyadic_F_double:
  assumes "0 < lam" "0 < r"
  shows "dyadic_F r (2 * lam) = dyadic_F r lam"
proof -
  define g where "g k = dterm r (2 * lam * (1/2)^k)" for k :: nat
  define h where "h k = dterm r (lam * 2^(Suc k))" for k :: nat
  have g_fun: "g = (\<lambda>k. dterm r (2 * lam * (1/2)^k))" by (rule ext) (rule g_def)
  have h_fun: "h = (\<lambda>k. dterm r (lam * 2^(Suc k)))" by (rule ext) (rule h_def)
  have lam2: "0 < 2 * lam" using assms(1) by simp
  have sg: "summable g" unfolding g_fun by (rule summable_G[OF lam2 assms(2)])
  have sh: "summable h" unfolding h_fun by (rule summable_H[OF assms(1)])
  have g0: "g 0 = dterm r (2 * lam)" by (simp add: g_def)
  have gS: "g (Suc k) = dterm r (lam * (1/2)^k)" for k by (simp add: g_def)
  have h0: "h 0 = dterm r (2 * lam)" by (simp add: h_def mult.commute)
  have hS: "h (Suc k) = dterm r (2 * lam * 2^(Suc k))" for k by (simp add: h_def mult_ac)
  have eG: "dyadic_G r (2 * lam) = suminf g" by (simp only: dyadic_G_def g_fun)
  have eG': "dyadic_G r lam = (\<Sum>k. g (Suc k))" by (simp only: dyadic_G_def gS)
  have eH: "dyadic_H r lam = suminf h" by (simp only: dyadic_H_def h_fun)
  have eH': "dyadic_H r (2 * lam) = (\<Sum>k. h (Suc k))" by (simp only: dyadic_H_def hS)
  have "(\<Sum>k. g (Suc k)) = suminf g - g 0" by (rule suminf_split_head[OF sg])
  moreover have "(\<Sum>k. h (Suc k)) = suminf h - h 0" by (rule suminf_split_head[OF sh])
  ultimately show ?thesis
    unfolding dyadic_F_def eG eG' eH eH' g0 h0 by simp
qed

lemma dyadic_F_reduce:
  assumes "0 < lam" "0 < r"
  shows "\<exists>x. 1 \<le> x \<and> x \<le> 2 \<and> dyadic_F r lam = dyadic_F r x"
proof -
  have up: "dyadic_F r (2^j * lam) = dyadic_F r lam" for j :: nat
  proof (induction j)
    case 0
    show ?case by simp
  next
    case (Suc j)
    have "0 < 2^j * lam" using assms(1) by simp
    hence "dyadic_F r (2 * (2^j * lam)) = dyadic_F r (2^j * lam)"
      by (rule dyadic_F_double[OF _ assms(2)])
    thus ?case using Suc.IH by (simp add: mult.assoc)
  qed
  have down: "\<exists>x. 1 \<le> x \<and> x \<le> 2 \<and> dyadic_F r z = dyadic_F r x"
    if "1 \<le> z" "z < 2^(Suc k)" for z :: real and k :: nat
    using that
  proof (induction k arbitrary: z)
    case 0
    thus ?case by (intro exI[of _ z]) auto
  next
    case (Suc k)
    show ?case
    proof (cases "z < 2")
      case True
      thus ?thesis using Suc.prems(1) by (intro exI[of _ z]) auto
    next
      case False
      hence z2: "1 \<le> z / 2" by simp
      have "z / 2 < 2^(Suc k)" using Suc.prems(2) by simp
      from Suc.IH[OF z2 this] obtain x
        where x: "1 \<le> x" "x \<le> 2" "dyadic_F r (z / 2) = dyadic_F r x" by blast
      have "0 < z / 2" using z2 by simp
      hence "dyadic_F r (2 * (z / 2)) = dyadic_F r (z / 2)"
        by (rule dyadic_F_double[OF _ assms(2)])
      hence "dyadic_F r z = dyadic_F r x" using x(3) by simp
      thus ?thesis using x(1,2) by blast
    qed
  qed
  obtain j :: nat where j: "1 / lam < 2^j" using arch_pow[of 2 "1 / lam"] by auto
  define y where "y = 2^j * lam"
  have "1 < 2^j * lam" using j assms(1) by (simp add: pos_divide_less_eq)
  hence y1: "1 \<le> y" by (simp add: y_def)
  have Fy: "dyadic_F r y = dyadic_F r lam" unfolding y_def by (rule up)
  obtain k :: nat where k: "y < 2^k" using arch_pow[of 2 y] by auto
  have "(2::real)^k \<le> 2^(Suc k)" by simp
  hence "y < 2^(Suc k)" using k by (rule less_le_trans[rotated])
  from down[OF y1 this] obtain x where "1 \<le> x" "x \<le> 2" "dyadic_F r y = dyadic_F r x" by blast
  thus ?thesis using Fy by auto
qed


subsection \<open>The tails\<close>

text \<open>
  For small \<open>u\<close> the summand \<open>u\<^sup>r exp (- u)\<close> lies between \<open>u\<^sup>r - u\<^sup>r\<^sup>+\<^sup>1\<close> and \<open>u\<^sup>r\<close>,
  so the terms with \<open>k \<ge> K\<close> add up to a geometric series, up to a smaller
  geometric series.
\<close>

lemma G_tail_bounds:
  fixes x :: real
  assumes x: "0 \<le> x" and r: "0 < r"
  shows "(\<Sum>k. dterm r (x * (1/2)^(k + K))) \<le> x^r * ((1/2)^r)^K / (1 - (1/2)^r)"
    and "x^r * ((1/2)^r)^K / (1 - (1/2)^r)
           - x^(Suc r) * ((1/2)^(Suc r))^K / (1 - (1/2)^(Suc r))
         \<le> (\<Sum>k. dterm r (x * (1/2)^(k + K)))"
proof -
  define u where "u k = x * (1/2)^(k + K)" for k :: nat
  have u0: "0 \<le> u k" for k unfolding u_def using x by simp
  have geo: "summable (\<lambda>k. (u k)^p)"
      "(\<Sum>k. (u k)^p) = x^p * ((1/2)^p)^K / (1 - (1/2)^p)" if p: "0 < p" for p
  proof -
    define q where "q = (1/2 :: real)^p"
    have q1: "norm q < 1" unfolding q_def using half_power_less_one[OF p] by simp
    have eq: "(u k)^p = x^p * q^K * q^k" for k
    proof -
      have "(u k)^p = x^p * q^(k + K)" unfolding u_def q_def by (rule scaled_power)
      thus ?thesis by (simp add: power_add mult_ac)
    qed
    have s: "summable (\<lambda>k. x^p * q^K * q^k)" by (intro summable_mult summable_geometric q1)
    show "summable (\<lambda>k. (u k)^p)" using s by (simp only: eq)
    have "(\<Sum>k. x^p * q^K * q^k) = x^p * q^K * (\<Sum>k. q^k)"
      by (rule suminf_mult[OF summable_geometric[OF q1]])
    also have "\<dots> = x^p * q^K * (1 / (1 - q))" by (simp only: suminf_geometric[OF q1])
    finally have "(\<Sum>k. (u k)^p) = x^p * q^K * (1 / (1 - q))" by (simp only: eq)
    thus "(\<Sum>k. (u k)^p) = x^p * ((1/2)^p)^K / (1 - (1/2)^p)" by (simp add: q_def)
  qed
  have rS: "0 < Suc r" by simp
  have sd: "summable (\<lambda>k. dterm r (u k))"
  proof (rule summable_comparison_test'[where N = 0])
    show "summable (\<lambda>k. (u k)^r)" by (rule geo(1)[OF r])
    fix k :: nat
    show "norm (dterm r (u k)) \<le> (u k)^r"
      using dterm_le_power[OF u0[of k], of r] dterm_nonneg[OF u0[of k], of r] by simp
  qed
  have "(\<Sum>k. dterm r (u k)) \<le> (\<Sum>k. (u k)^r)"
    by (intro suminf_le sd geo(1)[OF r] dterm_le_power u0)
  hence up: "(\<Sum>k. dterm r (u k)) \<le> x^r * ((1/2)^r)^K / (1 - (1/2)^r)"
    by (simp only: geo(2)[OF r])
  have lowt: "(u k)^r - (u k)^(Suc r) \<le> dterm r (u k)" for k
  proof -
    have "1 - u k \<le> exp (- u k)" by (rule order_trans[OF _ exp_ge_add_one_self]) simp
    hence "(u k)^r * (1 - u k) \<le> (u k)^r * exp (- u k)"
      using u0[of k] by (intro mult_left_mono) auto
    thus ?thesis by (simp add: dterm_def algebra_simps)
  qed
  have "(\<Sum>k. (u k)^r) - (\<Sum>k. (u k)^(Suc r)) = (\<Sum>k. (u k)^r - (u k)^(Suc r))"
    by (rule suminf_diff[OF geo(1)[OF r] geo(1)[OF rS]])
  also have "\<dots> \<le> (\<Sum>k. dterm r (u k))"
    by (intro suminf_le lowt sd summable_diff geo(1)[OF r] geo(1)[OF rS])
  finally have low: "x^r * ((1/2)^r)^K / (1 - (1/2)^r)
      - x^(Suc r) * ((1/2)^(Suc r))^K / (1 - (1/2)^(Suc r)) \<le> (\<Sum>k. dterm r (u k))"
    by (simp only: geo(2)[OF r] geo(2)[OF rS])
  show "(\<Sum>k. dterm r (x * (1/2)^(k + K))) \<le> x^r * ((1/2)^r)^K / (1 - (1/2)^r)"
    using up by (simp only: u_def)
  show "x^r * ((1/2)^r)^K / (1 - (1/2)^r)
           - x^(Suc r) * ((1/2)^(Suc r))^K / (1 - (1/2)^(Suc r))
         \<le> (\<Sum>k. dterm r (x * (1/2)^(k + K)))"
    using low by (simp only: u_def)
qed

lemma dterm_le_exp_half4:
  assumes "r \<le> 4" "64 \<le> u"
  shows "dterm r u \<le> exp (- u / 2)"
proof -
  have u1: "1 \<le> u" using assms(2) by simp
  have "u^r \<le> u^4" using assms(1) u1 by (intro power_increasing) auto
  also have "u^4 \<le> exp (u / 2)"
  proof -
    have "(u/2)^8 \<le> fact 8 * exp (u/2)" using assms(2) by (intro power_le_fact_exp) simp
    hence h: "u^8 \<le> 10321920 * exp (u/2)" by (simp add: power_divide fact_numeral)
    have "(64::real)^4 \<le> u^4" using assms(2) by (intro power_mono) auto
    hence "10321920 \<le> u^4" by simp
    hence "10321920 * u^4 \<le> u^4 * u^4" by (intro mult_right_mono) auto
    also have "u^4 * u^4 = u^8" by (simp flip: power_add)
    finally have "10321920 * u^4 \<le> 10321920 * exp (u/2)" using h by simp
    thus ?thesis by simp
  qed
  finally have "u^r \<le> exp (u / 2)" .
  hence "u^r * exp (- u) \<le> exp (u / 2) * exp (- u)"
    by (intro mult_right_mono) auto
  moreover have "exp (u / 2) * exp (- u) = exp (- u / 2)" by (simp add: exp_add[symmetric])
  ultimately show ?thesis by (simp add: dterm_def)
qed

text \<open>The terms with \<open>u = x 2\<^sup>j\<close>, \<open>j \<ge> 5\<close>, for \<open>x \<ge> 1\<close>.\<close>

lemma H_tail_bounds:
  fixes x :: real
  assumes "1 \<le> x" "r \<le> 4"
  shows "0 \<le> (\<Sum>k. dterm r (x * 2^(Suc (k + 4))))"
    and "(\<Sum>k. dterm r (x * 2^(Suc (k + 4)))) \<le> dterm r 32 + exp (- 32) / (1 - exp (- 32))"
proof -
  define f where "f k = dterm r (x * 2^(Suc (k + 4)))" for k :: nat
  have f_fun: "f = (\<lambda>k. dterm r (x * 2^(Suc (k + 4))))" by (rule ext) (rule f_def)
  have xpos: "0 < x" using assms(1) by simp
  have sm: "summable f"
    unfolding f_fun by (rule summable_ignore_initial_segment[OF summable_H[OF xpos, of r], of 4])
  have f_nonneg: "0 \<le> f k" for k unfolding f_def using xpos by (intro dterm_nonneg) simp
  have "0 \<le> suminf f" by (rule suminf_nonneg[OF sm f_nonneg])
  thus "0 \<le> (\<Sum>k. dterm r (x * 2^(Suc (k + 4))))" by (simp only: f_fun)
  define q where "q = exp (- 32 :: real)"
  have q0: "0 < q" and q1: "q < 1" unfolding q_def by simp_all
  have qn: "norm q < 1" using q0 q1 by simp
  have f0: "f 0 \<le> dterm r 32"
  proof -
    have "f 0 = dterm r (32 * x)" by (simp add: f_def mult.commute)
    moreover have "dterm r (32 * x) \<le> dterm r 32"
      by (rule dterm_antimono) (use assms in auto)
    ultimately show ?thesis by simp
  qed
  have fS: "f (Suc k) \<le> q * q^k" for k
  proof -
    define u where "u = x * 2^(Suc (Suc k + 4))"
    have "Suc k \<le> 2^k" by (rule Suc_leI[OF less_exp])
    hence "real (Suc k) \<le> real (2^k)" by (rule of_nat_mono)
    hence k2: "real k + 1 \<le> 2^k" by simp
    have "64 * (real k + 1) \<le> 1 * (64 * 2^k)" using k2 by simp
    also have "\<dots> \<le> x * (64 * 2^k)" using assms(1) by (intro mult_right_mono) auto
    also have "\<dots> = u" by (simp add: u_def power_add)
    finally have big: "64 * (real k + 1) \<le> u" .
    have "(64::real) \<le> 64 * (real k + 1)" by simp
    hence u64: "64 \<le> u" using big by (rule order_trans)
    have "f (Suc k) = dterm r u" by (simp add: f_def u_def)
    also have "\<dots> \<le> exp (- u / 2)" by (rule dterm_le_exp_half4[OF assms(2) u64])
    also have "\<dots> \<le> exp (- 32 * (real k + 1))" using big by simp
    also have "\<dots> = q * q^k"
    proof -
      have "q^k = exp (real k * (- 32))" unfolding q_def by (rule exp_of_nat_mult[symmetric])
      hence "q * q^k = exp (- 32 + real k * (- 32))" unfolding q_def by (simp only: exp_add)
      moreover have "- 32 + real k * (- 32) = - 32 * (real k + 1)" by (simp add: algebra_simps)
      ultimately show ?thesis by simp
    qed
    finally show ?thesis .
  qed
  have sg: "summable (\<lambda>k. q * q^k)" by (intro summable_mult summable_geometric qn)
  have sS: "summable (\<lambda>k. f (Suc k))" by (rule iffD2[OF summable_Suc_iff sm])
  have "(\<Sum>k. f (Suc k)) \<le> (\<Sum>k. q * q^k)" by (intro suminf_le fS sS sg)
  moreover have "(\<Sum>k. q * q^k) = q * (\<Sum>k. q^k)"
    by (rule suminf_mult[OF summable_geometric[OF qn]])
  moreover have "(\<Sum>k. q^k) = 1 / (1 - q)" by (rule suminf_geometric[OF qn])
  ultimately have tail: "(\<Sum>k. f (Suc k)) \<le> q / (1 - q)" by simp
  have "(\<Sum>k. f (Suc k)) = suminf f - f 0" by (rule suminf_split_head[OF sm])
  hence "suminf f \<le> dterm r 32 + q / (1 - q)" using tail f0 by linarith
  thus "(\<Sum>k. dterm r (x * 2^(Suc (k + 4)))) \<le> dterm r 32 + exp (- 32) / (1 - exp (- 32))"
    by (simp only: f_fun q_def)
qed


subsection \<open>The dyadic sum on one period\<close>

lemma F_enclosure:
  fixes x :: real
  assumes "1 \<le> x" "x \<le> 2" "0 < r" "r \<le> 4"
  shows "dyadic_main r x + x^r * ((1/2)^r)^16 / (1 - (1/2)^r)
           - x^(Suc r) * ((1/2)^(Suc r))^16 / (1 - (1/2)^(Suc r))
         \<le> dyadic_F r x"
    and "dyadic_F r x \<le> dyadic_main r x + x^r * ((1/2)^r)^16 / (1 - (1/2)^r)
           + (dterm r 32 + exp (- 32) / (1 - exp (- 32)))"
proof -
  define g where "g k = dterm r (x * (1/2)^k)" for k :: nat
  define h where "h k = dterm r (x * 2^(Suc k))" for k :: nat
  have g_fun: "g = (\<lambda>k. dterm r (x * (1/2)^k))" by (rule ext) (rule g_def)
  have h_fun: "h = (\<lambda>k. dterm r (x * 2^(Suc k)))" by (rule ext) (rule h_def)
  have xpos: "0 < x" and x0: "0 \<le> x" using assms(1) by simp_all
  have sg: "summable g" unfolding g_fun by (rule summable_G[OF xpos assms(3)])
  have sh: "summable h" unfolding h_fun by (rule summable_H[OF xpos])
  have G: "dyadic_G r x = (\<Sum>k. g (k + 16)) + (\<Sum>i<16. g i)"
    unfolding dyadic_G_def g_fun[symmetric] by (rule suminf_split_initial_segment[OF sg])
  have H: "dyadic_H r x = (\<Sum>k. h (k + 4)) + (\<Sum>i<4. h i)"
    unfolding dyadic_H_def h_fun[symmetric] by (rule suminf_split_initial_segment[OF sh])
  have s16: "(\<Sum>i<16. g i) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9
      + g 10 + g 11 + g 12 + g 13 + g 14 + g 15"
    by (simp add: eval_nat_numeral)
  have s4: "(\<Sum>i<4. h i) = h 0 + h 1 + h 2 + h 3" by (simp add: eval_nat_numeral)
  have gv: "g 0 = dterm r x" "g 1 = dterm r (x / 2)" "g 2 = dterm r (x / 4)"
    "g 3 = dterm r (x / 8)" "g 4 = dterm r (x / 16)" "g 5 = dterm r (x / 32)"
    "g 6 = dterm r (x / 64)" "g 7 = dterm r (x / 128)" "g 8 = dterm r (x / 256)"
    "g 9 = dterm r (x / 512)" "g 10 = dterm r (x / 1024)" "g 11 = dterm r (x / 2048)"
    "g 12 = dterm r (x / 4096)" "g 13 = dterm r (x / 8192)" "g 14 = dterm r (x / 16384)"
    "g 15 = dterm r (x / 32768)"
    by (simp_all add: g_def power_one_over)
  have hv: "h 0 = dterm r (2 * x)" "h 1 = dterm r (4 * x)" "h 2 = dterm r (8 * x)"
    "h 3 = dterm r (16 * x)"
    by (simp_all add: h_def mult.commute)
  have main: "(\<Sum>i<16. g i) + (\<Sum>i<4. h i) = dyadic_main r x"
    unfolding s16 s4 gv hv dyadic_main_def by simp
  have gt1: "(\<Sum>k. g (k + 16)) \<le> x^r * ((1/2)^r)^16 / (1 - (1/2)^r)"
    unfolding g_def by (rule G_tail_bounds(1)[OF x0 assms(3)])
  have gt2: "x^r * ((1/2)^r)^16 / (1 - (1/2)^r)
      - x^(Suc r) * ((1/2)^(Suc r))^16 / (1 - (1/2)^(Suc r)) \<le> (\<Sum>k. g (k + 16))"
    unfolding g_def by (rule G_tail_bounds(2)[OF x0 assms(3)])
  have ht1: "0 \<le> (\<Sum>k. h (k + 4))"
    unfolding h_def by (rule H_tail_bounds(1)[OF assms(1,4)])
  have ht2: "(\<Sum>k. h (k + 4)) \<le> dterm r 32 + exp (- 32) / (1 - exp (- 32))"
    unfolding h_def by (rule H_tail_bounds(2)[OF assms(1,4)])
  have F: "dyadic_F r x = dyadic_main r x + (\<Sum>k. g (k + 16)) + (\<Sum>k. h (k + 4))"
    unfolding dyadic_F_def G H using main by simp
  show "dyadic_main r x + x^r * ((1/2)^r)^16 / (1 - (1/2)^r)
           - x^(Suc r) * ((1/2)^(Suc r))^16 / (1 - (1/2)^(Suc r))
         \<le> dyadic_F r x"
    unfolding F using gt2 ht1 by linarith
  show "dyadic_F r x \<le> dyadic_main r x + x^r * ((1/2)^r)^16 / (1 - (1/2)^r)
           + (dterm r 32 + exp (- 32) / (1 - exp (- 32)))"
    unfolding F using gt1 ht2 by linarith
qed

lemma abs_from_bounds:
  fixes F d g :: real
  assumes "(1 - d) * g / ln 2 \<le> F" "F \<le> (1 + d) * g / ln 2" "0 < g"
  shows "\<bar>F * ln 2 / g - 1\<bar> \<le> d"
proof -
  have L: "0 < ln (2::real)" by simp
  have a: "(1 - d) * g \<le> F * ln 2" using assms(1) L by (simp add: pos_divide_le_eq)
  have b: "F * ln 2 \<le> (1 + d) * g" using assms(2) L by (simp add: pos_le_divide_eq)
  have "1 - d \<le> F * ln 2 / g" using a assms(3) by (simp add: pos_le_divide_eq)
  moreover have "F * ln 2 / g \<le> 1 + d" using b assms(3) by (simp add: pos_divide_le_eq)
  ultimately show ?thesis by (simp add: abs_le_iff)
qed

text \<open>
  The bound for one \<open>r\<close>, from numerical facts: the enclosure \<open>lo \<le> \<dots> \<le> hi\<close>
  of the explicit part, and bounds \<open>eps\<close> and \<open>tau\<close> on the two remainders.
\<close>

lemma omega_bound:
  fixes x lo hi d gam c eps tau :: real
  assumes x: "1 \<le> x" "x \<le> 2" and r: "0 < r" "r \<le> 4"
    and cS: "((1/2)^r)^16 / (1 - (1/2)^r) = c"
    and cE: "2^(Suc r) * (((1/2)^(Suc r))^16 / (1 - (1/2)^(Suc r))) \<le> eps"
    and cT: "dterm r 32 + exp (- 32) / (1 - exp (- 32)) \<le> tau"
    and lo: "lo \<le> dyadic_main r x + x^r * c"
    and hi: "dyadic_main r x + x^r * c \<le> hi"
    and nlo: "(1 - d) * gam / ln 2 \<le> lo - eps"
    and nhi: "hi + tau \<le> (1 + d) * gam / ln 2"
    and gam: "0 < gam"
  shows "\<bar>dyadic_F r x * ln 2 / gam - 1\<bar> \<le> d"
proof -
  define A where "A = ((1/2 :: real)^(Suc r))^16 / (1 - (1/2)^(Suc r))"
  note E = F_enclosure[OF x r]
  have "x^r * (((1/2)^r)^16 / (1 - (1/2)^r)) = x^r * c" by (simp only: cS)
  hence S: "x^r * ((1/2)^r)^16 / (1 - (1/2)^r) = x^r * c" by (simp only: times_divide_eq_right)
  have A0: "0 \<le> A"
  proof -
    have "(1/2 :: real)^(Suc r) < 1" by (rule half_power_less_one) simp
    thus ?thesis unfolding A_def by (intro divide_nonneg_nonneg) auto
  qed
  have "x^(Suc r) \<le> 2^(Suc r)" using x by (intro power_mono) auto
  hence "x^(Suc r) * A \<le> 2^(Suc r) * A" using A0 by (intro mult_right_mono)
  moreover have "2^(Suc r) * A \<le> eps" unfolding A_def by (rule cE)
  ultimately have "x^(Suc r) * A \<le> eps" by (rule order_trans)
  hence D: "x^(Suc r) * ((1/2)^(Suc r))^16 / (1 - (1/2)^(Suc r)) \<le> eps"
    unfolding A_def by (simp only: times_divide_eq_right)
  have "lo - eps \<le> dyadic_F r x" using E(1) S D lo by linarith
  hence a: "(1 - d) * gam / ln 2 \<le> dyadic_F r x" using nlo by linarith
  have "dyadic_F r x \<le> hi + tau" using E(2) S cT hi by linarith
  hence b: "dyadic_F r x \<le> (1 + d) * gam / ln 2" using nhi by linarith
  show ?thesis by (rule abs_from_bounds[OF a b gam])
qed


subsection \<open>The four bounds\<close>

lemma omega_1:
  assumes "0 < lam"
  shows "\<bar>dyadic_F 1 lam * ln 2 / 1 - 1\<bar> \<le> 9.9 / 10^6"
proof -
  obtain x where x: "1 \<le> x" "x \<le> 2" and eq: "dyadic_F 1 lam = dyadic_F 1 x"
    using dyadic_F_reduce[OF assms, of 1] by auto
  have r: "(0::nat) < 1" "(1::nat) \<le> 4" by simp_all
  have cS: "((1/2 :: real)^1)^16 / (1 - (1/2)^1) = 1 / 32768" by (simp add: power_one_over)
  have cE: "2^(Suc 1) * (((1/2 :: real)^(Suc 1))^16 / (1 - (1/2)^(Suc 1))) \<le> 1.25 / 10^9"
    by (simp add: power_one_over)
  have cT: "dterm 1 32 + exp (- 32) / (1 - exp (- 32)) \<le> (5 / 10^13 :: real)"
    unfolding dterm_def power_one_right by (approximation 60)
  have lo: "1.442680760 \<le> dyadic_main 1 x + x^1 * (1 / 32768)"
    using main1_lower[OF x] by simp
  have hi: "dyadic_main 1 x + x^1 * (1 / 32768) \<le> 1.442709323"
    using main1_upper[OF x] by simp
  have nlo: "(1 - 9.9 / 10^6) * 1 / ln 2 \<le> (1.442680760 - 1.25 / 10^9 :: real)"
    by (approximation 60)
  have nhi: "(1.442709323 + 5 / 10^13 :: real) \<le> (1 + 9.9 / 10^6) * 1 / ln 2"
    by (approximation 60)
  have "\<bar>dyadic_F 1 x * ln 2 / 1 - 1\<bar> \<le> 9.9 / 10^6"
    by (rule omega_bound[OF x r cS cE cT lo hi nlo nhi]) simp
  thus ?thesis by (simp only: eq)
qed

lemma omega_2:
  assumes "0 < lam"
  shows "\<bar>dyadic_F 2 lam * ln 2 / 1 - 1\<bar> \<le> 9.02 / 10^5"
proof -
  obtain x where x: "1 \<le> x" "x \<le> 2" and eq: "dyadic_F 2 lam = dyadic_F 2 x"
    using dyadic_F_reduce[OF assms, of 2] by auto
  have r: "(0::nat) < 2" "(2::nat) \<le> 4" by simp_all
  have cS: "((1/2 :: real)^2)^16 / (1 - (1/2)^2) = 1 / 3221225472"
    by (simp add: power_one_over)
  have cE: "2^(Suc 2) * (((1/2 :: real)^(Suc 2))^16 / (1 - (1/2)^(Suc 2))) \<le> 1 / 10^13"
    by (simp add: power_one_over)
  have cT: "dterm 2 32 + exp (- 32) / (1 - exp (- 32)) \<le> (2 / 10^11 :: real)"
    unfolding dterm_def by (approximation 60)
  have lo: "1.44256491 \<le> dyadic_main 2 x + x^2 * (1 / 3221225472)"
    using main2_lower[OF x] by simp
  have hi: "dyadic_main 2 x + x^2 * (1 / 3221225472) \<le> 1.44282517"
    using main2_upper[OF x] by simp
  have nlo: "(1 - 9.02 / 10^5) * 1 / ln 2 \<le> (1.44256491 - 1 / 10^13 :: real)"
    by (approximation 60)
  have nhi: "(1.44282517 + 2 / 10^11 :: real) \<le> (1 + 9.02 / 10^5) * 1 / ln 2"
    by (approximation 60)
  have "\<bar>dyadic_F 2 x * ln 2 / 1 - 1\<bar> \<le> 9.02 / 10^5"
    by (rule omega_bound[OF x r cS cE cT lo hi nlo nhi]) simp
  thus ?thesis by (simp only: eq)
qed

lemma omega_3:
  assumes "0 < lam"
  shows "\<bar>dyadic_F 3 lam * ln 2 / 2 - 1\<bar> \<le> 4.19 / 10^4"
proof -
  obtain x where x: "1 \<le> x" "x \<le> 2" and eq: "dyadic_F 3 lam = dyadic_F 3 x"
    using dyadic_F_reduce[OF assms, of 3] by auto
  have r: "(0::nat) < 3" "(3::nat) \<le> 4" by simp_all
  have cS: "((1/2 :: real)^3)^16 / (1 - (1/2)^3) = 1 / 246290604621824"
    by (simp add: power_one_over)
  have cE: "2^(Suc 3) * (((1/2 :: real)^(Suc 3))^16 / (1 - (1/2)^(Suc 3))) \<le> 1 / 10^17"
    by (simp add: power_one_over)
  have cT: "dterm 3 32 + exp (- 32) / (1 - exp (- 32)) \<le> (5 / 10^10 :: real)"
    unfolding dterm_def by (approximation 60)
  have lo: "2.8841812 \<le> dyadic_main 3 x + x^3 * (1 / 246290604621824)"
    using main3_lower[OF x] by simp
  have hi: "dyadic_main 3 x + x^3 * (1 / 246290604621824) \<le> 2.886599"
    using main3_upper[OF x] by simp
  have nlo: "(1 - 4.19 / 10^4) * 2 / ln 2 \<le> (2.8841812 - 1 / 10^17 :: real)"
    by (approximation 60)
  have nhi: "(2.886599 + 5 / 10^10 :: real) \<le> (1 + 4.19 / 10^4) * 2 / ln 2"
    by (approximation 60)
  show ?thesis unfolding eq
    by (rule omega_bound[OF x r cS cE cT lo hi nlo nhi]) simp
qed

lemma omega_4:
  assumes "0 < lam"
  shows "\<bar>dyadic_F 4 lam * ln 2 / 6 - 1\<bar> \<le> 1.34 / 10^3"
proof -
  obtain x where x: "1 \<le> x" "x \<le> 2" and eq: "dyadic_F 4 lam = dyadic_F 4 x"
    using dyadic_F_reduce[OF assms, of 4] by auto
  have r: "(0::nat) < 4" "(4::nat) \<le> 4" by simp_all
  have cS: "((1/2 :: real)^4)^16 / (1 - (1/2)^4) = 1 / 17293822569102704640"
    by (simp add: power_one_over)
  have cE: "2^(Suc 4) * (((1/2 :: real)^(Suc 4))^16 / (1 - (1/2)^(Suc 4))) \<le> 1 / 10^20"
    by (simp add: power_one_over)
  have cT: "dterm 4 32 + exp (- 32) / (1 - exp (- 32)) \<le> (2 / 10^8 :: real)"
    unfolding dterm_def by (approximation 60)
  have lo: "8.644571 \<le> dyadic_main 4 x + x^4 * (1 / 17293822569102704640)"
    using main4_lower[OF x] by simp
  have hi: "dyadic_main 4 x + x^4 * (1 / 17293822569102704640) \<le> 8.667769"
    using main4_upper[OF x] by simp
  have nlo: "(1 - 1.34 / 10^3) * 6 / ln 2 \<le> (8.644571 - 1 / 10^20 :: real)"
    by (approximation 60)
  have nhi: "(8.667769 + 2 / 10^8 :: real) \<le> (1 + 1.34 / 10^3) * 6 / ln 2"
    by (approximation 60)
  show ?thesis unfolding eq
    by (rule omega_bound[OF x r cS cE cT lo hi nlo nhi]) simp
qed

text \<open>The numerical part of Lemma 5.\<close>

theorem dyadic_sum_bounds_holds: "dyadic_sum_bounds"
  unfolding dyadic_sum_bounds_def
proof (intro allI impI conjI)
  fix lam :: real
  assume lam: "0 < lam"
  show "\<bar>dyadic_F 1 lam * ln 2 - 1\<bar> \<le> 9.9 / 10^6" using omega_1[OF lam] by simp
  show "\<bar>dyadic_F 2 lam * ln 2 - 1\<bar> \<le> 9.02 / 10^5" using omega_2[OF lam] by simp
  show "\<bar>dyadic_F 3 lam * ln 2 / 2 - 1\<bar> \<le> 4.19 / 10^4" by (rule omega_3[OF lam])
  show "\<bar>dyadic_F 4 lam * ln 2 / 6 - 1\<bar> \<le> 1.34 / 10^3" by (rule omega_4[OF lam])
qed

end
