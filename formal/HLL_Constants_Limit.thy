section \<open>Corollary 1, second part: the constants at large loads\<close>

text \<open>
  The second part of Corollary 1 of the paper: as \<open>n / m \<rightarrow> \<infinity>\<close> with
  \<open>m \<ge> 16\<close>, the upper limits of \<open>\<bar>2 ln 2 \<cdot> \<mu> - 1\<bar>\<close> and of
  \<open>\<bar>\<beta>\<^sup>2 / (3 ln 2 - 1) - 1\<bar>\<close> are at most \<open>10\<^sup>-\<^sup>5\<close> and \<open>3 \<cdot> 10\<^sup>-\<^sup>4\<close>.

  The proof follows the paper. The two series for the moments differ
  from the dyadic sums \<open>F\<^sub>1\<close> and \<open>F\<^sub>2\<close> by the missing part \<open>H\<^sub>r\<close> and by a
  term of order \<open>1 / n\<close>, and both are at most a constant divided by the
  load. Lemma 5 then bounds \<open>F\<^sub>1\<close> and \<open>F\<^sub>2\<close>. The bounds are explicit, so the
  result is proved in a stronger form first: the two inequalities hold
  at every load \<open>n / m \<ge> 2 \<cdot> 10\<^sup>7\<close>, not only in the limit.
\<close>

theory HLL_Constants_Limit
  imports HLL_Corollaries HLL_Lemma5
begin

subsection \<open>The missing part of the dyadic sum\<close>

text \<open>\<open>H\<^sub>r(\<lambda>) \<le> (r + 1)! / \<lambda>\<close>, so \<open>H\<^sub>r(\<lambda>) \<rightarrow> 0\<close> as \<open>\<lambda> \<rightarrow> \<infinity>\<close>.\<close>

lemma dyadic_H_le_inverse:
  assumes "0 < lam"
  shows "dyadic_H r lam \<le> fact (Suc r) / lam"
proof -
  define C where "C = (fact (Suc r) :: real)"
  have sg: "summable (\<lambda>k. C / (2 * lam) * (1/2)^k)"
    by (intro summable_mult summable_geometric) simp
  have le: "dterm r (lam * 2^(Suc k)) \<le> C / (2 * lam) * (1/2)^k" for k
  proof -
    have pos: "0 < lam * 2^(Suc k)" using assms by simp
    have "dterm r (lam * 2^(Suc k)) \<le> C / (lam * 2^(Suc k))"
      unfolding C_def by (rule dterm_le_inverse[OF pos])
    also have "C / (lam * 2^(Suc k)) = C / (2 * lam) * (1/2)^k"
      by (simp add: power_one_over)
    finally show ?thesis .
  qed
  have "dyadic_H r lam \<le> (\<Sum>k. C / (2 * lam) * (1/2)^k)"
    unfolding dyadic_H_def by (intro suminf_le le summable_H[OF assms] sg)
  also have "\<dots> = C / (2 * lam) * (\<Sum>k. (1/2)^k)"
    by (rule suminf_mult) (rule summable_geometric, simp)
  also have "(\<Sum>k. (1/2 :: real)^k) = 2" using suminf_geometric[of "1/2 :: real"] by simp
  finally show ?thesis using assms by (simp add: C_def)
qed


subsection \<open>The two series against the dyadic sums\<close>

text \<open>
  For \<open>m \<ge> 16\<close> the series for the first two moments are below \<open>F\<^sub>1\<close> and
  \<open>F\<^sub>2\<close> by at most a constant divided by the load \<open>\<lambda> = n / m\<close>. The
  constant collects the missing part \<open>H\<^sub>r \<le> (r + 1)! / \<lambda>\<close> and the term
  \<open>(8/15) F\<^sub>r\<^sub>+\<^sub>2 / n\<close> of Lemma 6, in which \<open>n \<ge> 16 \<lambda>\<close>.
\<close>

lemma occ_sum_near_F:
  assumes "0 < n" "16 \<le> m"
  defines "lam \<equiv> real n / real m"
  shows "occ_sum 1 n m \<le> dyadic_F 1 lam"
    and "dyadic_F 1 lam - 2.1 / lam \<le> occ_sum 1 n m"
    and "occ_sum 2 n m \<le> dyadic_F 2 lam"
    and "dyadic_F 2 lam - 6.29 / lam \<le> occ_sum 2 n m"
proof -
  have m_pos: "0 < real m" using assms(2) by simp
  have n_pos: "0 < real n" using assms(1) by simp
  have lam: "0 < lam" unfolding lam_def using m_pos n_pos by simp
  note F = dyadic_bounds_at[OF dyadic_sum_bounds_holds lam]
  have one: "(0::nat) < 1" and three: "(1::nat) + 2 = 3" by simp_all
  have two: "(0::nat) < 2" and four: "(2::nat) + 2 = 4" by simp_all
  note occ1 = occ_sum_bounds[OF assms(1,2) one, folded lam_def, unfolded three]
  note occ2 = occ_sum_bounds[OF assms(1,2) two, folded lam_def, unfolded four]
  have n16: "16 * lam \<le> real n"
  proof -
    have "real n = lam * real m" unfolding lam_def using m_pos by simp
    moreover have "lam * 16 \<le> lam * real m" using assms(2) lam by (intro mult_left_mono) auto
    ultimately show ?thesis by (simp add: mult.commute)
  qed
  have inv: "1 / real n \<le> 1 / (16 * lam)" by (rule frac_le) (use n16 lam in auto)
  have rest: "(8/15) / real n * X \<le> (8/15) * b / 16 / lam" if "X \<le> b" "0 \<le> b" for X b :: real
  proof -
    have "(8/15) / real n * X = ((8/15) * X) * (1 / real n)" by simp
    also have "\<dots> \<le> ((8/15) * b) * (1 / (16 * lam))"
    proof (rule mult_mono)
      show "(8/15) * X \<le> (8/15) * b" using that(1) by simp
      show "1 / real n \<le> 1 / (16 * lam)" by (rule inv)
      show "0 \<le> (8/15) * b" using that(2) by simp
      show "0 \<le> 1 / real n" by simp
    qed
    also have "\<dots> = (8/15) * b / 16 / lam" by simp
    finally show ?thesis .
  qed
  have H1: "dyadic_H 1 lam \<le> 2 / lam" using dyadic_H_le_inverse[OF lam, of 1] by simp
  have H2: "dyadic_H 2 lam \<le> 6 / lam"
    using dyadic_H_le_inverse[OF lam, of 2] by (simp add: fact_numeral)
  have B3: "(8/15) * (2 * (1 + 4.19 / 10^4) / ln 2) / 16 \<le> (0.1 :: real)" by (approximation 40)
  have B4: "(8/15) * (6 * (1 + 1.34 / 10^3) / ln 2) / 16 \<le> (0.29 :: real)" by (approximation 40)
  have c3: "(8/15) / real n * dyadic_F 3 lam \<le> 0.1 / lam"
  proof -
    have "(8/15) / real n * dyadic_F 3 lam \<le> (8/15) * (2 * (1 + 4.19 / 10^4) / ln 2) / 16 / lam"
      by (rule rest[OF F(5)]) simp
    also have "\<dots> \<le> 0.1 / lam" by (rule divide_right_mono[OF B3]) (use lam in simp)
    finally show ?thesis .
  qed
  have c4: "(8/15) / real n * dyadic_F 4 lam \<le> 0.29 / lam"
  proof -
    have "(8/15) / real n * dyadic_F 4 lam \<le> (8/15) * (6 * (1 + 1.34 / 10^3) / ln 2) / 16 / lam"
      by (rule rest[OF F(6)]) simp
    also have "\<dots> \<le> 0.29 / lam" by (rule divide_right_mono[OF B4]) (use lam in simp)
    finally show ?thesis .
  qed
  have split: "F - (a + b) / lam \<le> S" if "F - h - c \<le> S" "h \<le> a / lam" "c \<le> b / lam"
    for F S h c a b :: real
  proof -
    have "(a + b) / lam = a / lam + b / lam" by (rule add_divide_distrib)
    thus ?thesis using that by linarith
  qed
  show "occ_sum 1 n m \<le> dyadic_F 1 lam" by (rule occ1(1))
  show "occ_sum 2 n m \<le> dyadic_F 2 lam" by (rule occ2(1))
  have "dyadic_F 1 lam - (2 + 0.1) / lam \<le> occ_sum 1 n m" by (rule split[OF occ1(2) H1 c3])
  thus "dyadic_F 1 lam - 2.1 / lam \<le> occ_sum 1 n m" by simp
  have "dyadic_F 2 lam - (6 + 0.29) / lam \<le> occ_sum 2 n m" by (rule split[OF occ2(2) H2 c4])
  thus "dyadic_F 2 lam - 6.29 / lam \<le> occ_sum 2 n m" by simp
qed

lemma abs_le_from:
  fixes x e :: real
  assumes "1 - e \<le> x" "x \<le> 1 + e"
  shows "\<bar>x - 1\<bar> \<le> e"
  using assms by linarith


context hll
begin

subsection \<open>The moments against the dyadic sums\<close>

text \<open>
  The two limits in the proof of Corollary 1, with a rate:
  \<open>\<mu> - F\<^sub>1(\<lambda>) / 2 \<rightarrow> 0\<close> and \<open>E[Y\<^sup>2] - 3 F\<^sub>2(\<lambda>) / 4 \<rightarrow> 0\<close> as \<open>\<lambda> \<rightarrow> \<infinity>\<close>.
\<close>

lemma mu_near_F:
  assumes "16 \<le> m"
  shows "mu \<le> dyadic_F 1 lam / 2"
    and "dyadic_F 1 lam / 2 - 1.05 / lam \<le> mu"
proof -
  note N = occ_sum_near_F[OF n_pos assms, folded lam_def]
  have half: "F / 2 - 1.05 / lam \<le> (1/2) * S" if "F - 2.1 / lam \<le> S" for F S :: real
  proof -
    define t where "t = 2.1 / lam"
    have e: "1.05 / lam = t / 2" unfolding t_def by simp
    have "F - t \<le> S" using that unfolding t_def .
    hence "F / 2 - t / 2 \<le> (1/2) * S" by simp
    thus ?thesis by (simp only: e)
  qed
  show "mu \<le> dyadic_F 1 lam / 2" unfolding mu_series using N(1) by simp
  show "dyadic_F 1 lam / 2 - 1.05 / lam \<le> mu" unfolding mu_series by (rule half[OF N(2)])
qed

lemma second_moment_near_F:
  assumes "16 \<le> m"
  shows "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (Y 0 \<omega>)^2) \<le> 3 * dyadic_F 2 lam / 4"
    and "3 * dyadic_F 2 lam / 4 - 4.72 / lam
       \<le> measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (Y 0 \<omega>)^2)"
proof -
  note N = occ_sum_near_F[OF n_pos assms, folded lam_def]
  have lam: "0 < lam" unfolding lam_def using n_pos m_pos by simp
  have q: "3 * F / 4 - 4.72 / lam \<le> (3/4) * S" if "F - 6.29 / lam \<le> S" for F S :: real
  proof -
    define t where "t = 6.29 / lam"
    have "(3/4) * t = 4.7175 / lam" unfolding t_def by simp
    moreover have "4.7175 / lam \<le> 4.72 / lam" by (rule divide_right_mono) (use lam in simp_all)
    ultimately have e: "(3/4) * t \<le> 4.72 / lam" by simp
    have "F - t \<le> S" using that unfolding t_def .
    hence "3 * F / 4 - (3/4) * t \<le> (3/4) * S" by simp
    thus ?thesis using e by linarith
  qed
  show "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (Y 0 \<omega>)^2) \<le> 3 * dyadic_F 2 lam / 4"
    unfolding second_moment_series using N(3) by simp
  show "3 * dyadic_F 2 lam / 4 - 4.72 / lam \<le> measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (Y 0 \<omega>)^2)"
    unfolding second_moment_series by (rule q[OF N(4)])
qed

text \<open>The variance constant in terms of the two series.\<close>

lemma beta2_series: "beta2 = 3 * occ_sum 2 n m / (occ_sum 1 n m)^2 - 1"
proof -
  have s: "sigma2 = (3/4) * occ_sum 2 n m - mu^2"
    using sigma2_eq_moments second_moment_series by simp
  have A: "0 < occ_sum 1 n m" using mu_pos mu_series by simp
  have gen: "((3/4) * B - ((1/2) * A)^2) / ((1/2) * A)^2 = 3 * B / A^2 - 1" if "0 < A"
    for A B :: real
    using that by (simp add: field_simps power2_eq_square)
  have "beta2 = ((3/4) * occ_sum 2 n m - ((1/2) * occ_sum 1 n m)^2) / ((1/2) * occ_sum 1 n m)^2"
    unfolding beta2_def s by (simp only: mu_series)
  thus ?thesis by (simp only: gen[OF A])
qed


subsection \<open>The constants at large loads\<close>

text \<open>
  At every load \<open>n / m \<ge> 2 \<cdot> 10\<^sup>7\<close> with \<open>m \<ge> 16\<close>, the mean \<open>\<mu>\<close> is within a
  relative \<open>10\<^sup>-\<^sup>5\<close> of \<open>1 / (2 ln 2)\<close> and the variance constant \<open>\<beta>\<^sup>2\<close> is within
  a relative \<open>3 \<cdot> 10\<^sup>-\<^sup>4\<close> of \<open>3 ln 2 - 1\<close>.
\<close>

theorem constants_large_load:
  assumes "16 \<le> m" "2 * 10^7 * m \<le> n"
  shows "\<bar>2 * ln 2 * mu - 1\<bar> \<le> 1 / 10^5"
    and "\<bar>beta2 / (3 * ln 2 - 1) - 1\<bar> \<le> 3 / 10^4"
proof -
  define A where "A = occ_sum 1 n m"
  define B where "B = occ_sum 2 n m"
  define L where "L = ln (2::real)"
  have L: "0 < L" unfolding L_def by simp
  have m_pos': "0 < real m" using m_pos by simp
  have "real (2 * 10^7 * m) \<le> real n" using assms(2) by (rule of_nat_mono)
  hence "2 * 10^7 * real m \<le> real n" by simp
  hence big: "2 * 10^7 \<le> lam" unfolding lam_def using m_pos' by (simp add: pos_le_divide_eq)
  hence lam: "0 < lam" by simp
  note N = occ_sum_near_F[OF n_pos assms(1), folded lam_def A_def B_def]
  note F = dyadic_bounds_at[OF dyadic_sum_bounds_holds lam, folded L_def]

  have e1: "2.1 / lam \<le> (1 / 10^7) / L"
  proof -
    have "2.1 / lam \<le> 2.1 / (2 * 10^7)" by (rule frac_le) (use big in auto)
    also have "\<dots> \<le> (1 / 10^7) / L" unfolding L_def by (approximation 30)
    finally show ?thesis .
  qed
  have e2: "6.29 / lam \<le> (8 / 10^7) / L"
  proof -
    have "6.29 / lam \<le> 6.29 / (2 * 10^7)" by (rule frac_le) (use big in auto)
    also have "\<dots> \<le> (8 / 10^7) / L" unfolding L_def by (approximation 30)
    finally show ?thesis .
  qed

  have A_hi: "A \<le> (1 + 1 / 10^5) / L"
  proof -
    have "A \<le> dyadic_F 1 lam" by (rule N(1))
    also have "\<dots> \<le> (1 + 9.9 / 10^6) / L" by (rule F(2))
    also have "\<dots> \<le> (1 + 1 / 10^5) / L" by (rule divide_right_mono) (use L in simp_all)
    finally show ?thesis .
  qed
  have A_lo: "(1 - 1 / 10^5) / L \<le> A"
  proof -
    have "(1 - 1 / 10^5) / L = (1 - 9.9 / 10^6) / L - (1 / 10^7) / L"
      using L by (simp add: field_simps)
    also have "\<dots> \<le> dyadic_F 1 lam - 2.1 / lam" by (rule diff_mono[OF F(1) e1])
    also have "\<dots> \<le> A" by (rule N(2))
    finally show ?thesis .
  qed
  have B_hi: "B \<le> (1 + 9.02 / 10^5) / L"
    by (rule order_trans[OF N(3) F(4)])
  have B_lo: "(1 - 9.1 / 10^5) / L \<le> B"
  proof -
    have "(1 - 9.1 / 10^5) / L = (1 - 9.02 / 10^5) / L - (8 / 10^7) / L"
      using L by (simp add: field_simps)
    also have "\<dots> \<le> dyadic_F 2 lam - 6.29 / lam" by (rule diff_mono[OF F(3) e2])
    also have "\<dots> \<le> B" by (rule N(4))
    finally show ?thesis .
  qed

  have LA: "1 - 1 / 10^5 \<le> L * A" "L * A \<le> 1 + 1 / 10^5"
    using A_hi A_lo L by (simp_all add: pos_le_divide_eq pos_divide_le_eq mult.commute)
  have "2 * ln 2 * mu = L * A" by (simp add: mu_series A_def L_def)
  thus "\<bar>2 * ln 2 * mu - 1\<bar> \<le> 1 / 10^5" using abs_le_from[OF LA] by simp

  define D where "D = 3 * ln (2::real) - 1"
  have D: "0 < D" unfolding D_def by (approximation 20)
  have lo_pos: "0 < (1 - 1 / 10^5) / L" using L by simp
  have A_pos: "0 < A" using lo_pos A_lo by linarith
  have B_pos: "0 \<le> B"
  proof -
    have "0 \<le> (1 - 9.1 / 10^5) / L" using L by simp
    thus ?thesis using B_lo by linarith
  qed
  have b: "beta2 = 3 * B / A^2 - 1" unfolding A_def B_def by (rule beta2_series)
  have up: "3 * B / A^2 \<le> 1 + D * (1 + 3 / 10^4)"
  proof -
    have "3 * B / A^2 \<le> 3 * ((1 + 9.02 / 10^5) / L) / ((1 - 1 / 10^5) / L)^2"
    proof (rule frac_le)
      show "0 \<le> 3 * ((1 + 9.02 / 10^5) / L)" using L by simp
      show "3 * B \<le> 3 * ((1 + 9.02 / 10^5) / L)" using B_hi by simp
      show "0 < ((1 - 1 / 10^5) / L)^2" using lo_pos by simp
      show "((1 - 1 / 10^5) / L)^2 \<le> A^2" by (rule power_mono[OF A_lo]) (use lo_pos in simp)
    qed
    also have "\<dots> \<le> 1 + D * (1 + 3 / 10^4)" unfolding L_def D_def by (approximation 40)
    finally show ?thesis .
  qed
  have dn: "1 + D * (1 - 3 / 10^4) \<le> 3 * B / A^2"
  proof -
    have "1 + D * (1 - 3 / 10^4) \<le> 3 * ((1 - 9.1 / 10^5) / L) / ((1 + 1 / 10^5) / L)^2"
      unfolding L_def D_def by (approximation 40)
    also have "\<dots> \<le> 3 * B / A^2"
    proof (rule frac_le)
      show "0 \<le> 3 * B" using B_pos by simp
      show "3 * ((1 - 9.1 / 10^5) / L) \<le> 3 * B" using B_lo by simp
      show "0 < A^2" using A_pos by simp
      show "A^2 \<le> ((1 + 1 / 10^5) / L)^2" by (rule power_mono[OF A_hi]) (use A_pos in simp)
    qed
    finally show ?thesis .
  qed
  have "D * (1 - 3 / 10^4) \<le> beta2" "beta2 \<le> D * (1 + 3 / 10^4)"
    unfolding b using up dn by simp_all
  hence "1 - 3 / 10^4 \<le> beta2 / D" "beta2 / D \<le> 1 + 3 / 10^4"
    using D by (simp_all add: pos_le_divide_eq pos_divide_le_eq mult.commute)
  hence "\<bar>beta2 / D - 1\<bar> \<le> 3 / 10^4" by (rule abs_le_from)
  thus "\<bar>beta2 / (3 * ln 2 - 1) - 1\<bar> \<le> 3 / 10^4" by (simp only: D_def)
qed

end


subsection \<open>The upper limits\<close>

text \<open>
  The second part of Corollary 1 as stated in the paper: along every
  sequence of pairs \<open>(n, m)\<close> with \<open>m \<ge> 16\<close> and \<open>n / m \<rightarrow> \<infinity>\<close>, the two upper
  limits are at most \<open>10\<^sup>-\<^sup>5\<close> and \<open>3 \<cdot> 10\<^sup>-\<^sup>4\<close>.
\<close>

theorem raw_constants_limsup:
  fixes N M :: "nat \<Rightarrow> nat"
  assumes M: "\<And>k. 16 \<le> M k"
    and lim: "filterlim (\<lambda>k. real (N k) / real (M k)) at_top sequentially"
  shows "limsup (\<lambda>k. ereal \<bar>2 * ln 2 * hll.mu (N k) (M k) - 1\<bar>) \<le> ereal (1 / 10^5)"
    and "limsup (\<lambda>k. ereal \<bar>hll.beta2 (N k) (M k) / (3 * ln 2 - 1) - 1\<bar>) \<le> ereal (3 / 10^4)"
proof -
  have ev: "\<forall>\<^sub>F k in sequentially. 2 * 10^7 \<le> real (N k) / real (M k)"
    using lim by (simp add: filterlim_at_top)
  have big: "hll (N k) (M k) \<and> 2 * 10^7 * M k \<le> N k"
    if "2 * 10^7 \<le> real (N k) / real (M k)" for k
  proof -
    have Mk: "0 < M k" using M[of k] by simp
    hence "2 * 10^7 * real (M k) \<le> real (N k)" using that by (simp add: pos_le_divide_eq)
    hence "real (2 * 10^7 * M k) \<le> real (N k)" by simp
    hence le: "2 * 10^7 * M k \<le> N k" by (simp only: of_nat_le_iff)
    hence "0 < N k" using Mk by simp
    hence "hll (N k) (M k)" using Mk by unfold_locales
    thus ?thesis using le by simp
  qed
  have ev1: "\<forall>\<^sub>F k in sequentially.
      ereal \<bar>2 * ln 2 * hll.mu (N k) (M k) - 1\<bar> \<le> ereal (1 / 10^5)"
    using ev
  proof eventually_elim
    case (elim k)
    from big[OF elim] have h: "hll (N k) (M k)" and le: "2 * 10^7 * M k \<le> N k" by simp_all
    show ?case using hll.constants_large_load(1)[OF h M le] by simp
  qed
  have ev2: "\<forall>\<^sub>F k in sequentially.
      ereal \<bar>hll.beta2 (N k) (M k) / (3 * ln 2 - 1) - 1\<bar> \<le> ereal (3 / 10^4)"
    using ev
  proof eventually_elim
    case (elim k)
    from big[OF elim] have h: "hll (N k) (M k)" and le: "2 * 10^7 * M k \<le> N k" by simp_all
    show ?case using hll.constants_large_load(2)[OF h M le] by simp
  qed
  show "limsup (\<lambda>k. ereal \<bar>2 * ln 2 * hll.mu (N k) (M k) - 1\<bar>) \<le> ereal (1 / 10^5)"
    by (rule Limsup_bounded[OF ev1])
  show "limsup (\<lambda>k. ereal \<bar>hll.beta2 (N k) (M k) / (3 * ln 2 - 1) - 1\<bar>) \<le> ereal (3 / 10^4)"
    by (rule Limsup_bounded[OF ev2])
qed

end
