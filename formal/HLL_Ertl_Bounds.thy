section \<open>Ertl's estimator: explicit bounds for \<open>n \<ge> 8 m\<close>\<close>

text \<open>
  For at least eight items per register everything about Ertl's
  estimator becomes explicit. This theory proves:

  \<^item> the bounds \<open>\<beta>\<^sub>E\<^sup>2 \<le> 1.0798\<close> and \<open>\<kappa>\<^sub>E \<le> 1.00063\<close> on the constants of
    Theorem 4 at every real load \<open>\<lambda> \<ge> 8\<close> (the part of Lemma 10 (b) of the
    paper that is proved by hand), and with them the overestimation bound
    of Corollary 3 (c) for \<open>n \<ge> 8 m\<close>;
  \<^item> the underestimation bound of Corollary 4, for \<open>n \<ge> 8 m\<close>;
  \<^item> the two-sided bound about \<open>n\<close> of Corollary 5, for \<open>n \<ge> 8 m\<close>.

  Corollary 3 (c) is stated in the paper for \<open>n \<ge> 5 m\<close>; the range
  \<open>5 m \<le> n < 8 m\<close> rests on an interval computation, which is carried out
  in the theory \<open>HLL_Ertl_Uniform\<close>. Corollary 5 does not need it.
\<close>

theory HLL_Ertl_Bounds
  imports HLL_Ertl HLL_Lemma5
begin

subsection \<open>The missing part of the dyadic sum at large loads\<close>

text \<open>The bound of \<open>dyadic_H_le\<close> for an arbitrary threshold \<open>l\<^sub>0 \<ge> 5\<close> of the load.\<close>

lemma dyadic_H_le_from:
  assumes r: "r = 1 \<or> r = 2" and l0: "5 \<le> l0" and l: "l0 \<le> lam"
  shows "dyadic_H r lam
       \<le> dterm r (2 * l0) + dterm r (4 * l0) + exp (- (4 * l0)) / (1 - exp (- (4 * l0)))"
proof -
  define f where "f k = dterm r (lam * 2^(Suc k))" for k :: nat
  have lam: "0 < lam" using l0 l by simp
  have r2: "r \<le> 2" using r by auto
  have sm: "summable f" unfolding f_def by (rule summable_H[OF lam])
  have split: "suminf f = (\<Sum>k. f (k + 2)) + (\<Sum>i<2. f i)"
    by (rule suminf_split_initial_segment[OF sm])
  have head: "(\<Sum>i<2. f i) \<le> dterm r (2 * l0) + dterm r (4 * l0)"
  proof -
    have "{..<2::nat} = {0, 1}" by auto
    hence "(\<Sum>i<2. f i) = f 0 + f 1" by simp
    moreover have "f 0 \<le> dterm r (2 * l0)"
      unfolding f_def by (rule dterm_antimono) (use r l0 l in auto)
    moreover have "f 1 \<le> dterm r (4 * l0)"
      unfolding f_def by (rule dterm_antimono) (use r l0 l in auto)
    ultimately show ?thesis by simp
  qed
  define q where "q = exp (- (4 * l0))"
  have q0: "0 < q" and q1: "q < 1" unfolding q_def using l0 by simp_all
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
      have "8 * l0 * (real k + 1) \<le> 8 * l0 * 2^k"
        using k2 l0 by (intro mult_left_mono) auto
      also have "\<dots> \<le> 8 * lam * 2^k" using l by (intro mult_right_mono mult_left_mono) auto
      also have "\<dots> = u" by (simp add: u_def power_add)
      finally have big: "8 * l0 * (real k + 1) \<le> u" .
      have "40 * 1 \<le> 8 * l0 * (real k + 1)"
        using l0 by (intro mult_mono) auto
      hence u40: "40 \<le> u" using big by simp
      have "f (k + 2) = dterm r u" by (simp add: f_def u_def)
      also have "\<dots> \<le> exp (- u / 2)" by (rule dterm_le_exp_half[OF r2 u40])
      also have "\<dots> \<le> exp (- (4 * l0) * (real k + 1))" using big by simp
      also have "\<dots> = q * q^k"
      proof -
        have "q^k = exp (real k * (- (4 * l0)))" unfolding q_def by (rule exp_of_nat_mult[symmetric])
        hence "q * q^k = exp (- (4 * l0) + real k * (- (4 * l0)))"
          unfolding q_def by (simp only: exp_add)
        moreover have "- (4 * l0) + real k * (- (4 * l0)) = - (4 * l0) * (real k + 1)"
          by (simp add: algebra_simps)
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

text \<open>
  \<open>H\<^sub>2(\<lambda>) e\<^sup>\<lambda>\<close> is at most four times the dyadic sum of \<open>u\<^sup>2 e\<^sup>-\<^sup>u\<close> over
  \<open>u = \<lambda>, 2 \<lambda>, 4 \<lambda>, \<dots>\<close>; this controls the term of \<open>\<beta>\<^sub>E\<^sup>2\<close> that contains \<open>e\<^sup>\<lambda>\<close>.
\<close>

lemma H2_exp:
  assumes "0 < l"
  shows "dyadic_H 2 l * exp l \<le> 4 * (dterm 2 l + dyadic_H 2 l)"
proof -
  define g where "g k = dterm 2 (l * 2^k)" for k :: nat
  have HS: "dyadic_H 2 l = (\<Sum>k. g (Suc k))" by (simp only: dyadic_H_def g_def)
  have sS: "summable (\<lambda>k. g (Suc k))" unfolding g_def by (rule summable_H[OF assms])
  have sg: "summable g" by (rule iffD1[OF summable_Suc_iff sS])
  have split: "suminf g = g 0 + (\<Sum>k. g (Suc k))" using suminf_split_head[OF sg] by simp
  have tw: "g (Suc k) * exp l \<le> 4 * g k" for k
  proof -
    define u where "u = l * 2^k"
    have "l * 1 \<le> l * 2^k" using assms by (intro mult_left_mono) auto
    hence lu: "l \<le> u" by (simp add: u_def)
    have e: "l * 2^(Suc k) = 2 * u" by (simp add: u_def)
    have ee: "exp (- (2 * u)) * exp l \<le> exp (- u)"
    proof -
      have "exp (- (2 * u)) * exp l = exp (- (2 * u) + l)" by (rule exp_add[symmetric])
      also have "\<dots> \<le> exp (- u)" using lu by simp
      finally show ?thesis .
    qed
    have "g (Suc k) * exp l = 4 * u^2 * (exp (- (2 * u)) * exp l)"
      unfolding g_def dterm_def e by (simp add: power_mult_distrib)
    also have "\<dots> \<le> 4 * u^2 * exp (- u)" by (intro mult_left_mono ee) simp
    also have "\<dots> = 4 * g k" by (simp add: g_def dterm_def u_def)
    finally show ?thesis .
  qed
  have "dyadic_H 2 l * exp l = (\<Sum>k. g (Suc k) * exp l)"
    unfolding HS by (rule suminf_mult2[OF sS])
  also have "\<dots> \<le> (\<Sum>k. 4 * g k)"
    by (intro suminf_le tw summable_mult2 sS summable_mult sg)
  also have "\<dots> = 4 * suminf g" by (rule suminf_mult[OF sg])
  also have "\<dots> = 4 * (dterm 2 l + dyadic_H 2 l)"
    unfolding split HS[symmetric] by (simp add: g_def)
  finally show ?thesis .
qed


subsection \<open>The constants of Theorem 4 for \<open>\<lambda> \<ge> 8\<close>\<close>

text \<open>These bounds hold for every real load \<open>\<lambda> \<ge> 8\<close>.\<close>

lemma load8_sums:
  fixes lam :: real
  assumes l8: "8 \<le> lam"
  shows "1.4426807 \<le> dyadic_F 1 lam" and "dyadic_F 1 lam \<le> 1.4427094"
    and "1.4425649 \<le> dyadic_F 2 lam" and "dyadic_F 2 lam \<le> 1.4428252"
    and "dyadic_H 1 lam \<le> 1.81 / 10^6" and "dyadic_H 2 lam \<le> 2.89 / 10^5"
proof -
  have lam_pos: "0 < lam" using l8 by simp
  note F = dyadic_bounds_at[OF dyadic_sum_bounds_holds lam_pos]
  have a: "(1.4426807 :: real) \<le> (1 - 9.9 / 10^6) / ln 2" by (approximation 40)
  show "1.4426807 \<le> dyadic_F 1 lam" by (rule order_trans[OF a F(1)])
  have b: "(1 + 9.9 / 10^6) / ln 2 \<le> (1.4427094 :: real)" by (approximation 40)
  show "dyadic_F 1 lam \<le> 1.4427094" by (rule order_trans[OF F(2) b])
  have c: "(1.4425649 :: real) \<le> (1 - 9.02 / 10^5) / ln 2" by (approximation 40)
  show "1.4425649 \<le> dyadic_F 2 lam" by (rule order_trans[OF c F(3)])
  have d: "(1 + 9.02 / 10^5) / ln 2 \<le> (1.4428252 :: real)" by (approximation 40)
  show "dyadic_F 2 lam \<le> 1.4428252" by (rule order_trans[OF F(4) d])
  have H1: "dyadic_H 1 lam \<le> 16 * exp (- 16) + 32 * exp (- 32) + exp (- 32) / (1 - exp (- 32))"
    using dyadic_H_le_from[of 1 8 lam] l8 by (simp add: dterm_def)
  have e: "(16 * exp (- 16) + 32 * exp (- 32) + exp (- 32) / (1 - exp (- 32)) :: real) \<le> 1.81 / 10^6"
    by (approximation 60)
  show "dyadic_H 1 lam \<le> 1.81 / 10^6" by (rule order_trans[OF H1 e])
  have H2: "dyadic_H 2 lam \<le> 256 * exp (- 16) + 1024 * exp (- 32) + exp (- 32) / (1 - exp (- 32))"
    using dyadic_H_le_from[of 2 8 lam] l8 by (simp add: dterm_def)
  have f: "(256 * exp (- 16) + 1024 * exp (- 32) + exp (- 32) / (1 - exp (- 32)) :: real) \<le> 2.89 / 10^5"
    by (approximation 60)
  show "dyadic_H 2 lam \<le> 2.89 / 10^5" by (rule order_trans[OF H2 f])
qed

lemma load8_G:
  fixes lam :: real
  assumes l8: "8 \<le> lam"
  shows "1.4426788 \<le> dyadic_G 1 lam" and "dyadic_G 1 lam \<le> 1.4427094"
    and "1.442536 \<le> dyadic_G 2 lam" and "dyadic_G 2 lam \<le> 1.4428252"
proof -
  have lam_pos: "0 < lam" using l8 by simp
  note S = load8_sums[OF l8]
  have g1: "dyadic_G 1 lam = dyadic_F 1 lam - dyadic_H 1 lam" by (simp add: dyadic_F_def)
  have g2: "dyadic_G 2 lam = dyadic_F 2 lam - dyadic_H 2 lam" by (simp add: dyadic_F_def)
  show "1.4426788 \<le> dyadic_G 1 lam" unfolding g1 using S(1) S(5) by simp
  show "dyadic_G 1 lam \<le> 1.4427094"
    using dyadic_G_le_F[OF lam_pos, of 1] S(2) by simp
  show "1.442536 \<le> dyadic_G 2 lam" unfolding g2 using S(3) S(6) by simp
  show "dyadic_G 2 lam \<le> 1.4428252"
    using dyadic_G_le_F[OF lam_pos, of 2] S(4) by simp
qed

text \<open>Lemma 10 (b) of the paper for \<open>\<lambda> \<ge> 8\<close>.\<close>

lemma beta_E2_le_8:
  fixes lam :: real
  assumes l8: "8 \<le> lam"
  shows "beta_E2 lam \<le> 1.0798"
proof -
  have lam_pos: "0 < lam" using l8 by simp
  define F1 where "F1 = dyadic_F 1 lam"
  define G1 where "G1 = dyadic_G 1 lam"
  define G2 where "G2 = dyadic_G 2 lam"
  define H2 where "H2 = dyadic_H 2 lam"
  note S = load8_sums[OF l8, folded F1_def H2_def]
  note G = load8_G[OF l8, folded G1_def G2_def]
  have H2_0: "0 \<le> H2" unfolding H2_def by (rule dyadic_H_nonneg[OF lam_pos])
  have H2_1: "H2 \<le> 2.89 / 10^5" by (rule S(6))
  have G1_0: "0 \<le> G1" using G(1) by simp
  have l2: "64 \<le> lam^2"
  proof -
    have "8^2 \<le> lam^2" using l8 by (intro power_mono) auto
    thus ?thesis by simp
  qed
  have t_sq: "1.4426788^2 \<le> G1^2" using G(1) by (intro power_mono) auto
  have t_cov: "4 * H2 * (1 - G1 / (2 * lam)) \<le> 4 * H2"
  proof -
    have "0 \<le> G1 / (2 * lam)" using G1_0 lam_pos by simp
    hence "4 * H2 * (1 - G1 / (2 * lam)) \<le> 4 * H2 * 1"
      using H2_0 by (intro mult_left_mono) auto
    thus ?thesis by simp
  qed
  have t_exp: "H2^2 * (exp lam - 1) / lam^2 \<le> 1 / 10^6"
  proof -
    have e8: "exp (- lam) \<le> 3.4 / 10^4"
    proof -
      have "exp (- lam) \<le> exp (- 8)" using l8 by simp
      also have "\<dots> \<le> (3.4 / 10^4 :: real)" by (approximation 20)
      finally show ?thesis .
    qed
    have HE: "H2 * exp lam \<le> 4 * (lam^2 * exp (- lam) + H2)"
      using H2_exp[OF lam_pos] by (simp add: H2_def dterm_def)
    have "H2^2 * (exp lam - 1) \<le> H2 * (H2 * exp lam)"
      using H2_0 by (simp add: power2_eq_square algebra_simps)
    also have "\<dots> \<le> H2 * (4 * (lam^2 * exp (- lam) + H2))"
      by (intro mult_left_mono HE H2_0)
    finally have "H2^2 * (exp lam - 1) / lam^2
        \<le> H2 * (4 * (lam^2 * exp (- lam) + H2)) / lam^2"
      by (intro divide_right_mono) simp_all
    also have "\<dots> = 4 * H2 * (exp (- lam) + H2 / lam^2)"
      using lam_pos by (simp add: field_simps)
    also have "\<dots> \<le> 4 * (2.89 / 10^5) * (3.4 / 10^4 + 2.89 / 10^5)"
    proof (intro mult_mono)
      have "H2 / lam^2 \<le> H2 / 1" using H2_0 l2 by (intro divide_left_mono) auto
      hence "H2 / lam^2 \<le> H2" by simp
      hence q2: "H2 / lam^2 \<le> 2.89 / 10^5" by (rule order_trans[OF _ H2_1])
      show "exp (- lam) + H2 / lam^2 \<le> 3.4 / 10^4 + 2.89 / 10^5" by (rule add_mono[OF e8 q2])
      show "0 \<le> exp (- lam) + H2 / lam^2" using H2_0 by simp
    qed (use H2_0 H2_1 in auto)
    also have "\<dots> \<le> (1 / 10^6 :: real)" by simp
    finally show ?thesis .
  qed
  define N where "N = 3 * G2 - G1^2 + H2^2 * (exp lam - 1) / lam^2 + 4 * H2 * (1 - G1 / (2 * lam))"
  define Nmax :: real where "Nmax = 3 * 1.4428252 - 1.4426788^2 + 1 / 10^6 + 4 * (2.89 / 10^5)"
  have N_le: "N \<le> Nmax"
    unfolding N_def Nmax_def using G(4) t_sq t_exp t_cov H2_1 by linarith
  have Nmax0: "0 \<le> Nmax" unfolding Nmax_def by (simp add: power2_eq_square)
  have F1sq: "1.4426807^2 \<le> F1^2" using S(1) by (intro power_mono) auto
  have F1sq_pos: "0 < F1^2" using S(1) by simp
  have "beta_E2 lam = N / F1^2"
    unfolding beta_E2_def N_def F1_def G1_def G2_def H2_def ..
  also have "\<dots> \<le> Nmax / F1^2" using N_le F1sq_pos by (intro divide_right_mono) auto
  also have "\<dots> \<le> Nmax / 1.4426807^2"
    using Nmax0 F1sq F1sq_pos by (intro divide_left_mono) auto
  also have "\<dots> \<le> 1.0798" unfolding Nmax_def by (simp add: power2_eq_square)
  finally show ?thesis .
qed

lemma kappa_E_le_8:
  fixes lam :: real
  assumes l8: "8 \<le> lam"
  shows "kappa_E lam \<le> 1.00063"
proof -
  have lam_pos: "0 < lam" using l8 by simp
  define F1 where "F1 = dyadic_F 1 lam"
  define H2 where "H2 = dyadic_H 2 lam"
  note S = load8_sums[OF l8, folded F1_def H2_def]
  have F1_pos: "0 < F1" using S(1) by simp
  have H2_0: "0 \<le> H2" unfolding H2_def by (rule dyadic_H_nonneg[OF lam_pos])
  have G1F: "dyadic_G 1 lam \<le> F1" unfolding F1_def by (rule dyadic_G_le_F[OF lam_pos])
  have q: "H2 / lam \<le> 2.89 / 10^5"
  proof -
    have "H2 / lam \<le> H2 / 1" using H2_0 l8 by (intro divide_left_mono) auto
    hence "H2 / lam \<le> H2" by simp
    thus ?thesis by (rule order_trans[OF _ S(6)])
  qed
  have "kappa_E lam = (dyadic_G 1 lam + H2 / lam) / F1"
    unfolding kappa_E_def F1_def H2_def ..
  also have "\<dots> \<le> (F1 + 2.89 / 10^5) / F1"
    by (intro divide_right_mono add_mono G1F q) (use F1_pos in simp)
  also have "\<dots> = 1 + (2.89 / 10^5) / F1" using F1_pos by (simp add: field_simps)
  also have "\<dots> \<le> 1 + (2.89 / 10^5) / 1"
    using S(1) by (intro add_left_mono divide_left_mono) auto
  also have "\<dots> \<le> 1.00063" by simp
  finally show ?thesis .
qed


subsection \<open>Corollary 3 (c) for \<open>n \<ge> 8 m\<close>\<close>

context hll
begin

lemma lam_ge_8:
  assumes "8 * m \<le> n"
  shows "8 \<le> lam"
proof -
  have "8 * real m \<le> real n" using assms by (metis of_nat_mono of_nat_mult of_nat_numeral)
  thus ?thesis unfolding lam_def using m_pos by (simp add: pos_le_divide_eq)
qed

theorem ertl_upper_tail_8:
  fixes \<epsilon> :: real
  assumes n8: "8 * m \<le> n" and eps: "0 < \<epsilon>"
  shows "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>}
       \<le> 2 * exp (- (real m * \<epsilon>^2 / (2 * (1 + \<epsilon>) * (1.083 * (1 + \<epsilon>) + 0.334 * \<epsilon>))))"
proof -
  have l8: "8 \<le> lam" by (rule lam_ge_8[OF n8])
  define \<beta> where "\<beta> = beta_E2 lam"
  define \<kappa> where "\<kappa> = kappa_E lam"
  define d1 where "d1 = 2 * (1 + \<epsilon>) * ((1 + \<epsilon>) * \<beta> + \<kappa> / 3 * \<epsilon>)"
  define d2 where "d2 = 2 * (1 + \<epsilon>) * ((1 + \<epsilon>) * 1.083 + 0.334 * \<epsilon>)"
  have \<beta>0: "0 < \<beta>" unfolding \<beta>_def by (rule beta_E2_pos)
  have \<kappa>0: "0 < \<kappa>" unfolding \<kappa>_def by (rule kappa_E_pos)
  have \<beta>1: "\<beta> \<le> 1.0798" unfolding \<beta>_def by (rule beta_E2_le_8[OF l8])
  have \<kappa>1: "\<kappa> \<le> 1.00063" unfolding \<kappa>_def by (rule kappa_E_le_8[OF l8])
  have in_pos: "0 < (1 + \<epsilon>) * \<beta> + \<kappa> / 3 * \<epsilon>"
    using eps \<beta>0 \<kappa>0 by (intro add_pos_pos mult_pos_pos) auto
  have d1_pos: "0 < d1" unfolding d1_def using eps in_pos by simp
  have "\<beta> \<le> 1.083" using \<beta>1 by simp
  hence a: "(1 + \<epsilon>) * \<beta> \<le> (1 + \<epsilon>) * 1.083" using eps by (intro mult_left_mono) auto
  have "\<kappa> / 3 \<le> 0.334" using \<kappa>1 by simp
  hence c: "\<kappa> / 3 * \<epsilon> \<le> 0.334 * \<epsilon>" using eps by (intro mult_right_mono) auto
  have "(1 + \<epsilon>) * \<beta> + \<kappa> / 3 * \<epsilon> \<le> (1 + \<epsilon>) * 1.083 + 0.334 * \<epsilon>"
    by (rule add_mono[OF a c])
  hence d12: "d1 \<le> d2" unfolding d1_def d2_def using eps by (intro mult_left_mono) auto
  have "real m * \<epsilon>^2 / d2 \<le> real m * \<epsilon>^2 / d1"
    using d1_pos d12 by (intro divide_left_mono mult_pos_pos) auto
  hence ex: "2 * exp (- (real m * \<epsilon>^2 / d1)) \<le> 2 * exp (- (real m * \<epsilon>^2 / d2))" by simp
  have main: "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>}
      \<le> 2 * exp (- (real m * \<epsilon>^2 / d1))"
    unfolding d1_def \<beta>_def \<kappa>_def by (rule ertl_upper_tail[OF eps])
  have "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>}
      \<le> 2 * exp (- (real m * \<epsilon>^2 / d2))"
    by (rule order_trans[OF main ex])
  moreover have "d2 = 2 * (1 + \<epsilon>) * (1.083 * (1 + \<epsilon>) + 0.334 * \<epsilon>)"
    unfolding d2_def by (simp only: mult.commute[of "1 + \<epsilon>" "1.083"])
  ultimately show ?thesis by (simp only:)
qed


subsection \<open>The number of empty registers\<close>

text \<open>
  By negative association, the moment generating function of the number
  of empty registers is at most that of a binomial variable.
\<close>

lemma empty_registers_le: "empty_registers \<omega> \<le> m"
proof -
  have "card {j. j < m \<and> reg j \<omega> = 0} \<le> card {..<m}" by (intro card_mono) auto
  thus ?thesis by (simp add: empty_registers_def)
qed

lemma mgf_empty_le:
  assumes s: "0 \<le> s"
  shows "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp (s * real (empty_registers \<omega>)))
       \<le> (1 + (1 - 1 / real m)^n * (exp s - 1))^m"
proof -
  define f where "f = (\<lambda>k::nat. exp (s * of_bool (k = 0)))"
  have f_alt: "f k = 1 + (exp s - 1) * of_bool (k = 0)" for k by (simp add: f_def)
  have f_mono: "monotone (\<le>) (\<le>\<ge>\<^bsub>Rev\<^esub>) f"
  proof -
    have "f l \<le> f k" if "k \<le> l" for k l using that s by (auto simp: f_def)
    thus ?thesis by (simp add: monotone_def)
  qed
  have f_meas: "f \<in> borel_measurable borel"
  proof -
    have "f \<in> measurable (count_space UNIV) borel" by simp
    thus ?thesis using measurable_cong_sets sets_borel_eq_count_space by blast
  qed
  have f_le: "\<bar>f k\<bar> \<le> exp s" for k using s by (simp add: f_def)
  have int_f: "integrable (measure_pmf \<Omega>) (\<lambda>\<omega>. f (reg j \<omega>))" for j
    by (rule measure_pmf.integrable_const_bound[where B = "exp s"]) (use f_le in auto)
  have "exp (s * real (empty_registers \<omega>)) = (\<Prod>j<m. f (reg j \<omega>))" for \<omega>
  proof -
    have "s * real (empty_registers \<omega>) = (\<Sum>j<m. s * of_bool (reg j \<omega> = 0))"
      by (simp only: empty_registers_sum sum_distrib_left)
    hence "exp (s * real (empty_registers \<omega>)) = exp (\<Sum>j<m. s * of_bool (reg j \<omega> = 0))"
      by (simp only:)
    also have "\<dots> = (\<Prod>j<m. exp (s * of_bool (reg j \<omega> = 0)))" by (rule exp_sum) simp
    finally show ?thesis by (simp only: f_def)
  qed
  hence "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp (s * real (empty_registers \<omega>)))
       = measure_pmf.expectation \<Omega> (\<lambda>\<omega>. \<Prod>j<m. f (reg j \<omega>))"
    by simp
  also have "\<dots> \<le> (\<Prod>j<m. measure_pmf.expectation \<Omega> (\<lambda>\<omega>. f (reg j \<omega>)))"
    by (intro has_int_thatD(2)[OF measure_pmf.neg_assoc_imp_prod_mono[OF _ reg_neg_assoc, where \<eta> = Rev]]
          int_f f_mono f_meas)
       (auto simp: f_def)
  also have "\<dots> = (\<Prod>j<m. measure_pmf.expectation \<Omega> (\<lambda>\<omega>. f (reg 0 \<omega>)))"
    by (intro prod.cong refl expectation_reg_eq) simp
  also have "\<dots> = (measure_pmf.expectation \<Omega> (\<lambda>\<omega>. f (reg 0 \<omega>)))^m" by simp
  finally have main: "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp (s * real (empty_registers \<omega>)))
      \<le> (measure_pmf.expectation \<Omega> (\<lambda>\<omega>. f (reg 0 \<omega>)))^m" .
  have e0: "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. f (reg 0 \<omega>)) = 1 + (1 - 1 / real m)^n * (exp s - 1)"
  proof -
    define A where "A = {\<omega>. reg 0 \<omega> \<le> 0}"
    have pA: "measure_pmf.prob \<Omega> A = (1 - 1 / real m)^n"
      unfolding A_def using prob_reg_le[OF m_pos, of 0] by simp
    define g where "g = (\<lambda>\<omega>. (exp s - 1) * indicator A \<omega>)"
    have fg: "(\<lambda>\<omega>. f (reg 0 \<omega>)) = (\<lambda>\<omega>. 1 + g \<omega>)"
      by (rule ext) (simp add: f_alt g_def indicator_def A_def)
    have ig: "integrable (measure_pmf \<Omega>) g"
      by (rule measure_pmf.integrable_const_bound[where B = "\<bar>exp s - 1\<bar>"])
         (auto simp: g_def indicator_def)
    have e1: "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. 1 + g \<omega>)
        = measure_pmf.expectation \<Omega> (\<lambda>\<omega>. 1) + measure_pmf.expectation \<Omega> g"
      by (rule Bochner_Integration.integral_add[OF _ ig]) simp
    have e2: "measure_pmf.expectation \<Omega> g = (exp s - 1) * measure_pmf.prob \<Omega> A"
      unfolding g_def by simp
    show ?thesis unfolding fg e1 e2 pA by (simp add: mult.commute)
  qed
  show ?thesis using main unfolding e0 .
qed

text \<open>
  The event that more than one register in sixteen is empty (the
  exceptional event in the proof of Corollary 4).
\<close>

lemma empty_registers_tail:
  assumes l8: "8 \<le> lam"
  shows "measure_pmf.prob \<Omega> {\<omega>. real m / 16 < real (empty_registers \<omega>)}
       \<le> exp (- (real m * (lam - 3.78) / 16))"
proof -
  define s where "s = lam - ln 16"
  define p0 where "p0 = (1 - 1 / real m)^n"
  define C where "C = (\<lambda>\<omega>. real (empty_registers \<omega>))"
  have mpos: "0 < real m" using m_pos by simp
  have ln16: "ln (16::real) \<le> 2.78" by (approximation 20)
  have s_pos: "0 < s" using l8 ln16 by (simp add: s_def)
  have es: "exp s = exp lam / 16" unfolding s_def by (simp add: exp_diff)
  have base0: "0 \<le> 1 - 1 / real m" using m_pos by simp
  have p0_nonneg: "0 \<le> p0" unfolding p0_def using base0 by simp
  have p0_le: "p0 \<le> exp (- lam)"
  proof -
    have "1 - 1 / real m \<le> exp (- (1 / real m))"
      using exp_ge_add_one_self[of "- (1 / real m)"] by simp
    hence "p0 \<le> (exp (- (1 / real m)))^n" unfolding p0_def by (intro power_mono base0)
    also have "\<dots> = exp (real n * (- (1 / real m)))" by (rule exp_of_nat_mult[symmetric])
    also have "real n * (- (1 / real m)) = - lam" by (simp add: lam_def)
    finally show ?thesis .
  qed
  have one: "p0 * (exp s - 1) \<le> 1 / 16"
  proof -
    have "p0 * (exp s - 1) \<le> p0 * exp s" using p0_nonneg by (intro mult_left_mono) auto
    also have "\<dots> \<le> exp (- lam) * exp s" by (intro mult_right_mono p0_le) simp
    also have "\<dots> = 1 / 16" unfolding es by (simp add: exp_minus)
    finally show ?thesis .
  qed
  have ge0: "0 \<le> p0 * (exp s - 1)" using p0_nonneg s_pos by (intro mult_nonneg_nonneg) auto
  have mgf: "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp (s * C \<omega>)) \<le> exp (real m * (1 / 16))"
  proof -
    have "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp (s * C \<omega>)) \<le> (1 + p0 * (exp s - 1))^m"
      unfolding C_def p0_def by (rule mgf_empty_le) (use s_pos in simp)
    also have "\<dots> \<le> (exp (p0 * (exp s - 1)))^m"
      using ge0 by (intro power_mono) (auto intro: order_trans[OF _ exp_ge_add_one_self])
    also have "\<dots> = exp (real m * (p0 * (exp s - 1)))" by (rule exp_of_nat_mult[symmetric])
    also have "\<dots> \<le> exp (real m * (1 / 16))"
    proof -
      have "real m * (p0 * (exp s - 1)) \<le> real m * (1 / 16)"
        using mpos by (intro mult_left_mono one) simp
      thus ?thesis by (simp only: exp_le_cancel_iff)
    qed
    finally show ?thesis .
  qed
  have int: "integrable (measure_pmf \<Omega>) (\<lambda>\<omega>. exp (s * C \<omega>))"
  proof (rule measure_pmf.integrable_const_bound[where B = "exp (s * real m)"])
    show "AE \<omega> in measure_pmf \<Omega>. norm (exp (s * C \<omega>)) \<le> exp (s * real m)"
    proof (rule AE_I2)
      fix \<omega>
      have "C \<omega> \<le> real m" unfolding C_def using empty_registers_le[of \<omega>] by simp
      hence "s * C \<omega> \<le> s * real m" using s_pos by (intro mult_left_mono) auto
      thus "norm (exp (s * C \<omega>)) \<le> exp (s * real m)" by simp
    qed
  qed simp
  have "measure_pmf.prob \<Omega> {\<omega> \<in> UNIV. real m / 16 \<le> C \<omega>}
      \<le> exp (- s * (real m / 16)) * set_lebesgue_integral (measure_pmf \<Omega>) UNIV (\<lambda>\<omega>. exp (s * C \<omega>))"
    by (rule measure_pmf.Chernoff_ineq_ge[OF s_pos]) (use int in \<open>auto simp: set_integrable_def\<close>)
  hence "measure_pmf.prob \<Omega> {\<omega>. real m / 16 \<le> C \<omega>}
      \<le> exp (- s * (real m / 16)) * measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp (s * C \<omega>))"
    by (simp add: set_lebesgue_integral_def)
  also have "\<dots> \<le> exp (- s * (real m / 16)) * exp (real m * (1 / 16))"
    by (intro mult_left_mono mgf) simp
  also have "\<dots> = exp (- s * (real m / 16) + real m * (1 / 16))" by (rule exp_add[symmetric])
  also have "\<dots> \<le> exp (- (real m * (lam - 3.78) / 16))"
  proof -
    have "lam - 3.78 \<le> s - 1" using ln16 by (simp add: s_def)
    hence "real m * (lam - 3.78) \<le> real m * (s - 1)" using mpos by (intro mult_left_mono) auto
    hence "- (real m * (s - 1) / 16) \<le> - (real m * (lam - 3.78) / 16)"
      by (intro le_imp_neg_le divide_right_mono) simp_all
    moreover have "- s * (real m / 16) + real m * (1 / 16) = - (real m * (s - 1) / 16)"
      by (simp add: field_simps)
    ultimately show ?thesis by (simp only: exp_le_cancel_iff)
  qed
  finally have "measure_pmf.prob \<Omega> {\<omega>. real m / 16 \<le> C \<omega>}
      \<le> exp (- (real m * (lam - 3.78) / 16))" .
  moreover have "measure_pmf.prob \<Omega> {\<omega>. real m / 16 < C \<omega>}
      \<le> measure_pmf.prob \<Omega> {\<omega>. real m / 16 \<le> C \<omega>}"
    by (intro measure_pmf.finite_measure_mono) auto
  ultimately show ?thesis unfolding C_def by simp
qed

end


subsection \<open>The chord, and the rescaled summand of Corollary 4\<close>

text \<open>
  The slope of the chord. The paper takes the chord of \<open>\<phi>\<close> over \<open>[0, 1/16]\<close>,
  whose slope \<open>16 \<phi>(1/16)\<close> is at most \<open>0.062989\<close>; we use this upper bound
  as the slope (lemma \<open>phi_chord\<close>).
\<close>

definition rho16 :: real where
  "rho16 = 0.062989"

lemma rho16_pos: "0 < rho16" by (simp add: rho16_def)

lemma preg_affine:
  fixes a b q \<nu> :: real
  assumes \<nu>: "0 < \<nu>" and q: "0 \<le> q" "q \<le> 1"
  shows "measure_pmf.expectation (preg_pmf \<nu>) (\<lambda>M. a * (q^M + b * of_bool (M = 0)))
       = a * (measure_pmf.expectation (preg_pmf \<nu>) (\<lambda>M. q^M) + b * exp (- \<nu>))"
proof -
  let ?p = "preg_pmf \<nu>"
  have i1: "integrable (measure_pmf ?p) (\<lambda>M. q^M)"
    by (rule measure_pmf.integrable_const_bound[where B = 1]) (use q in \<open>auto simp: power_le_one\<close>)
  have i2: "integrable (measure_pmf ?p) (\<lambda>M. b * of_bool (M = 0))"
    by (rule measure_pmf.integrable_const_bound[where B = "\<bar>b\<bar>"]) auto
  have e1: "measure_pmf.expectation ?p (\<lambda>M. a * (q^M + b * of_bool (M = 0)))
      = a * measure_pmf.expectation ?p (\<lambda>M. q^M + b * of_bool (M = 0))"
    by simp
  have e2: "measure_pmf.expectation ?p (\<lambda>M. q^M + b * of_bool (M = 0))
      = measure_pmf.expectation ?p (\<lambda>M. q^M) + measure_pmf.expectation ?p (\<lambda>M. b * of_bool (M = 0))"
    by (rule Bochner_Integration.integral_add[OF i1 i2])
  have e3: "measure_pmf.expectation ?p (\<lambda>M. b * of_bool (M = 0)) = b * exp (- \<nu>)"
    by (simp add: preg_zero_expectation[OF \<nu>])
  show ?thesis unfolding e1 e2 e3 ..
qed

context hll
begin

text \<open>
  \<open>Y = \<lambda> h(M) / (1 + \<rho>)\<close> with \<open>h(k) = 2\<^sup>-\<^sup>k + \<rho> 1{k = 0}\<close>: the summand of the
  linearised denominator, rescaled so that it is dominated by an
  exponential variable.
\<close>

definition ertl_Y :: "nat \<Rightarrow> real" where
  "ertl_Y k = lam / (1 + rho16) * ((1/2)^k + rho16 * of_bool (k = 0))"

definition ertl_a :: real where
  "ertl_a = dyadic_F 1 lam / (2 * (1 + rho16))"

lemma ertl_Y_nonneg: "0 \<le> ertl_Y k"
  unfolding ertl_Y_def using lam_pos rho16_pos
  by (intro mult_nonneg_nonneg add_nonneg_nonneg divide_nonneg_nonneg) auto

lemma ertl_Y_le: "ertl_Y k \<le> lam * (1/2)^k"
proof -
  have "(1/2 :: real)^k + rho16 * of_bool (k = 0) \<le> (1 + rho16) * (1/2)^k"
    using rho16_pos by (cases "k = 0") (simp_all add: algebra_simps)
  hence "ertl_Y k \<le> lam / (1 + rho16) * ((1 + rho16) * (1/2)^k)"
    unfolding ertl_Y_def using lam_pos rho16_pos by (intro mult_left_mono) auto
  also have "\<dots> = lam * (1/2)^k" using rho16_pos by simp
  finally show ?thesis .
qed

lemma ertl_Y_le_lam: "ertl_Y k \<le> lam"
proof -
  have "lam * (1/2)^k \<le> lam * 1" using lam_pos by (intro mult_left_mono) (auto simp: power_le_one)
  thus ?thesis using ertl_Y_le[of k] by simp
qed

lemma ertl_Y_antimono:
  assumes "k \<le> k'"
  shows "ertl_Y k' \<le> ertl_Y k"
proof -
  have "(1/2 :: real)^k' \<le> (1/2)^k" using assms by (intro power_decreasing) auto
  moreover have "rho16 * of_bool (k' = 0) \<le> rho16 * of_bool (k = 0)"
    using assms rho16_pos by (intro mult_left_mono) auto
  ultimately have "(1/2)^k' + rho16 * of_bool (k' = 0) \<le> (1/2)^k + rho16 * of_bool (k = 0)"
    by (rule add_mono)
  thus ?thesis unfolding ertl_Y_def using lam_pos rho16_pos by (intro mult_left_mono) auto
qed

lemma ertl_Y_summand: "one_summand (preg_pmf lam) ertl_Y lam"
  by unfold_locales (auto intro: ertl_Y_nonneg ertl_Y_le_lam)

interpretation PY: one_summand "preg_pmf lam" ertl_Y lam
  by (rule ertl_Y_summand)

lemma ertl_Y_dominated: "exp_dominated (preg_pmf lam) ertl_Y"
  by (rule exp_dominated_mono[OF preg_exp_dominated[OF lam_pos] ertl_Y_le])

text \<open>The first two moments of the summand, through \<open>E[Y\<^sub>h]\<close> and \<open>E[Y\<^sub>h\<^sup>2]\<close> of the paper.\<close>

definition ertl_mh :: real where
  "ertl_mh = dyadic_G 1 lam / 2 + rho16 * (lam * exp (- lam))"

definition ertl_sh :: real where
  "ertl_sh = 3 * dyadic_G 2 lam / 4 + (2 * rho16 + rho16^2) * (lam^2 * exp (- lam))"

lemma PY_mu: "PY.mu = ertl_mh / (1 + rho16)"
proof -
  have "PY.mu = lam / (1 + rho16)
      * (measure_pmf.expectation (preg_pmf lam) (\<lambda>M. (1/2)^M) + rho16 * exp (- lam))"
    unfolding PY.mu_def ertl_Y_def by (rule preg_affine[OF lam_pos]) simp_all
  also have "\<dots> = lam / (1 + rho16) * (dyadic_G 1 lam / (2 * lam) + rho16 * exp (- lam))"
    by (simp only: preg_half[OF lam_pos])
  also have "\<dots> = ertl_mh / (1 + rho16)"
  proof -
    have gen: "l / r * (g / (2 * l) + q * e) = (g / 2 + q * (l * e)) / r"
      if "0 < l" "0 < r" for l r g q e :: real
      using that by (simp add: field_simps)
    show ?thesis unfolding ertl_mh_def by (rule gen[OF lam_pos]) (use rho16_pos in simp)
  qed
  finally show ?thesis .
qed

lemma PY_var: "PY.var = (ertl_sh - ertl_mh^2) / (1 + rho16)^2"
proof -
  define A where "A = (lam / (1 + rho16))^2"
  have sq: "(ertl_Y k)^2 = A * ((1/4)^k + (2 * rho16 + rho16^2) * of_bool (k = 0))" for k
  proof (cases "k = 0")
    case True
    thus ?thesis by (simp add: ertl_Y_def A_def power2_eq_square algebra_simps)
  next
    case False
    have "((1/2 :: real)^k)^2 = ((1/2)^2)^k" by (rule power_commute_exponents)
    also have "((1/2 :: real)^2) = 1/4" by (simp add: power2_eq_square)
    finally have hk: "((1/2 :: real)^k)^2 = (1/4)^k" .
    have "ertl_Y k = lam / (1 + rho16) * (1/2)^k" using False by (simp add: ertl_Y_def)
    hence "(ertl_Y k)^2 = (lam / (1 + rho16))^2 * ((1/2)^k)^2" by (simp only: power_mult_distrib)
    thus ?thesis using False unfolding A_def hk by simp
  qed
  have "measure_pmf.expectation (preg_pmf lam) (\<lambda>M. (ertl_Y M)^2)
      = A * (measure_pmf.expectation (preg_pmf lam) (\<lambda>M. (1/4)^M)
            + (2 * rho16 + rho16^2) * exp (- lam))"
    unfolding sq by (rule preg_affine[OF lam_pos]) simp_all
  also have "\<dots> = A * (3 * dyadic_G 2 lam / (4 * lam^2) + (2 * rho16 + rho16^2) * exp (- lam))"
    by (simp only: preg_quarter[OF lam_pos])
  also have "\<dots> = ertl_sh / (1 + rho16)^2"
  proof -
    have gen: "(l / r)^2 * (3 * g / (4 * l^2) + q * e) = (3 * g / 4 + q * (l^2 * e)) / r^2"
      if "0 < l" "0 < r" for l r g q e :: real
      using that by (simp add: field_simps power2_eq_square)
    show ?thesis unfolding ertl_sh_def A_def by (rule gen[OF lam_pos]) (use rho16_pos in simp)
  qed
  finally have m2: "measure_pmf.expectation (preg_pmf lam) (\<lambda>M. (ertl_Y M)^2)
      = ertl_sh / (1 + rho16)^2" .
  have "PY.var = ertl_sh / (1 + rho16)^2 - (ertl_mh / (1 + rho16))^2"
    unfolding PY.var_eq m2 PY_mu ..
  thus ?thesis by (simp add: power_divide diff_divide_distrib)
qed

text \<open>The numerical bounds in the proof of Corollary 4.\<close>

lemma load8_Y:
  assumes l8: "8 \<le> lam"
  shows "0.7213394 \<le> ertl_mh" and "ertl_mh \<le> 0.721525"
    and "0.5613 \<le> ertl_sh - ertl_mh^2" and "ertl_sh - ertl_mh^2 \<le> 0.564579"
    and "ertl_mh \<le> dyadic_F 1 lam / 2 * (1 + 2.35 / 10^4)"
proof -
  note S = load8_sums[OF l8]
  note G = load8_G[OF l8]
  define d1 where "d1 = lam * exp (- lam)"
  define d2 where "d2 = lam^2 * exp (- lam)"
  have d1_0: "0 \<le> d1" unfolding d1_def using lam_pos by simp
  have d2_0: "0 \<le> d2" unfolding d2_def by simp
  have "d1 \<le> 8 * exp (- 8)"
    unfolding d1_def using dterm_antimono[of 1 8 lam] l8 by (simp add: dterm_def)
  also have "\<dots> \<le> (0.0026838 :: real)" by (approximation 30)
  finally have d1_1: "d1 \<le> 0.0026838" .
  have "d2 \<le> 64 * exp (- 8)"
    unfolding d2_def using dterm_antimono[of 2 8 lam] l8 by (simp add: dterm_def)
  also have "\<dots> \<le> (0.0214697 :: real)" by (approximation 30)
  finally have d2_1: "d2 \<le> 0.0214697" .
  have r1: "0 \<le> rho16 * d1" using rho16_pos d1_0 by simp
  have r2: "rho16 * d1 \<le> 0.062989 * 0.0026838"
    unfolding rho16_def using d1_1 by (intro mult_left_mono) auto
  have q1: "0 \<le> (2 * rho16 + rho16^2) * d2" using rho16_pos d2_0 by simp
  have q2: "(2 * rho16 + rho16^2) * d2 \<le> (2 * 0.062989 + 0.062989^2) * 0.0214697"
    unfolding rho16_def using d2_1 by (intro mult_left_mono) auto
  have mh: "ertl_mh = dyadic_G 1 lam / 2 + rho16 * d1" by (simp only: ertl_mh_def d1_def)
  have sh: "ertl_sh = 3 * dyadic_G 2 lam / 4 + (2 * rho16 + rho16^2) * d2"
    by (simp only: ertl_sh_def d2_def)
  have "(0.7213394 :: real) = 1.4426788 / 2" by simp
  also have "\<dots> \<le> dyadic_G 1 lam / 2" using G(1) by simp
  also have "\<dots> \<le> ertl_mh" unfolding mh using r1 by simp
  finally show mh_lo: "0.7213394 \<le> ertl_mh" .
  have "ertl_mh \<le> 1.4427094 / 2 + 0.062989 * 0.0026838"
    unfolding mh by (intro add_mono r2) (use G(2) in simp)
  also have "\<dots> \<le> (0.721525 :: real)" by simp
  finally show mh_hi: "ertl_mh \<le> 0.721525" .
  have "(1.081902 :: real) = 3 * 1.442536 / 4" by simp
  also have "\<dots> \<le> 3 * dyadic_G 2 lam / 4" using G(3) by simp
  also have "\<dots> \<le> ertl_sh" unfolding sh using q1 by simp
  finally have sh_lo: "1.081902 \<le> ertl_sh" .
  have "ertl_sh \<le> 3 * 1.4428252 / 4 + (2 * 0.062989 + 0.062989^2) * 0.0214697"
    unfolding sh by (intro add_mono q2) (use G(4) in simp)
  also have "\<dots> \<le> (1.084909 :: real)" by (simp add: power2_eq_square)
  finally have sh_hi: "ertl_sh \<le> 1.084909" .
  have sq_lo: "0.7213394^2 \<le> ertl_mh^2" using mh_lo by (intro power_mono) auto
  have sq_hi: "ertl_mh^2 \<le> 0.721525^2" using mh_lo mh_hi by (intro power_mono) auto
  have "(0.5613 :: real) \<le> 1.081902 - 0.721525^2" by (simp add: power2_eq_square)
  also have "\<dots> \<le> ertl_sh - ertl_mh^2" by (rule diff_mono[OF sh_lo sq_hi])
  finally show "0.5613 \<le> ertl_sh - ertl_mh^2" .
  have "ertl_sh - ertl_mh^2 \<le> 1.084909 - 0.7213394^2" by (rule diff_mono[OF sh_hi sq_lo])
  also have "\<dots> \<le> (0.564579 :: real)" by (simp add: power2_eq_square)
  finally show "ertl_sh - ertl_mh^2 \<le> 0.564579" .
  have GF: "dyadic_G 1 lam / 2 \<le> dyadic_F 1 lam / 2"
    using dyadic_G_le_F[OF lam_pos, of 1] by simp
  have "(0.062989 * 0.0026838 :: real) \<le> 1.4426807 / 2 * (2.35 / 10^4)" by simp
  also have "\<dots> \<le> dyadic_F 1 lam / 2 * (2.35 / 10^4)"
    using S(1) by (intro mult_right_mono divide_right_mono) auto
  finally have "rho16 * d1 \<le> dyadic_F 1 lam / 2 * (2.35 / 10^4)" using r2 by simp
  hence "ertl_mh \<le> dyadic_F 1 lam / 2 + dyadic_F 1 lam / 2 * (2.35 / 10^4)"
    unfolding mh by (rule add_mono[OF GF])
  thus "ertl_mh \<le> dyadic_F 1 lam / 2 * (1 + 2.35 / 10^4)" by (simp add: algebra_simps)
qed

lemma load8_PY:
  assumes l8: "8 \<le> lam"
  shows "0 < PY.var" and "PY.var \<le> 1.0851 * ertl_a^2" and "PY.c \<le> 3.145 * ertl_a"
    and "PY.mu \<le> ertl_a * (1 + 2.35 / 10^4)" and "0 < ertl_a"
proof -
  note S = load8_sums[OF l8]
  note Y = load8_Y[OF l8]
  define r where "r = 1 + rho16"
  have r_val: "r = 1.062989" by (simp add: r_def rho16_def)
  have r_pos: "0 < r" by (simp add: r_val)
  have F1_pos: "0 < dyadic_F 1 lam" using S(1) by simp
  have a_eq: "ertl_a = dyadic_F 1 lam / (2 * r)" by (simp only: ertl_a_def r_def)
  show a_pos: "0 < ertl_a" unfolding a_eq using F1_pos r_pos by simp
  have a_lo: "1.4426807 / (2 * r) \<le> ertl_a"
    unfolding a_eq using S(1) r_pos by (intro divide_right_mono) auto
  have var_eq: "PY.var = (ertl_sh - ertl_mh^2) / r^2" by (simp only: PY_var r_def)
  have mu_eq: "PY.mu = ertl_mh / r" by (simp only: PY_mu r_def)
  have var_lo: "0.49674 \<le> PY.var"
  proof -
    have "(0.49674 :: real) \<le> 0.5613 / r^2" unfolding r_val by (simp add: power2_eq_square)
    also have "\<dots> \<le> PY.var" unfolding var_eq using Y(3) r_pos by (intro divide_right_mono) auto
    finally show ?thesis .
  qed
  thus "0 < PY.var" by simp
  have a2: "(1.4426807 / (2 * r))^2 \<le> ertl_a^2"
    using a_lo r_pos by (intro power_mono) auto
  show "PY.var \<le> 1.0851 * ertl_a^2"
  proof -
    have "PY.var \<le> 0.564579 / r^2"
      unfolding var_eq using Y(4) r_pos by (intro divide_right_mono) auto
    also have "\<dots> \<le> 1.0851 * (1.4426807 / (2 * r))^2"
      unfolding r_val by (simp add: power2_eq_square)
    also have "\<dots> \<le> 1.0851 * ertl_a^2" by (intro mult_left_mono a2) simp
    finally show ?thesis .
  qed
  have mu_lo: "0.678595 \<le> PY.mu"
  proof -
    have "(0.678595 :: real) \<le> 0.7213394 / r" unfolding r_val by simp
    also have "\<dots> \<le> PY.mu" unfolding mu_eq using Y(1) r_pos by (intro divide_right_mono) auto
    finally show ?thesis .
  qed
  show "PY.c \<le> 3.145 * ertl_a"
  proof -
    have e: "exp (- PY.mu) \<le> exp (- 0.678595)" using mu_lo by simp
    have "2 * exp (- PY.mu) / PY.var \<le> 2 * exp (- 0.678595) / 0.49674"
      using e var_lo by (intro frac_le mult_left_mono) auto
    hence "2 * exp (- PY.mu) / PY.var + 1/11 \<le> 2 * exp (- 0.678595) / 0.49674 + 1/11" by simp
    also have "\<dots> \<le> (2.1336 :: real)" by (approximation 30)
    finally have X: "2 * exp (- PY.mu) / PY.var + 1/11 \<le> 2.1336" .
    have "PY.c \<le> 2.1336" unfolding PY.c_def by (rule max.boundedI[OF _ X]) simp
    also have "(2.1336 :: real) \<le> 3.145 * (1.4426807 / (2 * r))" unfolding r_val by simp
    also have "\<dots> \<le> 3.145 * ertl_a" by (intro mult_left_mono a_lo) simp
    finally show ?thesis .
  qed
  show "PY.mu \<le> ertl_a * (1 + 2.35 / 10^4)"
  proof -
    have "PY.mu \<le> (dyadic_F 1 lam / 2 * (1 + 2.35 / 10^4)) / r"
      unfolding mu_eq using Y(5) r_pos by (intro divide_right_mono) auto
    also have "\<dots> = ertl_a * (1 + 2.35 / 10^4)" unfolding a_eq using r_pos by simp
    finally show ?thesis .
  qed
qed


subsection \<open>Corollary 4: underestimation for \<open>n \<ge> 8 m\<close>\<close>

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
  define B where "B = {v :: nat \<Rightarrow> nat. x \<le> (\<Sum>j<m. ertl_Y (v j)) - real m * PY.mu}"
  have mpos: "0 < real m" using m_pos by simp
  have e1: "0 < 1 - \<epsilon>" using eps by simp
  have x_pos: "0 < x" unfolding x_def using mpos P(5) eta(2) by simp
  have down: "down_closed m B"
    unfolding down_closed_def
  proof (intro allI impI)
    fix f g :: "nat \<Rightarrow> nat"
    assume g: "g \<in> B" and fg: "\<forall>j<m. f j \<le> g j"
    have "(\<Sum>j<m. ertl_Y (g j)) \<le> (\<Sum>j<m. ertl_Y (f j))"
      using fg by (intro sum_mono ertl_Y_antimono) simp
    thus "f \<in> B" using g unfolding B_def by simp
  qed
  have incl: "(\<lambda>j\<in>{..<m}. reg j \<omega>) \<in> B"
    if \<omega>: "\<omega> \<in> set_pmf \<Omega>" and ev: "ertl_est \<omega> \<le> (1 - \<epsilon>) * ertl_centre"
      and small: "real (empty_registers \<omega>) \<le> real m / 16" for \<omega>
  proof -
    define D where "D = ertl_D \<omega>"
    define xh where "xh = real (empty_registers \<omega>) / real m"
    have D: "0 < D" unfolding D_def by (rule ertl_D_pos[OF \<omega>])
    have am: "0 < alpha_inf * real m" using alpha_inf_pos mpos by simp
    have "alpha_inf * real m * real m / D \<le> (1 - \<epsilon>) * (alpha_inf * real m / ertl_T)"
      using ev unfolding ertl_centre_def ertl_est_def D_def by (simp add: power2_eq_square)
    hence "alpha_inf * real m * real m * ertl_T \<le> (1 - \<epsilon>) * (alpha_inf * real m) * D"
      using D ertl_T_pos by (simp add: field_simps)
    hence "(alpha_inf * real m) * (real m * ertl_T) \<le> (alpha_inf * real m) * ((1 - \<epsilon>) * D)"
      by (simp add: mult_ac)
    hence "real m * ertl_T \<le> (1 - \<epsilon>) * D"
      by (simp only: mult_le_cancel_left_pos[OF am])
    hence D_ge: "real m * ertl_T / (1 - \<epsilon>) \<le> D" using e1 by (simp add: field_simps)
    have xh0: "0 \<le> xh" unfolding xh_def by simp
    have xh1: "xh \<le> 1/16" unfolding xh_def using small mpos by (simp add: field_simps)
    have "ertl_phi xh \<le> rho16 * xh" unfolding rho16_def by (rule phi_chord[OF xh0 xh1])
    hence "real m * ertl_phi xh \<le> real m * (rho16 * xh)" using mpos by (intro mult_left_mono) auto
    also have "\<dots> = rho16 * real (empty_registers \<omega>)" unfolding xh_def using mpos by simp
    finally have D_le: "D \<le> Z \<omega> + rho16 * real (empty_registers \<omega>)"
      unfolding D_def ertl_D_def xh_def by simp
    have inner: "(\<Sum>j<m. ((1/2)^(reg j \<omega>) + rho16 * of_bool (reg j \<omega> = 0)))
        = (\<Sum>j<m. (1/2)^(reg j \<omega>)) + rho16 * (\<Sum>j<m. of_bool (reg j \<omega> = 0))"
      by (simp add: sum.distrib sum_distrib_left)
    have "(\<Sum>j<m. ertl_Y (reg j \<omega>))
        = lam / (1 + rho16) * (\<Sum>j<m. ((1/2)^(reg j \<omega>) + rho16 * of_bool (reg j \<omega> = 0)))"
      unfolding ertl_Y_def by (rule sum_distrib_left[symmetric])
    also have "\<dots> = lam / (1 + rho16) * (Z \<omega> + rho16 * real (empty_registers \<omega>))"
      unfolding inner Z_def empty_registers_sum ..
    finally have sY: "(\<Sum>j<m. ertl_Y (reg j \<omega>))
        = lam / (1 + rho16) * (Z \<omega> + rho16 * real (empty_registers \<omega>))" .
    have c0: "0 \<le> lam / (1 + rho16)" using lam_pos rho16_pos by simp
    have gen2: "l / r * (F / (2 * l)) = F / (2 * r)" if "0 < l" "0 < r" for l r F :: real
      using that by (simp add: field_simps)
    have aT: "lam / (1 + rho16) * ertl_T = ertl_a"
      unfolding ertl_T_def ertl_a_def by (rule gen2[OF lam_pos]) (use rho16_pos in simp)
    have "real m * ertl_a / (1 - \<epsilon>) = lam / (1 + rho16) * (real m * ertl_T / (1 - \<epsilon>))"
      unfolding aT[symmetric] by simp
    also have "\<dots> \<le> lam / (1 + rho16) * D" by (intro mult_left_mono D_ge c0)
    also have "\<dots> \<le> lam / (1 + rho16) * (Z \<omega> + rho16 * real (empty_registers \<omega>))"
      by (intro mult_left_mono D_le c0)
    finally have low: "real m * ertl_a / (1 - \<epsilon>) \<le> (\<Sum>j<m. ertl_Y (reg j \<omega>))"
      by (simp only: sY)
    have mu_le: "real m * PY.mu \<le> real m * (ertl_a * (1 + 2.35 / 10^4))"
      using mpos by (intro mult_left_mono P(4)) simp
    have "x = real m * ertl_a / (1 - \<epsilon>) - real m * (ertl_a * (1 + 2.35 / 10^4))"
      unfolding x_def eta(1) using e1 by (simp add: field_simps)
    also have "\<dots> \<le> (\<Sum>j<m. ertl_Y (reg j \<omega>)) - real m * PY.mu"
      by (rule diff_mono[OF low mu_le])
    finally have "x \<le> (\<Sum>j<m. ertl_Y (reg j \<omega>)) - real m * PY.mu" .
    moreover have "(\<Sum>j<m. ertl_Y ((\<lambda>j\<in>{..<m}. reg j \<omega>) j)) = (\<Sum>j<m. ertl_Y (reg j \<omega>))"
      by (intro sum.cong refl) simp
    ultimately show ?thesis unfolding B_def by simp
  qed
  have "measure_pmf.prob \<Omega> {\<omega>. ertl_est \<omega> \<le> (1 - \<epsilon>) * ertl_centre}
      \<le> measure_pmf.prob \<Omega> {\<omega>. (\<lambda>j\<in>{..<m}. reg j \<omega>) \<in> B}
        + measure_pmf.prob \<Omega> {\<omega>. real m / 16 < real (empty_registers \<omega>)}"
  proof (rule pmf_add)
    fix \<omega>
    assume a: "\<omega> \<in> {\<omega>. ertl_est \<omega> \<le> (1 - \<epsilon>) * ertl_centre}" and s: "\<omega> \<in> set_pmf \<Omega>"
    show "\<omega> \<in> {\<omega>. (\<lambda>j\<in>{..<m}. reg j \<omega>) \<in> B}
        \<or> \<omega> \<in> {\<omega>. real m / 16 < real (empty_registers \<omega>)}"
    proof (cases "real m / 16 < real (empty_registers \<omega>)")
      case True
      thus ?thesis by simp
    next
      case False
      hence "real (empty_registers \<omega>) \<le> real m / 16" by simp
      hence "(\<lambda>j\<in>{..<m}. reg j \<omega>) \<in> B" using incl[OF s] a by simp
      thus ?thesis by simp
    qed
  qed
  moreover have "measure_pmf.prob \<Omega> {\<omega>. real m / 16 < real (empty_registers \<omega>)}
      \<le> exp (- (real m * (lam - 3.78) / 16))"
    by (rule empty_registers_tail[OF l8])
  moreover have "measure_pmf.prob \<Omega> {\<omega>. (\<lambda>j\<in>{..<m}. reg j \<omega>) \<in> B}
      \<le> 2 * exp (- (real m * \<eta>^2 / (2 * (1.0851 + 3.145 * \<eta>))))"
  proof -
    define den where "den = real m * PY.var + PY.c * x"
    define den2 where "den2 = real m * ertl_a^2 * (1.0851 + 3.145 * \<eta>)"
    have den_pos: "0 < den"
      unfolding den_def using mpos P(1) PY.c_ge_1 x_pos
      by (intro add_pos_pos mult_pos_pos) auto
    have "real m * PY.var \<le> real m * (1.0851 * ertl_a^2)"
      using mpos by (intro mult_left_mono P(2)) simp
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
    have "measure_pmf.prob \<Omega> {\<omega>. (\<lambda>j\<in>{..<m}. reg j \<omega>) \<in> B}
        \<le> 2 * measure_pmf.prob (prod_pmf {..<m} (\<lambda>_. preg_pmf lam)) B"
      by (rule transfer_decreasing[OF down])
    also have "measure_pmf.prob (prod_pmf {..<m} (\<lambda>_. preg_pmf lam)) B
        \<le> exp (- (x^2) / (2 * (real m * PY.var + PY.c * x)))"
      unfolding B_def by (rule PY.iid_upper_tail[OF ertl_Y_dominated P(1) m_pos x_pos])
    finally have "measure_pmf.prob \<Omega> {\<omega>. (\<lambda>j\<in>{..<m}. reg j \<omega>) \<in> B}
        \<le> 2 * exp (- (x^2 / (2 * den)))"
      by (simp add: den_def)
    moreover have "2 * exp (- (x^2 / (2 * den)))
        \<le> 2 * exp (- (real m * \<eta>^2 / (2 * (1.0851 + 3.145 * \<eta>))))"
      using ex by simp
    ultimately show ?thesis by (rule order_trans)
  qed
  ultimately show ?thesis by linarith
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
