section \<open>Ertl's estimator: explicit bounds for \<open>n \<ge> 8 m\<close>\<close>

text \<open>
  For at least eight items per register everything about Ertl's
  estimator becomes explicit. This theory proves:

  \<^item> the bounds \<open>\<beta>\<^sub>E\<^sup>2 \<le> 1.0798\<close> and \<open>\<kappa>\<^sub>E \<le> 1.00063\<close> on the constants of
    Theorem 4 at every real load \<open>\<lambda> \<ge> 8\<close> (the part of Lemma 10 (b) of the
    paper that is proved by hand), and with them the overestimation bound
    of Corollary 3 (c) for \<open>n \<ge> 8 m\<close>;
  \<^item> the rescaled summand of the chord over \<open>[0, 1/16]\<close> and the numerical
    bounds on its moments, which the proof of Corollary 4 uses.

  Corollary 3 (c) is stated in the paper for \<open>n \<ge> 5 m\<close>; the range
  \<open>5 m \<le> n < 8 m\<close> rests on an interval computation, which is carried out
  in the theory \<open>HLL_Ertl_Uniform\<close>. Corollaries 4 and 5 themselves are
  proved in the theory \<open>HLL_Ertl_Under8\<close>, after Theorem 5 and Lemma 11 (a),
  from which Corollary 4 is derived.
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

lemma empty_registers_le: "empty_registers \<omega> \<le> m"
proof -
  have "card {j. j < m \<and> reg j \<omega> = 0} \<le> card {..<m}" by (intro card_mono) auto
  thus ?thesis by (simp add: empty_registers_def)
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

end

end
