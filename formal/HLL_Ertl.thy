section \<open>Ertl's estimator: overestimation\<close>

text \<open>
  Ertl's estimator adds to the denominator of the raw estimator a
  correction computed from the number of empty registers (Section 9 of
  the paper). This theory defines the correction function \<open>\<phi>\<close> and the
  estimator, and proves Theorem 4 of the paper for the choice \<open>t = 0\<close>,
  \<open>w = \<infinity>\<close> of its parameters (no regression adjustment, half-line
  window): a bound for overestimation at every cardinality, with the
  constants \<open>\<beta>\<^sub>E\<^sup>2\<close> and \<open>\<kappa>\<^sub>E\<close> of the paper, first with the prefactor
  \<open>1 / \<pi>\<^sup>+\<close> of the paper and then with its upper bound \<open>2\<close>. The theory
  \<open>HLL_Ertl_Adjusted\<close> proves the theorem for the other choices of the
  parameters.

  The proof follows Section 12 of the paper, in a slightly different
  order: the correction is first replaced by its tangent, which gives an
  event about a sum over the registers that is itself increasing; that
  event is transferred to the Poisson model, where the registers are
  independent and Bernstein's inequality applies.
\<close>

theory HLL_Ertl
  imports HLL_Poisson_Register
begin

subsection \<open>The correction function\<close>

text \<open>\<open>\<phi>(x) = \<Sum>\<^sub>k\<^sub>\<ge>\<^sub>1 2\<^sup>k\<^sup>-\<^sup>1 x\<^sup>2\<^sup>^\<^sup>k\<close> for \<open>0 \<le> x < 1\<close>; the index is shifted by one here.\<close>

definition ertl_phi :: "real \<Rightarrow> real" where
  "ertl_phi x = (\<Sum>k. 2^k * x^(2^(Suc k)))"

lemma pow2_double: "x^(2^(Suc k)) = (x^(2^k))^2" for x :: real
  by (simp add: power_mult[symmetric] mult.commute)

lemma phi_summable:
  fixes x :: real
  assumes "0 \<le> x" "x < 1"
  shows "summable (\<lambda>k. 2^k * x^(2^(Suc k)))"
proof -
  define t where "t k = 2^k * x^(2^(Suc k))" for k :: nat
  have t0: "0 \<le> t k" for k unfolding t_def using assms by simp
  obtain N where N: "x^N < 1/4" using arch_pow_inv[of "1/4" x] assms by auto
  have step: "t (Suc k) = 2 * x^(2^(Suc k)) * t k" for k
  proof -
    define X where "X = x^(2^(Suc k))"
    have "x^(2^(Suc (Suc k))) = X * X"
      unfolding X_def pow2_double[of x "Suc k"] by (simp only: power2_eq_square)
    hence "t (Suc k) = 2^(Suc k) * (X * X)" by (simp only: t_def)
    moreover have "t k = 2^k * X" by (simp only: t_def X_def)
    ultimately show ?thesis unfolding X_def[symmetric] by simp
  qed
  have "summable t"
  proof (rule summable_ratio_test[where c = "1/2" and N = N])
    fix k assume k: "N \<le> k"
    have "Suc k < 2^(Suc k)" by (rule less_exp)
    hence Nk: "N \<le> 2^(Suc k)" using k by linarith
    have "x^(2^(Suc k)) \<le> x^N" using assms Nk by (intro power_decreasing) auto
    hence xs: "x^(2^(Suc k)) \<le> 1/4" using N by simp
    have "t (Suc k) = 2 * x^(2^(Suc k)) * t k" by (rule step)
    also have "\<dots> \<le> 2 * (1/4) * t k"
      using xs t0[of k] by (intro mult_right_mono mult_left_mono) auto
    finally have "t (Suc k) \<le> 1/2 * t k" by simp
    thus "norm (t (Suc k)) \<le> 1/2 * norm (t k)" using t0[of k] t0[of "Suc k"] by simp
  qed simp
  moreover have "t = (\<lambda>k. 2^k * x^(2^(Suc k)))" by (rule ext) (rule t_def)
  ultimately show ?thesis by simp
qed

lemma phi_nonneg:
  assumes "0 \<le> x" "x < 1"
  shows "0 \<le> ertl_phi x"
  unfolding ertl_phi_def using assms by (intro suminf_nonneg phi_summable) auto

text \<open>At \<open>x = e\<^sup>-\<^sup>\<lambda>\<close> the correction is half of the missing part \<open>H\<^sub>1\<close> of the dyadic
  sum, divided by \<open>\<lambda>\<close> (Lemma 8 (b) of the paper).\<close>

lemma exp_neg_power: "(exp (- l))^N = exp (- (l * real N))" for l :: real
proof -
  have "(exp (- l))^N = exp (real N * (- l))" by (rule exp_of_nat_mult[symmetric])
  thus ?thesis by (simp add: mult.commute)
qed

lemma phi_exp:
  assumes "0 < l"
  shows "ertl_phi (exp (- l)) = dyadic_H 1 l / (2 * l)"
proof -
  have tm: "2^k * (exp (- l))^(2^(Suc k)) = dterm 1 (l * 2^(Suc k)) / (2 * l)" for k :: nat
  proof -
    have "(exp (- l))^(2^(Suc k)) = exp (- (l * 2^(Suc k)))"
      unfolding exp_neg_power by simp
    thus ?thesis using assms by (simp add: dterm_def)
  qed
  have "ertl_phi (exp (- l)) = (\<Sum>k. dterm 1 (l * 2^(Suc k)) / (2 * l))"
    by (simp only: ertl_phi_def tm)
  also have "\<dots> = (\<Sum>k. dterm 1 (l * 2^(Suc k))) / (2 * l)"
    by (rule suminf_divide[OF summable_H[OF assms]])
  finally show ?thesis by (simp only: dyadic_H_def)
qed

text \<open>
  The slope of the tangent at \<open>x\<^sub>0 = e\<^sup>-\<^sup>\<lambda>\<close>. In the paper it is \<open>\<phi>'(x\<^sub>0)\<close>, and the
  second identity of Lemma 8 (b) is \<open>\<lambda>\<^sup>2 x\<^sub>0 \<phi>'(x\<^sub>0) = H\<^sub>2 / 2\<close>. Here the slope is
  defined by that formula, and the fact that is needed, that the line
  with this slope through \<open>(x\<^sub>0, \<phi>(x\<^sub>0))\<close> lies below \<open>\<phi>\<close>, is proved directly
  (lemma \<open>phi_tangent\<close>). That the formula is the derivative of \<open>\<phi>\<close> at
  \<open>x\<^sub>0\<close> is proved in the theory \<open>HLL_Ertl_Identities\<close>. Lemma 8 (c) is used
  only by the regression adjustment; the theory \<open>HLL_Ertl_Adjusted\<close> proves
  its size-bias identity for nonnegative functions and the one covariance
  that is needed, and the theory \<open>HLL_Ertl_Identities\<close> proves the identity
  for every bounded function.
\<close>

definition ertl_slope :: "real \<Rightarrow> real" where
  "ertl_slope l = exp l * dyadic_H 2 l / (2 * l^2)"

lemma ertl_slope_nonneg: "0 < l \<Longrightarrow> 0 \<le> ertl_slope l"
  unfolding ertl_slope_def using dyadic_H_nonneg[of l 2] by simp

text \<open>A power lies above its tangent on the nonnegative half-line.\<close>

lemma power_tangent:
  fixes x y :: real
  assumes "0 \<le> x" "0 \<le> y"
  shows "y^(Suc N) + real (Suc N) * y^N * (x - y) \<le> x^(Suc N)"
proof (induct N)
  case 0
  show ?case by simp
next
  case (Suc N)
  define a where "a = y^N"
  define c where "c = real (Suc N)"
  have a0: "0 \<le> a" unfolding a_def using assms by simp
  have c0: "0 \<le> c" unfolding c_def by simp
  have IH: "y * a + c * a * (x - y) \<le> x^(Suc N)"
    using Suc by (simp add: a_def c_def)
  have gen: "y * (y * a) + (c + 1) * (y * a) * (x - y)
      = x * (y * a + c * a * (x - y)) - c * a * ((x - y) * (x - y))"
    by (simp add: algebra_simps)
  have "y^(Suc (Suc N)) + real (Suc (Suc N)) * y^(Suc N) * (x - y)
      = y * (y * a) + (c + 1) * (y * a) * (x - y)"
    by (simp add: a_def c_def)
  also have "\<dots> = x * (y * a + c * a * (x - y)) - c * a * ((x - y) * (x - y))" by (rule gen)
  also have "\<dots> \<le> x * (y * a + c * a * (x - y))"
    using a0 c0 by simp
  also have "\<dots> \<le> x * x^(Suc N)" by (intro mult_left_mono IH assms)
  finally show ?case by simp
qed

text \<open>The tangent at \<open>x\<^sub>0 = e\<^sup>-\<^sup>\<lambda>\<close> lies below \<open>\<phi>\<close>.\<close>

lemma phi_tangent:
  assumes l: "0 < l" and x: "0 \<le> x" "x < 1"
  shows "ertl_phi (exp (- l)) + ertl_slope l * (x - exp (- l)) \<le> ertl_phi x"
proof -
  define x0 where "x0 = exp (- l)"
  define a where "a k = 2^k * x0^(2^(Suc k))" for k :: nat
  define b where "b k = dterm 2 (l * 2^(Suc k))" for k :: nat
  define C where "C = exp l / (2 * l^2) * (x - x0)"
  have x0_pos: "0 < x0" and x0_lt: "x0 < 1" unfolding x0_def using l by simp_all
  have sa: "summable a"
    unfolding a_def by (rule phi_summable) (use x0_pos x0_lt in auto)
  have sb: "summable b" unfolding b_def by (rule summable_H[OF l])
  have sx: "summable (\<lambda>k. 2^k * x^(2^(Suc k)))" by (rule phi_summable[OF x])
  have tw: "a k + b k * C \<le> 2^k * x^(2^(Suc k))" for k
  proof -
    define M where "M = (2::nat)^(Suc k) - 1"
    have M: "(2::nat)^(Suc k) = Suc M" unfolding M_def by simp
    have rM: "real (Suc M) = 2^(Suc k)"
    proof -
      have "real (Suc M) = real (2^(Suc k))" by (simp only: M)
      thus ?thesis by simp
    qed
    have pt: "x0^(Suc M) + real (Suc M) * x0^M * (x - x0) \<le> x^(Suc M)"
      by (rule power_tangent) (use x x0_pos in auto)
    define e where "e = exp (- (l * 2^(Suc k)))"
    have x0S: "x0^(Suc M) = e"
      unfolding x0_def exp_neg_power rM e_def ..
    have x0M: "x0^M = e * exp l"
    proof -
      have "e = x0^(Suc M)" by (rule x0S[symmetric])
      also have "\<dots> = exp (- l) * x0^M" unfolding x0_def by simp
      finally have eq: "e = exp (- l) * x0^M" .
      have one: "exp (- l) * exp l = 1" by (simp add: exp_minus)
      have "e * exp l = x0^M * (exp (- l) * exp l)" unfolding eq by (simp only: mult_ac)
      thus ?thesis unfolding one by simp
    qed
    have bk: "b k = (l * 2^(Suc k))^2 * e" unfolding b_def dterm_def e_def ..
    have ak: "a k = 2^k * e" unfolding a_def M x0S ..
    have "a k + b k * C = 2^k * (e + 2^(Suc k) * (e * exp l) * (x - x0))"
      unfolding ak bk C_def using l by (simp add: field_simps power2_eq_square)
    also have "\<dots> = 2^k * (x0^(Suc M) + real (Suc M) * x0^M * (x - x0))"
      by (simp only: x0S x0M rM)
    also have "\<dots> \<le> 2^k * x^(Suc M)" by (intro mult_left_mono pt) simp
    finally show ?thesis by (simp only: M)
  qed
  have "suminf a + suminf b * C = suminf a + (\<Sum>k. b k * C)"
    by (simp only: suminf_mult2[OF sb])
  also have "\<dots> = (\<Sum>k. a k + b k * C)"
    by (rule suminf_add[OF sa summable_mult2[OF sb]])
  also have "\<dots> \<le> (\<Sum>k. 2^k * x^(2^(Suc k)))"
    by (intro suminf_le tw summable_add sa summable_mult2 sb sx)
  finally have main: "suminf a + suminf b * C \<le> ertl_phi x" by (simp only: ertl_phi_def)
  have pa: "ertl_phi (exp (- l)) = suminf a"
    unfolding ertl_phi_def x0_def[symmetric] using a_def by presburger
  have pb: "ertl_slope l * (x - exp (- l)) = suminf b * C"
  proof -
    have "dyadic_H 2 l = suminf b" unfolding dyadic_H_def using b_def by presburger
    thus ?thesis by (simp add: ertl_slope_def C_def x0_def)
  qed
  show ?thesis unfolding pa pb by (rule main)
qed

text \<open>
  On \<open>[0, 1/16]\<close> the correction lies below the line through the origin with
  slope \<open>0.062989\<close>, which is just above the slope \<open>16 \<phi>(1/16)\<close> of the chord
  used in the paper.
\<close>

lemma phi_chord:
  fixes x :: real
  assumes "0 \<le> x" "x \<le> 1/16"
  shows "ertl_phi x \<le> 0.062989 * x"
proof -
  define t where "t k = 2^k * x^(2^(Suc k))" for k :: nat
  define g where "g k = x * ((1/2048) * (1/32768)^k)" for k :: nat
  have x1: "x < 1" using assms by simp
  have tfun: "t = (\<lambda>k. 2^k * x^(2^(Suc k)))" by (rule ext) (rule t_def)
  have st: "summable t" unfolding tfun by (rule phi_summable[OF assms(1) x1])
  have sS: "summable (\<lambda>k. t (Suc k))" by (rule iffD2[OF summable_Suc_iff st])
  have head: "t 0 = x * x" by (simp add: t_def power2_eq_square)
  have split: "suminf t = t 0 + (\<Sum>k. t (Suc k))"
    using suminf_split_head[OF st] by simp
  have tw: "t (Suc k) \<le> g k" for k
  proof -
    define M where "M = (2::nat)^(Suc (Suc k)) - 1"
    have "Suc k \<le> 2^k" by (rule Suc_leI[OF less_exp])
    hence "4 * Suc k \<le> 4 * 2^k" by simp
    hence e1: "4 * k + 4 \<le> (2::nat)^(Suc (Suc k))" by simp
    have M: "(2::nat)^(Suc (Suc k)) = Suc M" unfolding M_def by simp
    have Mk: "4 * k + 3 \<le> M" using e1 unfolding M by linarith
    have xM: "x^M \<le> (1/16)^M" using assms by (intro power_mono) auto
    have pa: "(1/16 :: real)^(4 * k + 3) = (1/16)^(4 * k) * (1/16)^3" by (rule power_add)
    have pm: "(1/16 :: real)^(4 * k) = ((1/16)^4)^k" by (rule power_mult)
    have c4: "(1/16 :: real)^4 = 1/65536" by (simp add: power_divide)
    have c3: "(1/16 :: real)^3 = 1/4096" by (simp add: power_divide)
    have p43: "(1/16 :: real)^(4 * k + 3) = (1/4096) * (1/65536)^k"
      unfolding pa pm c4 c3 by simp
    have "(1/16 :: real)^M \<le> (1/16)^(4 * k + 3)" using Mk by (intro power_decreasing) auto
    hence p16: "(1/16 :: real)^M \<le> (1/4096) * (1/65536)^k" unfolding p43 .
    have xMb: "x^M \<le> (1/4096) * (1/65536)^k" by (rule order_trans[OF xM p16])
    have "t (Suc k) = 2^(Suc k) * (x * x^M)" unfolding t_def M by simp
    also have "\<dots> \<le> 2^(Suc k) * (x * ((1/4096) * (1/65536)^k))"
      using assms(1) by (intro mult_left_mono xMb) auto
    also have "\<dots> = x * ((1/2048) * (2^k * (1/65536)^k))" by simp
    also have "(2::real)^k * (1/65536)^k = (1/32768)^k"
      by (simp add: power_mult_distrib[symmetric])
    finally show ?thesis by (simp only: g_def)
  qed
  have qn: "norm (1/32768 :: real) < 1" by simp
  have sg: "summable g" unfolding g_def by (intro summable_mult summable_geometric qn)
  have "suminf g = x * ((1/2048) * (\<Sum>k. (1/32768)^k))"
    unfolding g_def by (simp only: suminf_mult[OF summable_geometric[OF qn]]
        suminf_mult[OF summable_mult[OF summable_geometric[OF qn]]])
  also have "(\<Sum>k. (1/32768 :: real)^k) = 1 / (1 - 1/32768)" by (rule suminf_geometric[OF qn])
  finally have gs: "suminf g = x * (16 / 32767)" by simp
  have "(\<Sum>k. t (Suc k)) \<le> suminf g" by (intro suminf_le tw sS sg)
  moreover have "t 0 \<le> x * (1/16)" unfolding head using assms by (intro mult_left_mono) auto
  ultimately have "suminf t \<le> x * (1/16) + x * (16 / 32767)" unfolding split gs by simp
  also have "\<dots> = x * (1/16 + 16 / 32767)" by (simp add: algebra_simps)
  also have "\<dots> \<le> x * 0.062989" using assms(1) by (intro mult_left_mono) simp_all
  finally show ?thesis unfolding ertl_phi_def tfun[symmetric] by (simp add: mult.commute)
qed


subsection \<open>The estimator and its constants\<close>

definition alpha_inf :: real where
  "alpha_inf = 1 / (2 * ln 2)"

lemma alpha_inf_pos: "0 < alpha_inf" by (simp add: alpha_inf_def)

text \<open>
  The variance constant \<open>\<beta>\<^sub>E\<^sup>2\<close> and the scale constant \<open>\<kappa>\<^sub>E\<close> of the paper (no
  adjustment), as functions of the load \<open>\<lambda>\<close>.
\<close>

definition beta_E2 :: "real \<Rightarrow> real" where
  "beta_E2 l = (3 * dyadic_G 2 l - (dyadic_G 1 l)^2
        + (dyadic_H 2 l)^2 * (exp l - 1) / l^2
        + 4 * dyadic_H 2 l * (1 - dyadic_G 1 l / (2 * l))) / (dyadic_F 1 l)^2"

definition kappa_E :: "real \<Rightarrow> real" where
  "kappa_E l = (dyadic_G 1 l + dyadic_H 2 l / l) / dyadic_F 1 l"

lemma dyadic_G_pos:
  assumes "0 < l" "0 < r"
  shows "0 < dyadic_G r l"
  unfolding dyadic_G_def
proof (rule suminf_pos2[where i = 0])
  show "summable (\<lambda>k. dterm r (l * (1/2)^k))" by (rule summable_G[OF assms])
  show "0 \<le> dterm r (l * (1/2)^k)" for k using assms(1) by (intro dterm_nonneg) simp
  show "0 < dterm r (l * (1/2)^0)" using assms(1) by (simp add: dterm_def)
qed

lemma dyadic_F1_pos: "0 < l \<Longrightarrow> 0 < dyadic_F 1 l"
  unfolding dyadic_F_def using dyadic_G_pos[of l 1] dyadic_H_nonneg[of l 1] by simp

text \<open>The algebra behind the formula for \<open>\<beta>\<^sub>E\<^sup>2\<close> (Lemma 9 (b) of the paper).\<close>

lemma beta_E2_algebra:
  fixes g1 g2 h E l F :: real
  assumes "0 < l" "0 < F"
  shows "3 * g2 / (4 * l^2) + (h / l^2 + (h / (2 * l^2))^2 * E) - (g1 / (2 * l) + h / (2 * l^2))^2
       = ((3 * g2 - g1^2 + h^2 * (E - 1) / l^2 + 4 * h * (1 - g1 / (2 * l))) / F^2) * (F / (2 * l))^2"
proof -
  have F: "F \<noteq> 0" and l0: "l \<noteq> 0" using assms by simp_all
  have r: "(N / F^2) * (F / (2 * l))^2 = N / (4 * l^2)" for N :: real
    using F l0 by (simp add: power2_eq_square)
  have "3 * g2 / (4 * l^2) + (h / l^2 + (h / (2 * l^2))^2 * E) - (g1 / (2 * l) + h / (2 * l^2))^2
      = (3 * g2 - g1^2 + h^2 * (E - 1) / l^2 + 4 * h * (1 - g1 / (2 * l))) / (4 * l^2)"
    using l0 by (simp add: field_simps power2_eq_square power4_eq_xxxx)
  thus ?thesis unfolding r .
qed

context hll
begin

definition ertl_D :: "(nat \<Rightarrow> nat \<times> nat) \<Rightarrow> real" where
  "ertl_D \<omega> = Z \<omega> + real m * ertl_phi (real (empty_registers \<omega>) / real m)"

definition ertl_est :: "(nat \<Rightarrow> nat \<times> nat) \<Rightarrow> real" where
  "ertl_est \<omega> = alpha_inf * (real m)^2 / ertl_D \<omega>"

text \<open>
  The mean \<open>T\<close> of the linearised summand, and the centre \<open>n\<^sup>*\<close>: the value of
  the estimator when its denominator is replaced by \<open>m T\<close>.
\<close>

definition ertl_T :: real where
  "ertl_T = dyadic_F 1 lam / (2 * lam)"

definition ertl_centre :: real where
  "ertl_centre = alpha_inf * real m / ertl_T"

lemma ertl_T_pos: "0 < ertl_T"
  unfolding ertl_T_def using dyadic_F1_pos[OF lam_pos] lam_pos by simp

lemma ertl_centre_eq: "ertl_centre = real n / (dyadic_F 1 lam * ln 2)"
proof -
  have "real n = lam * real m" using m_pos by (simp add: lam_def)
  thus ?thesis
    unfolding ertl_centre_def ertl_T_def alpha_inf_def using lam_pos by (simp add: field_simps)
qed

lemma ertl_centre_pos: "0 < ertl_centre"
  unfolding ertl_centre_def using alpha_inf_pos m_pos ertl_T_pos by simp


subsection \<open>Outcomes of the model\<close>

text \<open>
  Every item lies in one of the \<open>m\<close> registers and has a positive rank, so
  some register is not empty.
\<close>

lemma support_item:
  assumes \<omega>: "\<omega> \<in> set_pmf \<Omega>" and i: "i < n"
  shows "fst (\<omega> i) < m" "0 < snd (\<omega> i)"
proof -
  have "set_pmf \<Omega> = PiE_dflt {..<n} undefined (set_pmf \<circ> (\<lambda>_. item_pmf))"
    unfolding \<Omega>_def by (rule set_Pi_pmf) simp
  hence "\<omega> i \<in> set_pmf item_pmf" using \<omega> i by (auto simp: PiE_dflt_def)
  hence mem: "\<omega> i \<in> set_pmf (pmf_of_set {..<m}) \<times> set_pmf rank_pmf"
    unfolding item_pmf_def set_pair_pmf .
  have ne: "{..<m} \<noteq> {}" using m_pos by blast
  have sp: "set_pmf (pmf_of_set {..<m}) = {..<m}" by (rule set_pmf_of_set[OF ne]) simp
  have "fst (\<omega> i) \<in> set_pmf (pmf_of_set {..<m})" using mem by (cases "\<omega> i") simp
  thus "fst (\<omega> i) < m" unfolding sp by simp
  have "snd (\<omega> i) \<in> set_pmf rank_pmf" using mem by (cases "\<omega> i") simp
  thus "0 < snd (\<omega> i)" unfolding rank_pmf_def by auto
qed

lemma empty_registers_less:
  assumes \<omega>: "\<omega> \<in> set_pmf \<Omega>"
  shows "empty_registers \<omega> < m"
proof -
  define j where "j = fst (\<omega> 0)"
  have jm: "j < m" and r0: "0 < snd (\<omega> 0)"
    unfolding j_def using support_item[OF \<omega> n_pos] by simp_all
  have "reg j \<omega> \<le> reg j \<omega>" by simp
  hence all: "\<forall>i<n. fst (\<omega> i) = j \<longrightarrow> snd (\<omega> i) \<le> reg j \<omega>"
    by (rule iffD1[OF reg_le_iff])
  have "fst (\<omega> 0) = j" by (simp only: j_def)
  hence "snd (\<omega> 0) \<le> reg j \<omega>" using all n_pos by blast
  hence nz: "reg j \<omega> \<noteq> 0" using r0 by linarith
  define E where "E = {j'. j' < m \<and> reg j' \<omega> = 0}"
  have sub: "E \<subseteq> {..<m}" unfolding E_def by blast
  have "j \<in> {..<m}" using jm by simp
  moreover have "j \<notin> E" unfolding E_def using nz by simp
  ultimately have ne: "E \<noteq> {..<m}" by blast
  have "E \<subset> {..<m}" by (rule psubsetI[OF sub ne])
  hence "card E < card {..<m}" by (intro psubset_card_mono) simp_all
  hence "card {j'. j' < m \<and> reg j' \<omega> = 0} < card {..<m}" by (simp only: E_def)
  thus ?thesis by (simp add: empty_registers_def)
qed

lemma empty_registers_sum:
  "real (empty_registers \<omega>) = (\<Sum>j<m. of_bool (reg j \<omega> = 0))"
proof -
  have "{..<m} \<inter> {j. reg j \<omega> = 0} = {j. j < m \<and> reg j \<omega> = 0}" by auto
  thus ?thesis by (simp add: empty_registers_def)
qed

lemma ertl_D_pos:
  assumes "\<omega> \<in> set_pmf \<Omega>"
  shows "0 < ertl_D \<omega>"
proof -
  have "real (empty_registers \<omega>) / real m < 1"
    using empty_registers_less[OF assms] m_pos by simp
  hence "0 \<le> ertl_phi (real (empty_registers \<omega>) / real m)" by (intro phi_nonneg) simp_all
  thus ?thesis unfolding ertl_D_def using Z_pos[of \<omega>] m_pos
    by (intro add_pos_nonneg mult_nonneg_nonneg) simp_all
qed


subsection \<open>The linearised summand in the Poisson model\<close>

text \<open>
  \<open>W = 2\<^sup>-\<^sup>M + \<rho>\<^sub>0 1{M = 0}\<close> is the linearised summand \<open>V\<close> of the paper minus
  its lower bound \<open>\<phi>(x\<^sub>0) - \<rho>\<^sub>0 x\<^sub>0\<close>, where \<open>x\<^sub>0 = e\<^sup>-\<^sup>\<lambda>\<close> and \<open>\<rho>\<^sub>0 = \<phi>'(x\<^sub>0)\<close>.
\<close>

definition ertl_W :: "nat \<Rightarrow> real" where
  "ertl_W k = (1/2)^k + ertl_slope lam * of_bool (k = 0)"

lemma ertl_W_pos: "0 < ertl_W k"
  unfolding ertl_W_def using ertl_slope_nonneg[OF lam_pos]
  by (intro add_pos_nonneg mult_nonneg_nonneg) simp_all

lemma ertl_W_le: "ertl_W k \<le> 1 + ertl_slope lam"
proof -
  have "(1/2 :: real)^k \<le> 1" by (simp add: power_le_one)
  moreover have "ertl_slope lam * of_bool (k = 0) \<le> ertl_slope lam"
    using ertl_slope_nonneg[OF lam_pos] by simp
  ultimately show ?thesis unfolding ertl_W_def by linarith
qed

lemma ertl_W_antimono:
  assumes "k \<le> k'"
  shows "ertl_W k' \<le> ertl_W k"
proof -
  have "(1/2 :: real)^k' \<le> (1/2)^k" using assms by (intro power_decreasing) auto
  moreover have "ertl_slope lam * of_bool (k' = 0) \<le> ertl_slope lam * of_bool (k = 0)"
    using assms ertl_slope_nonneg[OF lam_pos] by (intro mult_left_mono) auto
  ultimately show ?thesis unfolding ertl_W_def by linarith
qed

lemma ertl_W_summand: "one_summand (preg_pmf lam) ertl_W (1 + ertl_slope lam)"
  by unfold_locales (auto intro: less_imp_le[OF ertl_W_pos] ertl_W_le)

interpretation PW: one_summand "preg_pmf lam" ertl_W "1 + ertl_slope lam"
  by (rule ertl_W_summand)

lemma bounded_integrable:
  fixes f :: "nat \<Rightarrow> real"
  assumes "\<And>k. \<bar>f k\<bar> \<le> C"
  shows "integrable (measure_pmf (preg_pmf lam)) f"
  by (rule measure_pmf.integrable_const_bound[where B = C]) (auto intro: assms)

lemma slope_exp: "ertl_slope lam * exp (- lam) = dyadic_H 2 lam / (2 * lam^2)"
  unfolding ertl_slope_def by (simp add: exp_minus field_simps)

text \<open>The mean of \<open>W\<close> is \<open>T \<kappa>\<^sub>E\<close>.\<close>

lemma PW_mu: "PW.mu = dyadic_G 1 lam / (2 * lam) + dyadic_H 2 lam / (2 * lam^2)"
proof -
  let ?p = "preg_pmf lam"
  have i1: "integrable (measure_pmf ?p) (\<lambda>M. (1/2 :: real)^M)"
    by (rule bounded_integrable[where C = 1]) (simp add: power_le_one)
  have i2: "integrable (measure_pmf ?p) (\<lambda>M. ertl_slope lam * of_bool (M = 0))"
    by (rule bounded_integrable[where C = "ertl_slope lam"])
       (use ertl_slope_nonneg[OF lam_pos] in auto)
  have "PW.mu = measure_pmf.expectation ?p (\<lambda>M. (1/2)^M + ertl_slope lam * of_bool (M = 0))"
    unfolding PW.mu_def ertl_W_def ..
  also have "\<dots> = measure_pmf.expectation ?p (\<lambda>M. (1/2)^M)
      + measure_pmf.expectation ?p (\<lambda>M. ertl_slope lam * of_bool (M = 0))"
    by (rule Bochner_Integration.integral_add[OF i1 i2])
  also have "measure_pmf.expectation ?p (\<lambda>M. ertl_slope lam * of_bool (M = 0))
      = ertl_slope lam * exp (- lam)"
    by (simp add: preg_zero_expectation[OF lam_pos])
  finally show ?thesis by (simp only: preg_half[OF lam_pos] slope_exp)
qed

lemma PW_mu_kappa: "PW.mu = kappa_E lam * ertl_T"
proof -
  have "dyadic_F 1 lam \<noteq> 0" using dyadic_F1_pos[OF lam_pos] by simp
  thus ?thesis
    unfolding PW_mu kappa_E_def ertl_T_def using lam_pos
    by (simp add: field_simps power2_eq_square)
qed

text \<open>\<open>T\<close> is the mean of \<open>W\<close> plus the lower bound of the linearised summand.\<close>

lemma ertl_T_split:
  "ertl_T = PW.mu + (ertl_phi (exp (- lam)) - ertl_slope lam * exp (- lam))"
  unfolding PW_mu phi_exp[OF lam_pos] slope_exp ertl_T_def dyadic_F_def
  using lam_pos by (simp add: field_simps)

text \<open>The variance of \<open>W\<close> is \<open>T\<^sup>2 \<beta>\<^sub>E\<^sup>2\<close> (Lemma 9 (b) of the paper).\<close>

lemma PW_var: "PW.var = beta_E2 lam * ertl_T^2"
proof -
  let ?p = "preg_pmf lam"
  define \<rho> where "\<rho> = ertl_slope lam"
  have \<rho>0: "0 \<le> \<rho>" unfolding \<rho>_def by (rule ertl_slope_nonneg[OF lam_pos])
  have sq: "(ertl_W k)^2 = (1/4)^k + (2 * \<rho> + \<rho>^2) * of_bool (k = 0)" for k
  proof (cases "k = 0")
    case True
    thus ?thesis by (simp add: ertl_W_def \<rho>_def power2_eq_square algebra_simps)
  next
    case False
    have "((1/2 :: real)^k)^2 = ((1/2)^2)^k" by (rule power_commute_exponents)
    also have "((1/2 :: real)^2) = 1/4" by (simp add: power2_eq_square)
    finally show ?thesis using False by (simp add: ertl_W_def)
  qed
  have i1: "integrable (measure_pmf ?p) (\<lambda>M. (1/4 :: real)^M)"
    by (rule bounded_integrable[where C = 1]) (simp add: power_le_one)
  have i2: "integrable (measure_pmf ?p) (\<lambda>M. (2 * \<rho> + \<rho>^2) * of_bool (M = 0))"
    by (rule bounded_integrable[where C = "2 * \<rho> + \<rho>^2"]) (use \<rho>0 in auto)
  have "measure_pmf.expectation ?p (\<lambda>M. (ertl_W M)^2)
      = measure_pmf.expectation ?p (\<lambda>M. (1/4)^M + (2 * \<rho> + \<rho>^2) * of_bool (M = 0))"
    by (simp only: sq)
  also have "\<dots> = measure_pmf.expectation ?p (\<lambda>M. (1/4)^M)
      + measure_pmf.expectation ?p (\<lambda>M. (2 * \<rho> + \<rho>^2) * of_bool (M = 0))"
    by (rule Bochner_Integration.integral_add[OF i1 i2])
  also have "measure_pmf.expectation ?p (\<lambda>M. (2 * \<rho> + \<rho>^2) * of_bool (M = 0))
      = (2 * \<rho> + \<rho>^2) * exp (- lam)"
    by (simp add: preg_zero_expectation[OF lam_pos])
  finally have m2: "measure_pmf.expectation ?p (\<lambda>M. (ertl_W M)^2)
      = 3 * dyadic_G 2 lam / (4 * lam^2) + (2 * \<rho> + \<rho>^2) * exp (- lam)"
    by (simp only: preg_quarter[OF lam_pos])
  define h where "h = dyadic_H 2 lam"
  have re: "\<rho> * exp (- lam) = h / (2 * lam^2)" unfolding \<rho>_def h_def by (rule slope_exp)
  have "\<rho> = (h / (2 * lam^2)) * exp lam"
    unfolding \<rho>_def h_def ertl_slope_def by simp
  hence "\<rho>^2 * exp (- lam) = (h / (2 * lam^2))^2 * exp lam * (exp lam * exp (- lam))"
    by (simp add: power2_eq_square)
  also have "exp lam * exp (- lam) = 1" by (simp add: exp_minus)
  finally have r2: "\<rho>^2 * exp (- lam) = (h / (2 * lam^2))^2 * exp lam" by simp
  have "(2 * \<rho> + \<rho>^2) * exp (- lam) = 2 * (\<rho> * exp (- lam)) + \<rho>^2 * exp (- lam)"
    by (simp add: algebra_simps)
  also have "\<dots> = h / lam^2 + (h / (2 * lam^2))^2 * exp lam" unfolding re r2 by simp
  finally have cross: "(2 * \<rho> + \<rho>^2) * exp (- lam) = h / lam^2 + (h / (2 * lam^2))^2 * exp lam" .
  have "PW.var = measure_pmf.expectation ?p (\<lambda>M. (ertl_W M)^2) - PW.mu^2" by (rule PW.var_eq)
  also have "\<dots> = 3 * dyadic_G 2 lam / (4 * lam^2) + (h / lam^2 + (h / (2 * lam^2))^2 * exp lam)
      - (dyadic_G 1 lam / (2 * lam) + h / (2 * lam^2))^2"
    unfolding m2 cross PW_mu h_def ..
  also have "\<dots> = ((3 * dyadic_G 2 lam - (dyadic_G 1 lam)^2 + h^2 * (exp lam - 1) / lam^2
        + 4 * h * (1 - dyadic_G 1 lam / (2 * lam))) / (dyadic_F 1 lam)^2)
      * (dyadic_F 1 lam / (2 * lam))^2"
    by (rule beta_E2_algebra[OF lam_pos dyadic_F1_pos[OF lam_pos]])
  finally show ?thesis unfolding beta_E2_def ertl_T_def h_def .
qed

lemma PW_mu_pos: "0 < PW.mu"
  by (rule PW.mu_pos_if) (rule ertl_W_pos)

lemma PW_var_pos: "0 < PW.var"
proof (rule PW.var_pos_if[of 0 1])
  show "0 \<in> set_pmf (preg_pmf lam)" "1 \<in> set_pmf (preg_pmf lam)"
    by (rule preg_support[OF lam_pos])+
  show "ertl_W 0 \<noteq> ertl_W 1"
    using ertl_slope_nonneg[OF lam_pos] by (simp add: ertl_W_def)
qed

lemma beta_E2_pos: "0 < beta_E2 lam"
proof -
  have "0 < beta_E2 lam * ertl_T^2" using PW_var_pos by (simp only: PW_var)
  thus ?thesis using ertl_T_pos by (simp add: zero_less_mult_iff)
qed

lemma kappa_E_pos: "0 < kappa_E lam"
proof -
  have "0 < kappa_E lam * ertl_T" using PW_mu_pos by (simp only: PW_mu_kappa)
  thus ?thesis using ertl_T_pos by (simp add: zero_less_mult_iff)
qed


subsection \<open>Theorem 4 without adjustment and with the half-line window\<close>

text \<open>The sum of the linearised summands is a lower bound for the denominator.\<close>

lemma ertl_D_ge:
  assumes \<omega>: "\<omega> \<in> set_pmf \<Omega>"
  shows "(\<Sum>j<m. ertl_W (reg j \<omega>)) + real m * (ertl_T - PW.mu) \<le> ertl_D \<omega>"
proof -
  define xh where "xh = real (empty_registers \<omega>) / real m"
  define x0 where "x0 = exp (- lam)"
  define \<rho> where "\<rho> = ertl_slope lam"
  have mpos: "0 < real m" using m_pos by simp
  have xh0: "0 \<le> xh" unfolding xh_def by simp
  have xh1: "xh < 1" unfolding xh_def using empty_registers_less[OF \<omega>] m_pos by simp
  have tan: "ertl_phi x0 + \<rho> * (xh - x0) \<le> ertl_phi xh"
    unfolding x0_def \<rho>_def by (rule phi_tangent[OF lam_pos xh0 xh1])
  have "(\<Sum>j<m. ertl_W (reg j \<omega>)) = (\<Sum>j<m. (1/2)^(reg j \<omega>)) + \<rho> * (\<Sum>j<m. of_bool (reg j \<omega> = 0))"
    unfolding ertl_W_def \<rho>_def by (simp add: sum.distrib sum_distrib_left)
  also have "\<dots> = Z \<omega> + \<rho> * (real m * xh)"
    unfolding Z_def empty_registers_sum[symmetric] xh_def using mpos by simp
  finally have sW: "(\<Sum>j<m. ertl_W (reg j \<omega>)) = Z \<omega> + \<rho> * (real m * xh)" .
  have Tm: "ertl_T - PW.mu = ertl_phi x0 - \<rho> * x0"
    using ertl_T_split by (simp add: x0_def \<rho>_def)
  have "(\<Sum>j<m. ertl_W (reg j \<omega>)) + real m * (ertl_T - PW.mu)
      = Z \<omega> + real m * (ertl_phi x0 + \<rho> * (xh - x0))"
    unfolding sW Tm by (simp add: algebra_simps)
  also have "\<dots> \<le> Z \<omega> + real m * ertl_phi xh"
    using tan mpos by (intro add_left_mono mult_left_mono) simp_all
  finally show ?thesis by (simp only: ertl_D_def xh_def)
qed

text \<open>
  Overestimation is contained in an increasing event of the registers:
  the sum of the linearised summands is small (steps 1 and 2 of the proof
  in the paper; the linearisation is done in the model with \<open>n\<close> items).
\<close>

definition over_set :: "real \<Rightarrow> (nat \<Rightarrow> nat) set" where
  "over_set x = {v. (\<Sum>j<m. ertl_W (v j)) - real m * PW.mu \<le> - x}"

lemma over_set_up: "up_closed m (over_set x)"
  unfolding up_closed_def
proof (intro allI impI)
  fix f g :: "nat \<Rightarrow> nat"
  assume f: "f \<in> over_set x" and fg: "\<forall>j<m. f j \<le> g j"
  have "(\<Sum>j<m. ertl_W (g j)) \<le> (\<Sum>j<m. ertl_W (f j))"
    using fg by (intro sum_mono ertl_W_antimono) simp
  thus "g \<in> over_set x" using f unfolding over_set_def by simp
qed

lemma over_event_le:
  fixes \<epsilon> :: real
  assumes eps: "0 < \<epsilon>"
  shows "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>}
       \<le> measure_pmf.prob (regs_pmf m n) (over_set (real m * ertl_T * \<epsilon> / (1 + \<epsilon>)))"
proof -
  define x where "x = real m * ertl_T * \<epsilon> / (1 + \<epsilon>)"
  have mpos: "0 < real m" using m_pos by simp
  have e1: "0 < 1 + \<epsilon>" using eps by simp
  have incl: "(\<lambda>j\<in>{..<m}. reg j \<omega>) \<in> over_set x"
    if \<omega>: "\<omega> \<in> set_pmf \<Omega>" and ev: "(1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>" for \<omega>
  proof -
    have D: "0 < ertl_D \<omega>" by (rule ertl_D_pos[OF \<omega>])
    have am: "0 < alpha_inf * real m" using alpha_inf_pos mpos by simp
    have "(1 + \<epsilon>) * (alpha_inf * real m / ertl_T) \<le> alpha_inf * real m * real m / ertl_D \<omega>"
      using ev unfolding ertl_centre_def ertl_est_def by (simp add: power2_eq_square)
    hence "(1 + \<epsilon>) * (alpha_inf * real m) * ertl_D \<omega> \<le> alpha_inf * real m * real m * ertl_T"
      using D ertl_T_pos by (simp add: field_simps)
    hence "(alpha_inf * real m) * ((1 + \<epsilon>) * ertl_D \<omega>) \<le> (alpha_inf * real m) * (real m * ertl_T)"
      by (simp add: mult_ac)
    hence "(1 + \<epsilon>) * ertl_D \<omega> \<le> real m * ertl_T"
      by (simp only: mult_le_cancel_left_pos[OF am])
    hence Dle: "ertl_D \<omega> \<le> real m * ertl_T / (1 + \<epsilon>)"
      using e1 by (simp add: field_simps)
    have "(\<Sum>j<m. ertl_W (reg j \<omega>)) + real m * (ertl_T - PW.mu) \<le> real m * ertl_T / (1 + \<epsilon>)"
      by (rule order_trans[OF ertl_D_ge[OF \<omega>] Dle])
    moreover have "real m * ertl_T / (1 + \<epsilon>) - real m * ertl_T = - x"
      unfolding x_def using e1 by (simp add: field_simps)
    ultimately have "(\<Sum>j<m. ertl_W (reg j \<omega>)) - real m * PW.mu \<le> - x"
      by (simp add: algebra_simps)
    moreover have "(\<Sum>j<m. ertl_W ((\<lambda>j\<in>{..<m}. reg j \<omega>) j)) = (\<Sum>j<m. ertl_W (reg j \<omega>))"
      by (intro sum.cong refl) simp
    ultimately show ?thesis unfolding over_set_def by simp
  qed
  have "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>}
      \<le> measure_pmf.prob \<Omega> {\<omega>. (\<lambda>j\<in>{..<m}. reg j \<omega>) \<in> over_set x}"
    by (rule pmf_mono) (use incl in simp)
  thus ?thesis unfolding prob_regs x_def .
qed

text \<open>Bernstein's bound for that event in the Poisson model (step 3 of the proof).\<close>

lemma over_set_poisson:
  fixes \<epsilon> :: real
  assumes eps: "0 < \<epsilon>"
  shows "measure_pmf.prob (prod_pmf {..<m} (\<lambda>_. preg_pmf lam))
           (over_set (real m * ertl_T * \<epsilon> / (1 + \<epsilon>)))
       \<le> exp (- (real m * \<epsilon>^2
            / (2 * (1 + \<epsilon>) * ((1 + \<epsilon>) * beta_E2 lam + kappa_E lam / 3 * \<epsilon>))))"
proof -
  define x where "x = real m * ertl_T * \<epsilon> / (1 + \<epsilon>)"
  have mpos: "0 < real m" using m_pos by simp
  have e1: "0 < 1 + \<epsilon>" using eps by simp
  have x_pos: "0 < x" unfolding x_def using mpos ertl_T_pos eps e1 by simp
  have main: "measure_pmf.prob (prod_pmf {..<m} (\<lambda>_. preg_pmf lam)) (over_set x)
      \<le> exp (- (x^2) / (2 * (real m * PW.var + PW.mu / 3 * x)))"
    unfolding over_set_def by (rule PW.iid_lower_tail[OF PW_mu_pos PW_var_pos m_pos x_pos])
  have k0: "0 \<le> kappa_E lam / 3" using kappa_E_pos by simp
  have rw: "x^2 / (2 * (real m * PW.var + kappa_E lam / 3 * ertl_T * x))
      = real m * \<epsilon>^2 / (2 * (1 + \<epsilon>) * ((1 + \<epsilon>) * (PW.var / ertl_T^2) + kappa_E lam / 3 * \<epsilon>))"
    unfolding x_def by (rule exponent_rewrite[OF mpos ertl_T_pos PW_var_pos e1 eps k0])
  have v: "PW.var / ertl_T^2 = beta_E2 lam" unfolding PW_var using ertl_T_pos by simp
  have mu3: "PW.mu / 3 * x = kappa_E lam / 3 * ertl_T * x" unfolding PW_mu_kappa by simp
  have "- (x^2) / (2 * (real m * PW.var + PW.mu / 3 * x))
      = - (real m * \<epsilon>^2 / (2 * (1 + \<epsilon>) * ((1 + \<epsilon>) * beta_E2 lam + kappa_E lam / 3 * \<epsilon>)))"
    unfolding mu3 v[symmetric] rw[symmetric] by simp
  thus ?thesis using main unfolding x_def by simp
qed

text \<open>
  Theorem 4 of the paper for \<open>t = 0\<close> and \<open>w = \<infinity>\<close>: for every \<open>n, m \<ge> 1\<close> and
  \<open>\<epsilon> > 0\<close>. The divisor is the probability \<open>\<pi>\<^sup>+\<close> of the half-line window
  under the Poisson law with mean \<open>n\<close>.
\<close>

theorem ertl_upper_tail_halfline:
  fixes \<epsilon> :: real
  assumes eps: "0 < \<epsilon>"
  shows "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>}
       \<le> exp (- (real m * \<epsilon>^2
            / (2 * (1 + \<epsilon>) * ((1 + \<epsilon>) * beta_E2 lam + kappa_E lam / 3 * \<epsilon>))))
         / measure_pmf.prob (poisson_pmf (real n)) {n..}"
proof -
  define x where "x = real m * ertl_T * \<epsilon> / (1 + \<epsilon>)"
  define \<pi> where "\<pi> = measure_pmf.prob (poisson_pmf (real n)) {n..}"
  define b where "b = exp (- (real m * \<epsilon>^2
      / (2 * (1 + \<epsilon>) * ((1 + \<epsilon>) * beta_E2 lam + kappa_E lam / 3 * \<epsilon>))))"
  define P where "P = measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>}"
  have pi_pos: "0 < \<pi>" unfolding \<pi>_def using poisson_ge_half[OF n_pos] by simp
  have "measure_pmf.prob (regs_pmf m n) (over_set x) * \<pi>
      \<le> measure_pmf.prob (poi_joint m (real n)) {z. snd z \<in> over_set x}"
    unfolding \<pi>_def by (rule transfer_window_up[OF over_set_up]) auto
  also have "\<dots> = measure_pmf.prob (prod_pmf {..<m} (\<lambda>_. preg_pmf lam)) (over_set x)"
    by (simp only: prob_poi_joint_snd poi_regs_product)
  also have "\<dots> \<le> b" unfolding x_def b_def by (rule over_set_poisson[OF eps])
  finally have tr: "measure_pmf.prob (regs_pmf m n) (over_set x) * \<pi> \<le> b" .
  have "P * \<pi> \<le> measure_pmf.prob (regs_pmf m n) (over_set x) * \<pi>"
    unfolding P_def x_def using pi_pos by (intro mult_right_mono over_event_le[OF eps]) simp
  hence "P * \<pi> \<le> b" using tr by (rule order_trans)
  hence "P \<le> b / \<pi>" using pi_pos by (simp add: pos_le_divide_eq)
  thus ?thesis unfolding P_def b_def \<pi>_def .
qed

text \<open>The same with the factor \<open>2\<close>, which bounds \<open>1 / \<pi>\<^sup>+\<close> for the half-line window.\<close>

theorem ertl_upper_tail:
  fixes \<epsilon> :: real
  assumes eps: "0 < \<epsilon>"
  shows "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>}
       \<le> 2 * exp (- (real m * \<epsilon>^2
            / (2 * (1 + \<epsilon>) * ((1 + \<epsilon>) * beta_E2 lam + kappa_E lam / 3 * \<epsilon>))))"
proof -
  define \<pi> where "\<pi> = measure_pmf.prob (poisson_pmf (real n)) {n..}"
  define b where "b = exp (- (real m * \<epsilon>^2
      / (2 * (1 + \<epsilon>) * ((1 + \<epsilon>) * beta_E2 lam + kappa_E lam / 3 * \<epsilon>))))"
  have half: "1 / 2 \<le> \<pi>" unfolding \<pi>_def by (rule poisson_ge_half[OF n_pos])
  have b0: "0 \<le> b" unfolding b_def by simp
  have "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>} \<le> b / \<pi>"
    unfolding b_def \<pi>_def by (rule ertl_upper_tail_halfline[OF eps])
  also have "\<dots> \<le> b / (1 / 2)" using half b0 by (intro divide_left_mono) simp_all
  also have "\<dots> = 2 * b" by simp
  finally show ?thesis unfolding b_def .
qed

end

end
