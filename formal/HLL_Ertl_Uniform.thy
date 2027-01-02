section \<open>Ertl's estimator: constants that hold at every load, and Corollary 3\<close>

text \<open>
  Theorem 4 holds with constants that depend on the load \<open>\<lambda>\<close>. This theory
  bounds them uniformly (Lemma 10 of the paper): \<open>\<kappa>\<^sub>f \<le> 2.000101\<close> and
  \<open>\<beta>\<^sub>f\<^sup>2 \<le> 1.08\<close> for every \<open>\<lambda> > 0\<close>, and \<open>\<beta>\<^sub>E\<^sup>2 \<le> 1.083\<close>, \<open>\<kappa>\<^sub>E \<le> 1.00063\<close> for
  \<open>\<lambda> \<ge> 5\<close>. As in the paper, small and large loads are treated by hand
  and the range in between by interval arithmetic (the \<open>approximation\<close>
  method), here applied to explicit truncations of the dyadic sums whose
  remainders are bounded first. The three parts of Corollary 3 follow.
\<close>

theory HLL_Ertl_Uniform
  imports HLL_Ertl_Adjusted HLL_Ertl_Bounds
begin

subsection \<open>The dyadic sums \<open>F\<^sub>1\<close> and \<open>F\<^sub>2\<close> at every load\<close>

lemma dyadic_F_bounds:
  fixes l :: real
  assumes l: "0 < l"
  shows "1.4426807 \<le> dyadic_F 1 l" and "dyadic_F 1 l \<le> 1.4427094"
    and "1.4425649 \<le> dyadic_F 2 l" and "dyadic_F 2 l \<le> 1.4428252"
proof -
  note F = dyadic_bounds_at[OF dyadic_sum_bounds_holds l]
  have a: "(1.4426807 :: real) \<le> (1 - 9.9 / 10^6) / ln 2" by (approximation 40)
  show "1.4426807 \<le> dyadic_F 1 l" by (rule order_trans[OF a F(1)])
  have b: "(1 + 9.9 / 10^6) / ln 2 \<le> (1.4427094 :: real)" by (approximation 40)
  show "dyadic_F 1 l \<le> 1.4427094" by (rule order_trans[OF F(2) b])
  have c: "(1.4425649 :: real) \<le> (1 - 9.02 / 10^5) / ln 2" by (approximation 40)
  show "1.4425649 \<le> dyadic_F 2 l" by (rule order_trans[OF c F(3)])
  have d: "(1 + 9.02 / 10^5) / ln 2 \<le> (1.4428252 :: real)" by (approximation 40)
  show "dyadic_F 2 l \<le> 1.4428252" by (rule order_trans[OF F(4) d])
qed


subsection \<open>Truncations of the dyadic sums\<close>

text \<open>The first twelve terms of \<open>G\<^sub>r\<close>, and the first eight and the first three of \<open>H\<^sub>r\<close>.\<close>

definition Gt :: "nat \<Rightarrow> real \<Rightarrow> real" where
  "Gt r l = dterm r l + dterm r (l / 2) + dterm r (l / 4) + dterm r (l / 8) +
     dterm r (l / 16) + dterm r (l / 32) + dterm r (l / 64) + dterm r (l / 128) +
     dterm r (l / 256) + dterm r (l / 512) + dterm r (l / 1024) + dterm r (l / 2048)"

definition Ht8 :: "nat \<Rightarrow> real \<Rightarrow> real" where
  "Ht8 r l = dterm r (2 * l) + dterm r (4 * l) + dterm r (8 * l) + dterm r (16 * l) +
     dterm r (32 * l) + dterm r (64 * l) + dterm r (128 * l) + dterm r (256 * l)"

definition Ht3 :: "nat \<Rightarrow> real \<Rightarrow> real" where
  "Ht3 r l = dterm r (2 * l) + dterm r (4 * l) + dterm r (8 * l)"

lemma Gt_nonneg: "0 < l \<Longrightarrow> 0 \<le> Gt r l"
  unfolding Gt_def by (intro add_nonneg_nonneg dterm_nonneg) simp_all

lemma Ht8_nonneg: "0 < l \<Longrightarrow> 0 \<le> Ht8 r l"
  unfolding Ht8_def by (intro add_nonneg_nonneg dterm_nonneg) simp_all

lemma Ht3_nonneg: "0 < l \<Longrightarrow> 0 \<le> Ht3 r l"
  unfolding Ht3_def by (intro add_nonneg_nonneg dterm_nonneg) simp_all

lemma Gt_bounds:
  fixes l :: real
  assumes l: "0 < l" and r: "0 < r"
  shows "Gt r l \<le> dyadic_G r l"
    and "dyadic_G r l \<le> Gt r l + l^r * ((1/2)^r)^12 / (1 - (1/2)^r)"
proof -
  define g where "g k = dterm r (l * (1/2)^k)" for k :: nat
  have g_fun: "g = (\<lambda>k. dterm r (l * (1/2)^k))" by (rule ext) (rule g_def)
  have sg: "summable g" unfolding g_fun by (rule summable_G[OF l r])
  have G: "dyadic_G r l = (\<Sum>k. g (k + 12)) + (\<Sum>i<12. g i)"
    unfolding dyadic_G_def g_fun[symmetric] by (rule suminf_split_initial_segment[OF sg])
  have s12: "(\<Sum>i<12. g i) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9
      + g 10 + g 11"
    by (simp add: eval_nat_numeral)
  have gv: "g 0 = dterm r l" "g 1 = dterm r (l / 2)" "g 2 = dterm r (l / 4)"
    "g 3 = dterm r (l / 8)" "g 4 = dterm r (l / 16)" "g 5 = dterm r (l / 32)"
    "g 6 = dterm r (l / 64)" "g 7 = dterm r (l / 128)" "g 8 = dterm r (l / 256)"
    "g 9 = dterm r (l / 512)" "g 10 = dterm r (l / 1024)" "g 11 = dterm r (l / 2048)"
    by (simp_all add: g_def power_one_over)
  have main: "(\<Sum>i<12. g i) = Gt r l" unfolding s12 gv Gt_def ..
  have t0: "0 \<le> (\<Sum>k. g (k + 12))"
  proof (rule suminf_nonneg)
    show "summable (\<lambda>k. g (k + 12))" by (rule summable_ignore_initial_segment[OF sg])
    show "0 \<le> g (k + 12)" for k unfolding g_def using l by (intro dterm_nonneg) simp
  qed
  have t1: "(\<Sum>k. g (k + 12)) \<le> l^r * ((1/2)^r)^12 / (1 - (1/2)^r)"
    unfolding g_def by (rule G_tail_bounds(1)[OF less_imp_le[OF l] r])
  show "Gt r l \<le> dyadic_G r l" unfolding G main using t0 by simp
  show "dyadic_G r l \<le> Gt r l + l^r * ((1/2)^r)^12 / (1 - (1/2)^r)"
    unfolding G main using t1 by simp
qed

text \<open>
  For \<open>r \<le> 2\<close>: once \<open>\<lambda> 2\<^sup>J \<ge> 20\<close>, the terms of \<open>H\<^sub>r\<close> after the first \<open>J\<close>
  add up to less than \<open>10\<^sup>-\<^sup>8\<close>.
\<close>

lemma dyadic_H_truncate:
  fixes l :: real
  assumes r: "r \<le> 2" and l: "0 < l" and big: "20 \<le> l * 2^J"
  shows "(\<Sum>k<J. dterm r (l * 2^(Suc k))) \<le> dyadic_H r l"
    and "dyadic_H r l \<le> (\<Sum>k<J. dterm r (l * 2^(Suc k))) + 1 / 10^8"
proof -
  define f where "f k = dterm r (l * 2^(Suc k))" for k :: nat
  have f_fun: "f = (\<lambda>k. dterm r (l * 2^(Suc k)))" by (rule ext) (rule f_def)
  have sm: "summable f" unfolding f_fun by (rule summable_H[OF l])
  have split: "dyadic_H r l = (\<Sum>k. f (k + J)) + (\<Sum>i<J. f i)"
    unfolding dyadic_H_def f_fun[symmetric] by (rule suminf_split_initial_segment[OF sm])
  define L where "L = l * 2^J"
  define q where "q = exp (- L)"
  have L20: "20 \<le> L" unfolding L_def by (rule big)
  have L0: "0 \<le> L" using L20 by simp
  have q0: "0 < q" and q1: "q < 1" unfolding q_def using L20 by simp_all
  have qn: "norm q < 1" using q0 q1 by simp
  have t0: "0 \<le> (\<Sum>k. f (k + J))"
  proof (rule suminf_nonneg)
    show "summable (\<lambda>k. f (k + J))" by (rule summable_ignore_initial_segment[OF sm])
    show "0 \<le> f (k + J)" for k unfolding f_def using l by (intro dterm_nonneg) simp
  qed
  have tail: "(\<Sum>k. f (k + J)) \<le> q / (1 - q)"
  proof -
    have sg: "summable (\<lambda>k. q * q^k)" by (intro summable_mult summable_geometric qn)
    have "(\<Sum>k. f (k + J)) \<le> (\<Sum>k. q * q^k)"
    proof (rule suminf_le)
      show "summable (\<lambda>k. f (k + J))" by (rule summable_ignore_initial_segment[OF sm])
      show "summable (\<lambda>k. q * q^k)" by (rule sg)
      fix k :: nat
      define u where "u = l * 2^(Suc (k + J))"
      have ue: "u = 2 * L * 2^k" by (simp add: u_def L_def power_add mult_ac)
      have "Suc k \<le> 2^k" by (rule Suc_leI[OF less_exp])
      hence "real (Suc k) \<le> real (2^k)" by (rule of_nat_mono)
      hence k2: "real k + 1 \<le> 2^k" by simp
      have "2 * L * (real k + 1) \<le> 2 * L * 2^k" using k2 L0 by (intro mult_left_mono) auto
      hence bigu: "2 * L * (real k + 1) \<le> u" by (simp only: ue)
      have "40 * 1 \<le> 2 * L * (real k + 1)" using L20 by (intro mult_mono) auto
      hence u40: "40 \<le> u" using bigu by simp
      have "f (k + J) = dterm r u" by (simp add: f_def u_def)
      also have "\<dots> \<le> exp (- u / 2)" by (rule dterm_le_exp_half[OF r u40])
      also have "\<dots> \<le> exp (- L * (real k + 1))" using bigu by simp
      also have "\<dots> = q * q^k"
      proof -
        have "q^k = exp (real k * (- L))" unfolding q_def by (rule exp_of_nat_mult[symmetric])
        hence "q * q^k = exp (- L + real k * (- L))" unfolding q_def by (simp only: exp_add)
        moreover have "- L + real k * (- L) = - L * (real k + 1)" by (simp add: algebra_simps)
        ultimately show ?thesis by simp
      qed
      finally show "f (k + J) \<le> q * q^k" .
    qed
    moreover have "(\<Sum>k. q * q^k) = q * (\<Sum>k. q^k)"
      by (rule suminf_mult[OF summable_geometric[OF qn]])
    moreover have "(\<Sum>k. q^k) = 1 / (1 - q)" by (rule suminf_geometric[OF qn])
    ultimately show ?thesis by simp
  qed
  have small: "q / (1 - q) \<le> 1 / 10^8"
  proof -
    have "q \<le> exp (- 20)" unfolding q_def using L20 by simp
    also have "\<dots> \<le> (3 / 10^9 :: real)" by (approximation 40)
    finally have qle: "q \<le> 3 / 10^9" .
    have "q / (1 - q) \<le> (3 / 10^9) / (1 - 3 / 10^9)"
      using q0 qle by (intro frac_le) simp_all
    also have "\<dots> \<le> (1 / 10^8 :: real)" by simp
    finally show ?thesis .
  qed
  show "(\<Sum>k<J. dterm r (l * 2^(Suc k))) \<le> dyadic_H r l"
    unfolding split f_fun[symmetric] using t0 by simp
  show "dyadic_H r l \<le> (\<Sum>k<J. dterm r (l * 2^(Suc k))) + 1 / 10^8"
    unfolding split f_fun[symmetric] using order_trans[OF tail small] by simp
qed

lemma Ht8_bounds:
  fixes l :: real
  assumes r: "r \<le> 2" and l: "0.15 \<le> l"
  shows "Ht8 r l \<le> dyadic_H r l" and "dyadic_H r l \<le> Ht8 r l + 1 / 10^8"
proof -
  define h where "h k = dterm r (l * 2^(Suc k))" for k :: nat
  have h_fun: "h = (\<lambda>k. dterm r (l * 2^(Suc k)))" by (rule ext) (rule h_def)
  have lp: "0 < l" using l by simp
  have big: "20 \<le> l * 2^8" using l by simp
  have s8: "(\<Sum>i<8. h i) = h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7"
    by (simp add: eval_nat_numeral)
  have hv: "h 0 = dterm r (2 * l)" "h 1 = dterm r (4 * l)" "h 2 = dterm r (8 * l)"
    "h 3 = dterm r (16 * l)" "h 4 = dterm r (32 * l)" "h 5 = dterm r (64 * l)"
    "h 6 = dterm r (128 * l)" "h 7 = dterm r (256 * l)"
    by (simp_all add: h_def mult.commute)
  have main: "(\<Sum>k<8. dterm r (l * 2^(Suc k))) = Ht8 r l"
    unfolding h_fun[symmetric] s8 hv Ht8_def ..
  show "Ht8 r l \<le> dyadic_H r l"
    using dyadic_H_truncate(1)[OF r lp big] by (simp only: main)
  show "dyadic_H r l \<le> Ht8 r l + 1 / 10^8"
    using dyadic_H_truncate(2)[OF r lp big] by (simp only: main)
qed

lemma Ht3_bounds:
  fixes l :: real
  assumes r: "r \<le> 2" and l: "5 \<le> l"
  shows "Ht3 r l \<le> dyadic_H r l" and "dyadic_H r l \<le> Ht3 r l + 1 / 10^8"
proof -
  define h where "h k = dterm r (l * 2^(Suc k))" for k :: nat
  have h_fun: "h = (\<lambda>k. dterm r (l * 2^(Suc k)))" by (rule ext) (rule h_def)
  have lp: "0 < l" using l by simp
  have big: "20 \<le> l * 2^3" using l by simp
  have s3: "(\<Sum>i<3. h i) = h 0 + h 1 + h 2" by (simp add: eval_nat_numeral)
  have hv: "h 0 = dterm r (2 * l)" "h 1 = dterm r (4 * l)" "h 2 = dterm r (8 * l)"
    by (simp_all add: h_def mult.commute)
  have main: "(\<Sum>k<3. dterm r (l * 2^(Suc k))) = Ht3 r l"
    unfolding h_fun[symmetric] s3 hv Ht3_def ..
  show "Ht3 r l \<le> dyadic_H r l"
    using dyadic_H_truncate(1)[OF r lp big] by (simp only: main)
  show "dyadic_H r l \<le> Ht3 r l + 1 / 10^8"
    using dyadic_H_truncate(2)[OF r lp big] by (simp only: main)
qed


subsection \<open>The interval computations\<close>

text \<open>
  An upper bound for \<open>F\<^sub>1\<^sup>2 \<beta>\<^sub>f\<^sup>2\<close> on \<open>[0.15, 8]\<close> and one for \<open>F\<^sub>1\<^sup>2 \<beta>\<^sub>E\<^sup>2\<close> on
  \<open>[5, 8]\<close>, in terms of the truncations. The splitting depths were chosen
  by a numerical experiment; the method verifies every bound stated here.
\<close>

definition Nf_hat :: "real \<Rightarrow> real" where
  "Nf_hat l = 3 * (Gt 2 l + l^2 / 12582912) - (Gt 1 l)^2
     + (Ht8 2 l + 1 / 10^8)^2 * exp l / 2
     + 4 * (Ht8 2 l + 1 / 10^8) * (1 - Gt 1 l / (2 * l))
     - Gt 2 l * (Gt 2 l + 2 * Ht8 2 l) / l"

definition NE_hat :: "real \<Rightarrow> real" where
  "NE_hat l = 3 * (1.4428252 - Ht3 2 l) - (1.4426807 - (Ht3 1 l + 1 / 10^8))^2
     + (Ht3 2 l + 1 / 10^8)^2 * exp l / l^2
     + 4 * (Ht3 2 l + 1 / 10^8) * (1 - (1.4426807 - (Ht3 1 l + 1 / 10^8)) / (2 * l))"

lemma Nf_hat_a: "l \<in> {0.15..0.5} \<Longrightarrow> Nf_hat l \<le> 2.2478"
  unfolding Nf_hat_def Gt_def Ht8_def dterm_def power_one_right
  by (approximation 30 splitting: l=6)

lemma Nf_hat_b: "l \<in> {0.5..2} \<Longrightarrow> Nf_hat l \<le> 2.2478"
  unfolding Nf_hat_def Gt_def Ht8_def dterm_def power_one_right
  by (approximation 30 splitting: l=8)

lemma Nf_hat_c: "l \<in> {2..8} \<Longrightarrow> Nf_hat l \<le> 2.2478"
  unfolding Nf_hat_def Gt_def Ht8_def dterm_def power_one_right
  by (approximation 30 splitting: l=8)

lemma Nf_hat_le:
  assumes "0.15 \<le> l" "l \<le> 8"
  shows "Nf_hat l \<le> 2.2478"
proof -
  have "l \<in> {0.15..0.5} \<or> l \<in> {0.5..2} \<or> l \<in> {2..8}" using assms by auto
  thus ?thesis using Nf_hat_a Nf_hat_b Nf_hat_c by blast
qed

lemma NE_hat_le: "l \<in> {5..8} \<Longrightarrow> NE_hat l \<le> 2.25407"
  unfolding NE_hat_def Ht3_def dterm_def power_one_right
  by (approximation 30 splitting: l=7)


subsection \<open>Two inequalities for the numerators\<close>

lemma exp_taylor_rem:
  fixes l :: real
  assumes "0 \<le> l"
  shows "exp l - 1 - l \<le> l^2 * exp l / 2"
proof -
  define g where "g = (\<lambda>x::real. x^2 / 2 - 1 + (1 + x) * exp (- x))"
  define E where "E = exp l"
  define Ei where "Ei = exp (- l)"
  have EEi: "Ei * E = 1" unfolding E_def Ei_def by (simp add: exp_minus)
  have "g 0 \<le> g l"
  proof (rule DERIV_nonneg_imp_nondecreasing[OF assms])
    fix y :: real
    assume y: "0 \<le> y" "y \<le> l"
    have "(g has_real_derivative (y - y * exp (- y))) (at y)"
      unfolding g_def by (auto intro!: derivative_eq_intros simp: algebra_simps)
    moreover have "0 \<le> y - y * exp (- y)"
    proof -
      have "exp (- y) \<le> 1" using y by simp
      hence "y * exp (- y) \<le> y * 1" using y by (intro mult_left_mono)
      thus ?thesis by simp
    qed
    ultimately show "\<exists>d. (g has_real_derivative d) (at y) \<and> 0 \<le> d" by blast
  qed
  hence "0 \<le> l^2 / 2 - 1 + (1 + l) * Ei" by (simp add: g_def Ei_def)
  hence nn: "0 \<le> (l^2 / 2 - 1 + (1 + l) * Ei) * E"
    unfolding E_def by (intro mult_nonneg_nonneg) simp_all
  have "(l^2 / 2 - 1 + (1 + l) * Ei) * E = (l^2 / 2 - 1) * E + (1 + l) * (Ei * E)"
    by (simp add: algebra_simps)
  hence "(l^2 / 2 - 1 + (1 + l) * Ei) * E = (l^2 / 2 - 1) * E + (1 + l)"
    by (simp only: EEi mult_1_right)
  hence "0 \<le> (l^2 / 2 - 1) * E + (1 + l)" using nn by simp
  thus ?thesis unfolding E_def by (simp add: algebra_simps)
qed

text \<open>
  The numerator of \<open>\<beta>\<^sub>f\<^sup>2\<close>, bounded from enclosures of the dyadic sums. The
  two terms of order \<open>1/\<lambda>\<close> are combined first, as in the paper.
\<close>

lemma beta_f_numerator:
  fixes l G1 G2 H2 g1 g2lo g2hi h2lo h2hi :: real
  assumes l: "0 < l"
    and g1: "0 \<le> g1" "g1 \<le> G1" "G1 \<le> 2 * l"
    and g2: "0 \<le> g2lo" "g2lo \<le> G2" "G2 \<le> g2hi"
    and h2: "0 \<le> h2lo" "h2lo \<le> H2" "H2 \<le> h2hi"
  shows "3 * G2 - G1^2 + H2^2 * (exp l - 1) / l^2 + 4 * H2 * (1 - G1 / (2 * l)) - (G2 + H2)^2 / l
       \<le> 3 * g2hi - g1^2 + h2hi^2 * exp l / 2 + 4 * h2hi * (1 - g1 / (2 * l))
         - g2lo * (g2lo + 2 * h2lo) / l"
proof -
  define E where "E = exp l"
  define R where "R = (E - 1 - l) / l^2"
  have l0: "l \<noteq> 0" using l by simp
  have H2_0: "0 \<le> H2" using h2 by simp
  have G2_0: "0 \<le> G2" using g2 by simp
  have "1 + l \<le> E" unfolding E_def by (rule exp_ge_add_one_self)
  hence R0: "0 \<le> R" unfolding R_def by simp
  have R1: "R \<le> E / 2"
  proof -
    have "E - 1 - l \<le> l^2 * E / 2" unfolding E_def by (rule exp_taylor_rem) (use l in simp)
    hence "(E - 1 - l) / l^2 \<le> (l^2 * E / 2) / l^2" by (intro divide_right_mono) simp_all
    thus ?thesis unfolding R_def using l0 by simp
  qed
  define A1 where "A1 = H2^2 * (E - 1) / l^2"
  define A2 where "A2 = (G2 + H2)^2 / l"
  define A3 where "A3 = H2^2 * R"
  define A4 where "A4 = G2 * (G2 + 2 * H2) / l"
  define A5 where "A5 = 4 * H2 * (1 - G1 / (2 * l))"
  define B3 where "B3 = h2hi^2 * E / 2"
  define B4 where "B4 = g2lo * (g2lo + 2 * h2lo) / l"
  define B5 where "B5 = 4 * h2hi * (1 - g1 / (2 * l))"
  have a: "A1 - A2 = A3 - A4"
    unfolding A1_def A2_def A3_def A4_def R_def using l0 by (simp add: field_simps power2_eq_square)
  have "H2^2 * R \<le> h2hi^2 * (E / 2)"
  proof (rule mult_mono)
    show "H2^2 \<le> h2hi^2" using H2_0 h2 by (intro power_mono)
    show "R \<le> E / 2" by (rule R1)
    show "0 \<le> h2hi^2" by simp
    show "0 \<le> R" by (rule R0)
  qed
  hence c: "A3 \<le> B3" unfolding A3_def B3_def by simp
  have d: "B4 \<le> A4"
    unfolding A4_def B4_def using l g2 h2 G2_0
    by (intro divide_right_mono mult_mono add_mono) simp_all
  have f: "g1^2 \<le> G1^2" using g1 by (intro power_mono)
  have g: "A5 \<le> B5"
    unfolding A5_def B5_def
  proof (rule mult_mono)
    show "4 * H2 \<le> 4 * h2hi" using h2 by simp
    have "g1 / (2 * l) \<le> G1 / (2 * l)" using g1 l by (intro divide_right_mono) simp_all
    thus "1 - G1 / (2 * l) \<le> 1 - g1 / (2 * l)" by simp
    show "0 \<le> 4 * h2hi" using H2_0 h2 by simp
    have "G1 / (2 * l) \<le> 1" using g1 l by simp
    thus "0 \<le> 1 - G1 / (2 * l)" by simp
  qed
  have "3 * G2 - G1^2 + A1 + A5 - A2 \<le> 3 * g2hi - g1^2 + B3 + B5 - B4"
    using a c d f g g2(3) by linarith
  thus ?thesis unfolding A1_def A2_def A5_def B3_def B4_def B5_def E_def .
qed

lemma beta_E_numerator:
  fixes l G1 G2 H2 g1 g2hi h2hi :: real
  assumes l: "0 < l"
    and g1: "0 \<le> g1" "g1 \<le> G1" "G1 \<le> 2 * l"
    and g2: "G2 \<le> g2hi"
    and h2: "0 \<le> H2" "H2 \<le> h2hi"
  shows "3 * G2 - G1^2 + H2^2 * (exp l - 1) / l^2 + 4 * H2 * (1 - G1 / (2 * l))
       \<le> 3 * g2hi - g1^2 + h2hi^2 * exp l / l^2 + 4 * h2hi * (1 - g1 / (2 * l))"
proof -
  define A1 where "A1 = H2^2 * (exp l - 1) / l^2"
  define A5 where "A5 = 4 * H2 * (1 - G1 / (2 * l))"
  define B1 where "B1 = h2hi^2 * exp l / l^2"
  define B5 where "B5 = 4 * h2hi * (1 - g1 / (2 * l))"
  have c: "A1 \<le> B1"
    unfolding A1_def B1_def
  proof (rule divide_right_mono)
    show "H2^2 * (exp l - 1) \<le> h2hi^2 * exp l"
    proof (rule mult_mono)
      show "H2^2 \<le> h2hi^2" using h2 by (intro power_mono)
      show "exp l - 1 \<le> exp l" by simp
      show "0 \<le> h2hi^2" by simp
      show "0 \<le> exp l - 1" using l by simp
    qed
    show "0 \<le> l^2" by simp
  qed
  have f: "g1^2 \<le> G1^2" using g1 by (intro power_mono)
  have g: "A5 \<le> B5"
    unfolding A5_def B5_def
  proof (rule mult_mono)
    show "4 * H2 \<le> 4 * h2hi" using h2 by simp
    have "g1 / (2 * l) \<le> G1 / (2 * l)" using g1 l by (intro divide_right_mono) simp_all
    thus "1 - G1 / (2 * l) \<le> 1 - g1 / (2 * l)" by simp
    show "0 \<le> 4 * h2hi" using h2 by simp
    have "G1 / (2 * l) \<le> 1" using g1 l by simp
    thus "0 \<le> 1 - G1 / (2 * l)" by simp
  qed
  have "3 * G2 - G1^2 + A1 + A5 \<le> 3 * g2hi - g1^2 + B1 + B5"
    using c f g g2 by linarith
  thus ?thesis unfolding A1_def A5_def B1_def B5_def .
qed

lemma from_numerator:
  fixes l N c :: real
  assumes l: "0 < l" and N: "N \<le> c * 1.4426807^2" and c: "0 \<le> c"
  shows "N / (dyadic_F 1 l)^2 \<le> c"
proof -
  define F where "F = dyadic_F 1 l"
  have F1: "1.4426807 \<le> F" unfolding F_def by (rule dyadic_F_bounds(1)[OF l])
  have "1.4426807^2 \<le> F^2" using F1 by (intro power_mono) simp_all
  hence "c * 1.4426807^2 \<le> c * F^2" using c by (intro mult_left_mono)
  hence "N \<le> c * F^2" using N by (rule order_trans[rotated])
  moreover have "0 < F^2" using F1 by simp
  ultimately show ?thesis unfolding F_def[symmetric] by (simp add: pos_divide_le_eq)
qed


subsection \<open>Lemma 10 (c): the fully adjusted variance constant\<close>

lemma beta_f2_eq:
  fixes l :: real
  shows "beta_t2 1 l = (3 * dyadic_G 2 l - (dyadic_G 1 l)^2
        + (dyadic_H 2 l)^2 * (exp l - 1) / l^2
        + 4 * dyadic_H 2 l * (1 - dyadic_G 1 l / (2 * l))
        - (dyadic_G 2 l + dyadic_H 2 l)^2 / l) / (dyadic_F 1 l)^2"
  unfolding beta_t2_def beta_E2_def dyadic_F_def[of 2] by (simp add: diff_divide_distrib)

lemma dyadic_G1_ge:
  fixes l :: real
  assumes l: "0 < l"
  shows "2 * l * exp (- l) \<le> dyadic_G 1 l"
proof -
  let ?p = "preg_pmf l"
  have i1: "integrable (measure_pmf ?p) (\<lambda>M. of_bool (M = 0) :: real)"
    by (rule measure_pmf.integrable_const_bound[where B = 1]) simp_all
  have i2: "integrable (measure_pmf ?p) (\<lambda>M. (1/2 :: real)^M)"
    by (rule measure_pmf.integrable_const_bound[where B = 1]) (simp_all add: power_le_one)
  have "measure_pmf.expectation ?p (\<lambda>M. of_bool (M = 0) :: real)
      \<le> measure_pmf.expectation ?p (\<lambda>M. (1/2 :: real)^M)"
  proof (rule integral_mono[OF i1 i2])
    fix M :: nat
    show "of_bool (M = 0) \<le> (1/2 :: real)^M" by (cases "M = 0") simp_all
  qed
  hence "exp (- l) \<le> dyadic_G 1 l / (2 * l)"
    by (simp only: preg_zero_expectation[OF l] preg_half[OF l])
  thus ?thesis using l by (simp add: pos_le_divide_eq mult.commute)
qed

lemma beta_f2_small:
  fixes l :: real
  assumes l: "0 < l" and ls: "l \<le> 0.15"
  shows "beta_t2 1 l \<le> 1.08"
proof -
  define G1 where "G1 = dyadic_G 1 l"
  define G2 where "G2 = dyadic_G 2 l"
  define H2 where "H2 = dyadic_H 2 l"
  define g1 where "g1 = 2 * l * (1 - l)"
  define NN where "NN = 3 * G2 - G1^2 + H2^2 * (exp l - 1) / l^2
      + 4 * H2 * (1 - G1 / (2 * l)) - (G2 + H2)^2 / l"
  have g1_0: "0 \<le> g1" unfolding g1_def using l ls by simp
  have g1_G: "g1 \<le> G1"
  proof -
    have "1 - l \<le> exp (- l)" using exp_ge_add_one_self[of "- l"] by simp
    hence "2 * l * (1 - l) \<le> 2 * l * exp (- l)" using l by (intro mult_left_mono) simp_all
    thus ?thesis unfolding g1_def G1_def using dyadic_G1_ge[OF l] by linarith
  qed
  have G1_l: "G1 \<le> 2 * l" unfolding G1_def by (rule dyadic_G1_le_linear[OF l])
  have G2_0: "0 \<le> G2" unfolding G2_def using dyadic_G_pos[OF l, of 2] by simp
  have G2_l: "G2 \<le> 4/3 * l^2" unfolding G2_def by (rule dyadic_G2_le_square[OF l])
  have H2_0: "0 \<le> H2" unfolding H2_def by (rule dyadic_H_nonneg[OF l])
  have H2_F: "H2 \<le> 1.4428252"
  proof -
    have "H2 \<le> dyadic_F 2 l" unfolding H2_def dyadic_F_def using G2_0[unfolded G2_def] by simp
    thus ?thesis by (rule order_trans[OF _ dyadic_F_bounds(4)[OF l]])
  qed
  define a0 :: real where "a0 = 4 * 0.15^2"
  define c0 :: real where "c0 = 1.4428252^2 * 1.1619 / 2"
  define d0 :: real where "d0 = 4 * 1.4428252 * 0.15"
  define A where "A = 3 * (4/3 * l^2)"
  define C where "C = 1.4428252^2 * exp l / 2"
  define D where "D = 4 * 1.4428252 * (1 - g1 / (2 * l))"
  have "NN \<le> 3 * (4/3 * l^2) - g1^2 + 1.4428252^2 * exp l / 2
        + 4 * 1.4428252 * (1 - g1 / (2 * l)) - 0 * (0 + 2 * 0) / l"
    unfolding NN_def
    by (rule beta_f_numerator[OF l g1_0 g1_G G1_l order_refl G2_0 G2_l order_refl H2_0 H2_F])
  hence N0: "NN \<le> A - g1^2 + C + D"
    unfolding A_def C_def D_def by (simp only: mult_zero_left div_0 diff_zero)
  have q: "1 - g1 / (2 * l) = l" unfolding g1_def using l by (simp add: field_simps)
  have l2: "l^2 \<le> 0.15^2" using l ls by (intro power_mono) simp_all
  have "exp l \<le> exp 0.15" using ls by simp
  also have "\<dots> \<le> (1.1619 :: real)" by (approximation 20)
  finally have el: "exp l \<le> 1.1619" .
  have t1: "A \<le> a0" unfolding A_def a0_def using l2 by simp
  have t2: "C \<le> c0" unfolding C_def c0_def using el by (intro divide_right_mono mult_left_mono) simp_all
  have t3: "D \<le> d0" unfolding D_def d0_def q using ls by (intro mult_left_mono) simp_all
  have t4: "0 \<le> g1^2" by simp
  have "NN \<le> a0 + c0 + d0" using N0 t1 t2 t3 t4 by linarith
  also have "a0 + c0 + d0 \<le> 1.08 * 1.4426807^2"
    unfolding a0_def c0_def d0_def by (simp add: power2_eq_square)
  finally have "NN \<le> 1.08 * 1.4426807^2" .
  hence "NN / (dyadic_F 1 l)^2 \<le> 1.08" by (rule from_numerator[OF l]) simp
  thus ?thesis unfolding beta_f2_eq NN_def G1_def G2_def H2_def .
qed

lemma beta_f2_mid:
  fixes l :: real
  assumes l1: "0.15 \<le> l" and l2: "l \<le> 8"
  shows "beta_t2 1 l \<le> 1.08"
proof -
  have l: "0 < l" using l1 by simp
  define G1 where "G1 = dyadic_G 1 l"
  define G2 where "G2 = dyadic_G 2 l"
  define H2 where "H2 = dyadic_H 2 l"
  define NN where "NN = 3 * G2 - G1^2 + H2^2 * (exp l - 1) / l^2
      + 4 * H2 * (1 - G1 / (2 * l)) - (G2 + H2)^2 / l"
  have g1a: "Gt 1 l \<le> G1" unfolding G1_def by (rule Gt_bounds(1)[OF l]) simp
  have g2a: "Gt 2 l \<le> G2" unfolding G2_def by (rule Gt_bounds(1)[OF l]) simp
  have p24: "((1/2 :: real)^2)^12 = 1 / 16777216" by (simp add: power2_eq_square power_divide)
  have p2: "1 - (1/2 :: real)^2 = 3/4" by (simp add: power2_eq_square)
  have cst: "l^2 * ((1/2)^2)^12 / (1 - (1/2)^2) = l^2 / 12582912" unfolding p24 p2 by simp
  have "G2 \<le> Gt 2 l + l^2 * ((1/2)^2)^12 / (1 - (1/2)^2)"
    unfolding G2_def by (rule Gt_bounds(2)[OF l]) simp
  hence g2b: "G2 \<le> Gt 2 l + l^2 / 12582912" by (simp only: cst)
  have h2a: "Ht8 2 l \<le> H2" unfolding H2_def by (rule Ht8_bounds(1)[OF _ l1]) simp
  have h2b: "H2 \<le> Ht8 2 l + 1 / 10^8" unfolding H2_def by (rule Ht8_bounds(2)[OF _ l1]) simp
  have G1_l: "G1 \<le> 2 * l" unfolding G1_def by (rule dyadic_G1_le_linear[OF l])
  have "NN \<le> Nf_hat l"
    unfolding NN_def Nf_hat_def
    by (rule beta_f_numerator[OF l Gt_nonneg[OF l] g1a G1_l Gt_nonneg[OF l] g2a g2b
          Ht8_nonneg[OF l] h2a h2b])
  also have "\<dots> \<le> 2.2478" by (rule Nf_hat_le[OF l1 l2])
  also have "\<dots> \<le> (1.08 * 1.4426807^2 :: real)" by (simp add: power2_eq_square)
  finally have "NN \<le> 1.08 * 1.4426807^2" .
  hence "NN / (dyadic_F 1 l)^2 \<le> 1.08" by (rule from_numerator[OF l]) simp
  thus ?thesis unfolding beta_f2_eq NN_def G1_def G2_def H2_def .
qed

lemma beta_f2_large:
  fixes l :: real
  assumes l8: "8 \<le> l"
  shows "beta_t2 1 l \<le> 1.08"
proof -
  have l: "0 < l" using l8 by simp
  have "0 \<le> (dyadic_F 2 l)^2 / (l * (dyadic_F 1 l)^2)" using l by simp
  hence "beta_t2 1 l \<le> beta_E2 l" unfolding beta_t2_def by simp
  also have "\<dots> \<le> 1.0798" by (rule beta_E2_le_8[OF l8])
  finally show ?thesis by simp
qed

theorem beta_f2_le:
  fixes l :: real
  assumes l: "0 < l"
  shows "beta_t2 1 l \<le> 1.08"
proof (cases "l \<le> 0.15")
  case True
  show ?thesis by (rule beta_f2_small[OF l True])
next
  case False
  hence l1: "0.15 \<le> l" by simp
  show ?thesis
  proof (cases "l \<le> 8")
    case True
    show ?thesis by (rule beta_f2_mid[OF l1 True])
  next
    case False
    hence "8 \<le> l" by simp
    thus ?thesis by (rule beta_f2_large)
  qed
qed


subsection \<open>Lemma 10 (a): the fully adjusted scale constant\<close>

lemma kappa_f_le_ratio:
  fixes l :: real
  assumes l: "0 < l"
  shows "kappa_t 1 l \<le> 1 + dyadic_F 2 l / dyadic_F 1 l"
proof -
  define F1 where "F1 = dyadic_F 1 l"
  define G1 where "G1 = dyadic_G 1 l"
  define G2 where "G2 = dyadic_G 2 l"
  define H2 where "H2 = dyadic_H 2 l"
  have F1_pos: "0 < F1" unfolding F1_def by (rule dyadic_F1_pos[OF l])
  have F1_0: "F1 \<noteq> 0" using F1_pos by simp
  have l0: "l \<noteq> 0" using l by simp
  have G1F: "G1 \<le> F1" unfolding G1_def F1_def by (rule dyadic_G_le_F[OF l])
  have G2_0: "0 \<le> G2" unfolding G2_def using dyadic_G_pos[OF l, of 2] by simp
  have aux: "(g1 + h2 / l) / F + 1 * ((g2 + h2) / F) * (1 - 1 / l) = (g1 + (g2 + h2) - g2 / l) / F"
    if "l \<noteq> 0" "F \<noteq> 0" for g1 g2 h2 F :: real
    using that by (simp add: field_simps)
  have "kappa_t 1 l = (G1 + (G2 + H2) - G2 / l) / F1"
    unfolding kappa_t_def kappa_E_def dyadic_F_def[of 2] F1_def[symmetric] G1_def[symmetric]
      G2_def[symmetric] H2_def[symmetric]
    by (rule aux[OF l0 F1_0])
  also have "\<dots> \<le> (F1 + (G2 + H2)) / F1"
  proof (rule divide_right_mono)
    have "0 \<le> G2 / l" using G2_0 l by simp
    thus "G1 + (G2 + H2) - G2 / l \<le> F1 + (G2 + H2)" using G1F by linarith
    show "0 \<le> F1" using F1_pos by simp
  qed
  also have "\<dots> = 1 + (G2 + H2) / F1" using F1_0 by (simp add: add_divide_distrib)
  finally show ?thesis unfolding F1_def G2_def H2_def dyadic_F_def[of 2] .
qed

theorem kappa_f_le:
  fixes l :: real
  assumes l: "0 < l"
  shows "kappa_t 1 l \<le> 2.000101"
proof -
  define F1 where "F1 = dyadic_F 1 l"
  define F2 where "F2 = dyadic_F 2 l"
  note B = dyadic_F_bounds[OF l]
  have F1_lo: "1.4426807 \<le> F1" unfolding F1_def by (rule B(1))
  have F2_hi: "F2 \<le> 1.4428252" unfolding F2_def by (rule B(4))
  have F2_0: "0 \<le> F2" unfolding F2_def using B(3) by simp
  have "kappa_t 1 l \<le> 1 + F2 / F1" unfolding F1_def F2_def by (rule kappa_f_le_ratio[OF l])
  also have "\<dots> \<le> 1 + 1.4428252 / 1.4426807"
    using F2_0 F2_hi F1_lo by (intro add_left_mono frac_le) simp_all
  also have "\<dots> \<le> 2.000101" by simp
  finally show ?thesis .
qed


subsection \<open>Lemma 10 (b): the constants without adjustment for \<open>\<lambda> \<ge> 5\<close>\<close>

lemma beta_E2_mid:
  fixes l :: real
  assumes l5: "5 \<le> l" and l8: "l \<le> 8"
  shows "beta_E2 l \<le> 1.083"
proof -
  have l: "0 < l" using l5 by simp
  define F1 where "F1 = dyadic_F 1 l"
  define F2 where "F2 = dyadic_F 2 l"
  define G1 where "G1 = dyadic_G 1 l"
  define G2 where "G2 = dyadic_G 2 l"
  define H1 where "H1 = dyadic_H 1 l"
  define H2 where "H2 = dyadic_H 2 l"
  define g1 where "g1 = 1.4426807 - (Ht3 1 l + 1 / 10^8)"
  define NN where "NN = 3 * G2 - G1^2 + H2^2 * (exp l - 1) / l^2 + 4 * H2 * (1 - G1 / (2 * l))"
  note B = dyadic_F_bounds[OF l]
  have G1e: "G1 = F1 - H1" unfolding G1_def F1_def H1_def dyadic_F_def by simp
  have G2e: "G2 = F2 - H2" unfolding G2_def F2_def H2_def dyadic_F_def by simp
  have h1a: "Ht3 1 l \<le> H1" unfolding H1_def by (rule Ht3_bounds(1)[OF _ l5]) simp
  have h1b: "H1 \<le> Ht3 1 l + 1 / 10^8" unfolding H1_def by (rule Ht3_bounds(2)[OF _ l5]) simp
  have h2a: "Ht3 2 l \<le> H2" unfolding H2_def by (rule Ht3_bounds(1)[OF _ l5]) simp
  have h2b: "H2 \<le> Ht3 2 l + 1 / 10^8" unfolding H2_def by (rule Ht3_bounds(2)[OF _ l5]) simp
  have H2_0: "0 \<le> H2" unfolding H2_def by (rule dyadic_H_nonneg[OF l])
  have g1G: "g1 \<le> G1"
    unfolding g1_def G1e by (rule diff_mono[OF B(1)[folded F1_def] h1b])
  have g1_0: "0 \<le> g1"
  proof -
    have "H1 \<le> 10 * exp (- 10) + 20 * exp (- 20) + exp (- 20) / (1 - exp (- 20))"
      unfolding H1_def using dyadic_H_le[of 1 l] l5 by (simp add: dterm_def)
    also have "\<dots> \<le> (1 / 1000 :: real)" by (approximation 30)
    finally have "Ht3 1 l \<le> 1 / 1000" using h1a by simp
    hence "Ht3 1 l + 1 / 10^8 \<le> 1 / 1000 + 1 / 10^8" by (rule add_right_mono)
    also have "\<dots> \<le> (1.4426807 :: real)" by simp
    finally show ?thesis unfolding g1_def by simp
  qed
  have G2b: "G2 \<le> 1.4428252 - Ht3 2 l"
    unfolding G2e by (rule diff_mono[OF B(4)[folded F2_def] h2a])
  have G1_l: "G1 \<le> 2 * l" unfolding G1_def by (rule dyadic_G1_le_linear[OF l])
  have "NN \<le> NE_hat l"
    unfolding NN_def NE_hat_def g1_def[symmetric]
    by (rule beta_E_numerator[OF l g1_0 g1G G1_l G2b H2_0 h2b])
  also have "\<dots> \<le> 2.25407" by (rule NE_hat_le) (use l5 l8 in simp)
  also have "\<dots> \<le> (1.083 * 1.4426807^2 :: real)" by (simp add: power2_eq_square)
  finally have "NN \<le> 1.083 * 1.4426807^2" .
  hence "NN / (dyadic_F 1 l)^2 \<le> 1.083" by (rule from_numerator[OF l]) simp
  thus ?thesis unfolding beta_E2_def NN_def G1_def G2_def H2_def .
qed

theorem beta_E2_le_5:
  fixes l :: real
  assumes l5: "5 \<le> l"
  shows "beta_E2 l \<le> 1.083"
proof (cases "l \<le> 8")
  case True
  show ?thesis by (rule beta_E2_mid[OF l5 True])
next
  case False
  hence "8 \<le> l" by simp
  hence "beta_E2 l \<le> 1.0798" by (rule beta_E2_le_8)
  thus ?thesis by simp
qed

theorem kappa_E_le_5:
  fixes l :: real
  assumes l5: "5 \<le> l"
  shows "kappa_E l \<le> 1.00063"
proof -
  have l: "0 < l" using l5 by simp
  define F1 where "F1 = dyadic_F 1 l"
  define H2 where "H2 = dyadic_H 2 l"
  have F1_lo: "1.4426807 \<le> F1" unfolding F1_def by (rule dyadic_F_bounds(1)[OF l])
  have F1_pos: "0 < F1" using F1_lo by simp
  have F1_0: "F1 \<noteq> 0" using F1_pos by simp
  have H2_0: "0 \<le> H2" unfolding H2_def by (rule dyadic_H_nonneg[OF l])
  have H2_1: "H2 \<le> 4.541 / 10^3"
  proof -
    have "H2 \<le> 100 * exp (- 10) + 400 * exp (- 20) + exp (- 20) / (1 - exp (- 20))"
      unfolding H2_def using dyadic_H_le[of 2 l] l5 by (simp add: dterm_def)
    also have "\<dots> \<le> (4.541 / 10^3 :: real)" by (approximation 40)
    finally show ?thesis .
  qed
  have G1F: "dyadic_G 1 l \<le> F1" unfolding F1_def by (rule dyadic_G_le_F[OF l])
  define c :: real where "c = (4.541 / 10^3) / 5"
  have q: "H2 / l \<le> c"
    unfolding c_def using H2_0 H2_1 l5 by (intro frac_le) simp_all
  have c0: "0 \<le> c" unfolding c_def by simp
  have aux: "(F + c) / F = 1 + c / F" if "F \<noteq> 0" for F :: real
    using that by (simp add: add_divide_distrib)
  have "kappa_E l = (dyadic_G 1 l + H2 / l) / F1"
    unfolding kappa_E_def F1_def H2_def ..
  also have "\<dots> \<le> (F1 + c) / F1"
    by (intro divide_right_mono add_mono G1F q) (use F1_pos in simp)
  also have "\<dots> = 1 + c / F1" by (rule aux[OF F1_0])
  also have "\<dots> \<le> 1 + c / 1.4426807"
    using F1_lo c0 by (intro add_left_mono divide_left_mono) simp_all
  also have "\<dots> \<le> 1.00063" unfolding c_def by simp
  finally show ?thesis .
qed


subsection \<open>Corollary 3\<close>

lemma ratio_mono:
  fixes x y a b :: real
  assumes x: "0 < x" and xy: "x \<le> y" and a: "0 < a" and b: "0 \<le> b"
  shows "x^2 / (a + b * x) \<le> y^2 / (a + b * y)"
proof -
  have y: "0 < y" using x xy by simp
  have dx: "0 < a + b * x" using a b x by (intro add_pos_nonneg mult_nonneg_nonneg) simp_all
  have dy: "0 < a + b * y" using a b y by (intro add_pos_nonneg mult_nonneg_nonneg) simp_all
  have s: "x^2 \<le> y^2" using x xy by (intro power_mono) simp_all
  have p1: "x^2 * a \<le> y^2 * a" using s a by (intro mult_right_mono) simp_all
  have "x * (x * y * b) \<le> y * (x * y * b)"
    using xy x y b by (intro mult_right_mono mult_nonneg_nonneg) simp_all
  hence p2: "x^2 * (b * y) \<le> y^2 * (b * x)" by (simp add: power2_eq_square mult_ac)
  have cross: "x^2 * (a + b * y) \<le> y^2 * (a + b * x)" using p1 p2 by (simp add: algebra_simps)
  have "x^2 / (a + b * x) = (x^2 * (a + b * y)) / ((a + b * x) * (a + b * y))"
    using dy by simp
  also have "\<dots> \<le> (y^2 * (a + b * x)) / ((a + b * x) * (a + b * y))"
    using dx dy by (intro divide_right_mono cross) simp
  also have "\<dots> = y^2 / (a + b * y)" using dx by simp
  finally show ?thesis .
qed

lemma point_exponent:
  fixes M x d b k :: real
  assumes d: "0 < d"
  shows "M * (x / d)^2 / (2 * (b + k * (x / d))) = M * x^2 / (2 * d * (b * d + k * x))"
proof -
  have d0: "d \<noteq> 0" using d by simp
  have a: "b + k * (x / d) = (b * d + k * x) / d" using d0 by (simp add: field_simps)
  show ?thesis
  proof (cases "b * d + k * x = 0")
    case True
    thus ?thesis unfolding a by simp
  next
    case False
    thus ?thesis unfolding a using d0 by (simp add: field_simps power2_eq_square)
  qed
qed

context hll
begin

lemma lam_ge_5:
  assumes "5 * m \<le> n"
  shows "5 \<le> lam"
proof -
  have "5 * real m \<le> real n" using assms by (metis of_nat_mono of_nat_mult of_nat_numeral)
  thus ?thesis unfolding lam_def using m_pos by (simp add: pos_le_divide_eq)
qed

text \<open>
  Corollary 3 (a): full adjustment, conditioning on the number of items
  being exactly \<open>n\<close>. For all \<open>n, m \<ge> 1\<close> and \<open>\<epsilon> > 0\<close>.
\<close>

theorem ertl_upper_tail_point:
  fixes \<epsilon> :: real
  assumes eps: "0 < \<epsilon>"
  shows "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>}
       \<le> exp 1 * sqrt (real n)
         * exp (- (real m * \<epsilon>^2 / (2 * (1 + \<epsilon>) * (1.08 * (1 + \<epsilon>) + 0.667 * \<epsilon>))))"
proof -
  define e where "e = \<epsilon> / (1 + \<epsilon>)"
  define \<beta> where "\<beta> = beta_t2 1 lam"
  define \<kappa> where "\<kappa> = kappa_t 1 lam"
  define \<pi> where "\<pi> = measure_pmf.prob (poisson_pmf (real n)) {n..n + 0}"
  define P where "P = measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>}"
  define d1 where "d1 = 2 * (\<beta> + \<kappa> / 3 * e)"
  define d2 where "d2 = 2 * (1.08 + 0.667 * e)"
  define c where "c = exp 1 * sqrt (real n)"
  have e1: "0 < 1 + \<epsilon>" using eps by simp
  have e_pos: "0 < e" unfolding e_def using eps e1 by simp
  have e_eq: "e = \<epsilon> / (1 + \<epsilon>) - 1 * (dyadic_F 2 lam / dyadic_F 1 lam) * (real (0::nat) / real n)"
    by (simp add: e_def)
  have main: "P \<le> exp (- (real m * e^2 / d1)) / \<pi>"
    unfolding P_def d1_def \<beta>_def \<kappa>_def \<pi>_def
    by (rule ertl_upper_tail_window[OF eps _ _ e_eq e_pos]) simp_all
  have \<beta>0: "0 \<le> \<beta>" unfolding \<beta>_def by (rule beta_t2_nonneg)
  have \<beta>1: "\<beta> \<le> 1.08" unfolding \<beta>_def by (rule beta_f2_le[OF lam_pos])
  have \<kappa>0: "0 < \<kappa>" unfolding \<kappa>_def by (rule kappa_t_pos) simp_all
  have "\<kappa> \<le> 2.000101" unfolding \<kappa>_def by (rule kappa_f_le[OF lam_pos])
  hence \<kappa>1: "\<kappa> / 3 \<le> 0.667" by simp
  have "0 < \<beta> + \<kappa> / 3 * e" using \<beta>0 \<kappa>0 e_pos by (intro add_nonneg_pos mult_pos_pos) simp_all
  hence d1_pos: "0 < d1" unfolding d1_def by simp
  have "\<beta> + \<kappa> / 3 * e \<le> 1.08 + 0.667 * e"
    using \<beta>1 \<kappa>1 e_pos by (intro add_mono mult_right_mono) simp_all
  hence d12: "d1 \<le> d2" unfolding d1_def d2_def by simp
  have "real m * e^2 / d2 \<le> real m * e^2 / d1"
    using d1_pos d12 by (intro divide_left_mono mult_pos_pos) auto
  hence ex: "exp (- (real m * e^2 / d1)) \<le> exp (- (real m * e^2 / d2))" by simp
  have c_pos: "0 < c" unfolding c_def using n_pos by simp
  have "1 / c \<le> pmf (poisson_pmf (real n)) n" unfolding c_def by (rule poisson_point[OF n_pos])
  hence pi1: "1 / c \<le> \<pi>" unfolding \<pi>_def by (simp add: measure_pmf_single)
  have pi_pos: "0 < \<pi>" using pi1 c_pos by (intro less_le_trans[OF _ pi1]) simp
  have "P \<le> exp (- (real m * e^2 / d1)) / \<pi>" by (rule main)
  also have "\<dots> \<le> exp (- (real m * e^2 / d2)) / \<pi>"
    using ex pi_pos by (intro divide_right_mono) simp_all
  also have "\<dots> \<le> exp (- (real m * e^2 / d2)) / (1 / c)"
    using pi1 pi_pos c_pos by (intro divide_left_mono mult_pos_pos) simp_all
  also have "\<dots> = c * exp (- (real m * e^2 / d2))" by simp
  finally have fin: "P \<le> c * exp (- (real m * e^2 / d2))" .
  have ee: "real m * e^2 / d2
      = real m * \<epsilon>^2 / (2 * (1 + \<epsilon>) * (1.08 * (1 + \<epsilon>) + 0.667 * \<epsilon>))"
    unfolding e_def d2_def by (rule point_exponent[OF e1])
  show ?thesis using fin unfolding ee P_def c_def .
qed

text \<open>
  Corollary 3 (b): full adjustment, window of width about \<open>2 \<surd>n\<close>. For
  all \<open>n, m \<ge> 1\<close> and \<open>\<epsilon> > 0\<close> for which the reduced deviation \<open>\<eta>\<close> is
  positive.
\<close>

theorem ertl_upper_tail_sqrt:
  fixes \<epsilon> \<eta> :: real
  assumes eps: "0 < \<epsilon>"
    and eta_def: "\<eta> = \<epsilon> / (1 + \<epsilon>) - 2.01 / sqrt (real n)"
    and eta: "0 < \<eta>"
  shows "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>}
       \<le> 10 / 3 * exp (- (real m * \<eta>^2 / (2 * (1.08 + 0.667 * \<eta>))))"
proof -
  define s where "s = sqrt (real n)"
  define x where "x = 2 * s"
  define w where "w = nat \<lceil>x\<rceil> - 1"
  define F1 where "F1 = dyadic_F 1 lam"
  define F2 where "F2 = dyadic_F 2 lam"
  define ew where "ew = \<epsilon> / (1 + \<epsilon>) - 1 * (F2 / F1) * (real w / real n)"
  define \<beta> where "\<beta> = beta_t2 1 lam"
  define \<kappa> where "\<kappa> = kappa_t 1 lam"
  define \<pi> where "\<pi> = measure_pmf.prob (poisson_pmf (real n)) {n..n + w}"
  define P where "P = measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>}"
  have rn: "1 \<le> real n" using n_pos by simp
  have s1: "1 \<le> s" unfolding s_def using rn by simp
  have s0: "0 < s" using s1 by simp
  have ss: "real n = s * s" unfolding s_def by simp
  have x2: "2 \<le> x" unfolding x_def using s1 by simp
  have c1: "1 \<le> \<lceil>x\<rceil>"
  proof -
    have "0 < \<lceil>x\<rceil>" using x2 by (simp add: zero_less_ceiling)
    thus ?thesis by simp
  qed
  have nc: "1 \<le> nat \<lceil>x\<rceil>" using nat_mono[OF c1] by simp
  have "real w = real (nat \<lceil>x\<rceil>) - 1" unfolding w_def using nc by (simp add: of_nat_diff)
  moreover have "real (nat \<lceil>x\<rceil>) = of_int \<lceil>x\<rceil>" using c1 by simp
  ultimately have w1: "real w + 1 = of_int \<lceil>x\<rceil>" by simp
  have wlo: "x \<le> real w + 1" unfolding w1 by (rule le_of_int_ceiling)
  have whi: "real w \<le> x" using ceiling_correct[of x] w1 by linarith
  have "x^2 \<le> (real w + 1)^2" using wlo x2 by (intro power_mono) simp_all
  moreover have "x^2 = 4 * real n" unfolding x_def ss by (simp add: power2_eq_square)
  ultimately have win: "4 * real n \<le> (real w + 1)^2" by simp
  have pi: "3 / 10 \<le> \<pi>" unfolding \<pi>_def by (rule poisson_window_sqrt[OF n_pos win])
  have pi_pos: "0 < \<pi>" using pi by simp
  note B = dyadic_F_bounds[OF lam_pos]
  have F1_lo: "1.4426807 \<le> F1" unfolding F1_def by (rule B(1))
  have F2_hi: "F2 \<le> 1.4428252" unfolding F2_def by (rule B(4))
  have F2_0: "0 \<le> F2" unfolding F2_def using B(3) by simp
  have "F2 / F1 \<le> 1.4428252 / 1.4426807" using F2_0 F2_hi F1_lo by (intro frac_le) simp_all
  also have "\<dots> \<le> (1.0002 :: real)" by simp
  finally have ratio: "F2 / F1 \<le> 1.0002" .
  have ratio0: "0 \<le> F2 / F1" using F2_0 F1_lo by simp
  have wn: "real w / real n \<le> 2 / s"
  proof -
    have "real w / real n \<le> x / real n" using whi by (intro divide_right_mono) simp_all
    also have "\<dots> = 2 / s" unfolding x_def ss using s0 by simp
    finally show ?thesis .
  qed
  have q0: "0 \<le> real w / real n" by simp
  have "(F2 / F1) * (real w / real n) \<le> 1.0002 * (2 / s)"
  proof (rule mult_mono)
    show "F2 / F1 \<le> 1.0002" by (rule ratio)
    show "real w / real n \<le> 2 / s" by (rule wn)
    show "(0::real) \<le> 1.0002" by simp
    show "0 \<le> real w / real n" by (rule q0)
  qed
  also have "1.0002 * (2 / s) = 2.0004 / s" by simp
  also have "\<dots> \<le> 2.01 / s" using s0 by (intro divide_right_mono) simp_all
  finally have "(F2 / F1) * (real w / real n) \<le> 2.01 / s" .
  hence sub: "1 * (F2 / F1) * (real w / real n) \<le> 2.01 / s" by (simp only: mult_1)
  have eta_le: "\<eta> \<le> ew" unfolding eta_def ew_def s_def[symmetric] using sub by simp
  have ew_pos: "0 < ew" using eta eta_le by simp
  define d1 where "d1 = 2 * (\<beta> + \<kappa> / 3 * ew)"
  define d2 where "d2 = 2 * (1.08 + 0.667 * ew)"
  have main: "P \<le> exp (- (real m * ew^2 / d1)) / \<pi>"
    unfolding P_def d1_def \<beta>_def \<kappa>_def \<pi>_def
    by (rule ertl_upper_tail_window[OF eps _ _ ew_def[unfolded F1_def F2_def] ew_pos]) simp_all
  have \<beta>0: "0 \<le> \<beta>" unfolding \<beta>_def by (rule beta_t2_nonneg)
  have \<beta>1: "\<beta> \<le> 1.08" unfolding \<beta>_def by (rule beta_f2_le[OF lam_pos])
  have \<kappa>0: "0 < \<kappa>" unfolding \<kappa>_def by (rule kappa_t_pos) simp_all
  have "\<kappa> \<le> 2.000101" unfolding \<kappa>_def by (rule kappa_f_le[OF lam_pos])
  hence \<kappa>1: "\<kappa> / 3 \<le> 0.667" by simp
  have "0 < \<beta> + \<kappa> / 3 * ew" using \<beta>0 \<kappa>0 ew_pos by (intro add_nonneg_pos mult_pos_pos) simp_all
  hence d1_pos: "0 < d1" unfolding d1_def by simp
  have "\<beta> + \<kappa> / 3 * ew \<le> 1.08 + 0.667 * ew"
    using \<beta>1 \<kappa>1 ew_pos by (intro add_mono mult_right_mono) simp_all
  hence d12: "d1 \<le> d2" unfolding d1_def d2_def by simp
  have r1: "real m * ew^2 / d2 \<le> real m * ew^2 / d1"
    using d1_pos d12 by (intro divide_left_mono mult_pos_pos) auto
  have "\<eta>^2 / (1.08 + 0.667 * \<eta>) \<le> ew^2 / (1.08 + 0.667 * ew)"
    by (rule ratio_mono[OF eta eta_le]) simp_all
  hence "real m / 2 * (\<eta>^2 / (1.08 + 0.667 * \<eta>)) \<le> real m / 2 * (ew^2 / (1.08 + 0.667 * ew))"
    by (intro mult_left_mono) simp_all
  hence r2: "real m * \<eta>^2 / (2 * (1.08 + 0.667 * \<eta>)) \<le> real m * ew^2 / d2"
    unfolding d2_def by simp
  have "real m * \<eta>^2 / (2 * (1.08 + 0.667 * \<eta>)) \<le> real m * ew^2 / d1"
    by (rule order_trans[OF r2 r1])
  hence ex: "exp (- (real m * ew^2 / d1)) \<le> exp (- (real m * \<eta>^2 / (2 * (1.08 + 0.667 * \<eta>))))"
    by simp
  have "P \<le> exp (- (real m * ew^2 / d1)) / \<pi>" by (rule main)
  also have "\<dots> \<le> exp (- (real m * \<eta>^2 / (2 * (1.08 + 0.667 * \<eta>)))) / \<pi>"
    using ex pi_pos by (intro divide_right_mono) simp_all
  also have "\<dots> \<le> exp (- (real m * \<eta>^2 / (2 * (1.08 + 0.667 * \<eta>)))) / (3 / 10)"
    using pi pi_pos by (intro divide_left_mono mult_pos_pos) simp_all
  also have "\<dots> = 10 / 3 * exp (- (real m * \<eta>^2 / (2 * (1.08 + 0.667 * \<eta>))))" by simp
  finally show ?thesis unfolding P_def .
qed

text \<open>Corollary 3 (c): no adjustment, half-line window, for \<open>n \<ge> 5 m\<close>.\<close>

theorem ertl_upper_tail_5:
  fixes \<epsilon> :: real
  assumes n5: "5 * m \<le> n" and eps: "0 < \<epsilon>"
  shows "measure_pmf.prob \<Omega> {\<omega>. (1 + \<epsilon>) * ertl_centre \<le> ertl_est \<omega>}
       \<le> 2 * exp (- (real m * \<epsilon>^2 / (2 * (1 + \<epsilon>) * (1.083 * (1 + \<epsilon>) + 0.334 * \<epsilon>))))"
proof -
  have l5: "5 \<le> lam" by (rule lam_ge_5[OF n5])
  define \<beta> where "\<beta> = beta_E2 lam"
  define \<kappa> where "\<kappa> = kappa_E lam"
  define d1 where "d1 = 2 * (1 + \<epsilon>) * ((1 + \<epsilon>) * \<beta> + \<kappa> / 3 * \<epsilon>)"
  define d2 where "d2 = 2 * (1 + \<epsilon>) * ((1 + \<epsilon>) * 1.083 + 0.334 * \<epsilon>)"
  have \<beta>0: "0 < \<beta>" unfolding \<beta>_def by (rule beta_E2_pos)
  have \<kappa>0: "0 < \<kappa>" unfolding \<kappa>_def by (rule kappa_E_pos)
  have \<beta>1: "\<beta> \<le> 1.083" unfolding \<beta>_def by (rule beta_E2_le_5[OF l5])
  have \<kappa>1: "\<kappa> \<le> 1.00063" unfolding \<kappa>_def by (rule kappa_E_le_5[OF l5])
  have in_pos: "0 < (1 + \<epsilon>) * \<beta> + \<kappa> / 3 * \<epsilon>"
    using eps \<beta>0 \<kappa>0 by (intro add_pos_pos mult_pos_pos) auto
  have d1_pos: "0 < d1" unfolding d1_def using eps in_pos by simp
  have a: "(1 + \<epsilon>) * \<beta> \<le> (1 + \<epsilon>) * 1.083" using \<beta>1 eps by (intro mult_left_mono) auto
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

end

end
