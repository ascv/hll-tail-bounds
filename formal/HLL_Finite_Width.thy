section \<open>Ertl's estimator: registers of finite width\<close>

text \<open>
  This theory proves Proposition 1 of the paper. An implementation stores
  \<open>min (M\<^sub>j, q + 1)\<close> in place of the register \<open>M\<^sub>j\<close>, and Ertl's estimator
  for such registers has a second correction term, for the registers that
  have reached the cap \<open>q + 1\<close>. The proposition is a statement about every
  outcome, with no probability in it: the two denominators differ by at
  most \<open>C' 2\<^sup>-\<^sup>(\<^sup>q\<^sup>+\<^sup>1\<^sup>)\<close>, where \<open>C'\<close> is the number of registers at the cap,
  and hence the reciprocals of the two estimates differ by at most
  \<open>1 / (\<alpha>\<^sub>\<infinity> m 2\<^sup>q\<^sup>+\<^sup>1)\<close>.

  The denominator \<open>D\<^sub>q\<close> is defined from the capped registers alone. It
  vanishes exactly when every register has reached the cap (for an outcome
  in the support of the model); the paper then sets the estimate to \<open>\<infinity>\<close>
  and its reciprocal to \<open>0\<close>. Here the reciprocal is \<open>D\<^sub>q / (\<alpha>\<^sub>\<infinity> m\<^sup>2)\<close>, and
  the estimate takes values in the extended reals.

  The last subsection is Remark ``Finite hash width'' of the paper, which
  applies to every estimator: the capped and the uncapped registers
  differ with probability at most \<open>n 2\<^sup>-\<^sup>(\<^sup>q\<^sup>+\<^sup>1\<^sup>)\<close>.
\<close>

theory HLL_Finite_Width
  imports HLL_Ertl
begin

subsection \<open>The correction for the registers at the cap\<close>

definition ertl_tau :: "real \<Rightarrow> real" where
  "ertl_tau x = (1 - x - (\<Sum>k. (1 - x powr ((1/2)^(Suc k)))^2 * (1/2)^(Suc k))) / 3"

lemma tau_term:
  fixes x :: real
  assumes x: "0 \<le> x" "x \<le> 1"
  shows "(1 - x powr ((1/2)^(Suc k)))^2 \<le> (1 - x)^2"
proof -
  define a :: real where "a = (1/2)^(Suc k)"
  have a0: "0 \<le> a" unfolding a_def by simp
  have a1: "a \<le> 1" unfolding a_def by (rule power_le_one) simp_all
  have "x powr 1 \<le> x powr a" by (rule powr_mono'[OF a1 x])
  hence lo: "x \<le> x powr a" using x by simp
  have hi: "x powr a \<le> 1" by (rule powr_le1[OF a0]) (use x in simp)
  have "(1 - x powr a)^2 \<le> (1 - x)^2" by (rule power_mono) (use lo hi in simp_all)
  thus ?thesis by (simp only: a_def)
qed

lemma tau_series:
  fixes x :: real
  assumes x: "0 \<le> x" "x \<le> 1"
  shows "0 \<le> (\<Sum>k. (1 - x powr ((1/2)^(Suc k)))^2 * (1/2)^(Suc k))"
    and "(\<Sum>k. (1 - x powr ((1/2)^(Suc k)))^2 * (1/2)^(Suc k)) \<le> (1 - x)^2"
proof -
  define f where "f = (\<lambda>k::nat. (1 - x powr ((1/2)^(Suc k)))^2 * (1/2)^(Suc k))"
  define g where "g = (\<lambda>k::nat. (1 - x)^2 * (1/2)^(Suc k))"
  have f0: "0 \<le> f k" for k unfolding f_def by simp
  have fg: "f k \<le> g k" for k
    unfolding f_def g_def by (intro mult_right_mono tau_term[OF x]) simp
  have gs: "g sums ((1 - x)^2 * 1)"
    unfolding g_def by (rule sums_mult[OF power_half_series])
  have sg: "summable g" using gs by (rule sums_summable)
  have sf: "summable f"
    by (rule summable_comparison_test'[OF sg, where N = 0]) (use f0 fg in simp)
  have "0 \<le> suminf f" by (rule suminf_nonneg[OF sf f0])
  thus "0 \<le> (\<Sum>k. (1 - x powr ((1/2)^(Suc k)))^2 * (1/2)^(Suc k))" by (simp only: f_def)
  have "suminf f \<le> suminf g" by (rule suminf_le[OF fg sf sg])
  also have "suminf g = (1 - x)^2" using sums_unique[OF gs] by simp
  finally show "(\<Sum>k. (1 - x powr ((1/2)^(Suc k)))^2 * (1/2)^(Suc k)) \<le> (1 - x)^2"
    by (simp only: f_def)
qed

lemma tau_bounds:
  fixes x :: real
  assumes x: "0 \<le> x" "x \<le> 1"
  shows "0 \<le> ertl_tau x" and "ertl_tau x \<le> (1 - x) / 3"
proof -
  define S where "S = (\<Sum>k. (1 - x powr ((1/2)^(Suc k)))^2 * (1/2)^(Suc k))"
  have S0: "0 \<le> S" and S1: "S \<le> (1 - x)^2" unfolding S_def by (rule tau_series[OF x])+
  have "(1 - x)^2 = (1 - x) * (1 - x)" by (simp add: power2_eq_square)
  also have "\<dots> \<le> (1 - x) * 1" by (intro mult_left_mono) (use x in simp_all)
  finally have S2: "S \<le> 1 - x" using S1 by simp
  have t: "ertl_tau x = (1 - x - S) / 3" by (simp only: ertl_tau_def S_def)
  show "0 \<le> ertl_tau x" unfolding t using S2 by simp
  show "ertl_tau x \<le> (1 - x) / 3" unfolding t using S0 by simp
qed

lemma tau_0: "ertl_tau 0 = 0"
proof -
  have "(\<Sum>k. (1 - (0::real) powr ((1/2)^(Suc k)))^2 * (1/2)^(Suc k)) = (\<Sum>k. (1/2)^(Suc k))"
    by simp
  also have "\<dots> = (1::real)" using sums_unique[OF power_half_series] by simp
  finally show ?thesis by (simp only: ertl_tau_def) simp
qed

lemma phi_0: "ertl_phi 0 = 0"
  by (simp add: ertl_phi_def power_0_left)

text \<open>Two facts about reciprocals, for the change of thresholds.\<close>

lemma recip_ge:
  fixes E y d :: real
  assumes E: "0 < E" and y: "0 < y" and d: "0 \<le> d" and h: "1 / E \<le> 1 / y + d"
  shows "y / (1 + y * d) \<le> E"
proof -
  define a where "a = (1 + y * d) / y"
  have yd: "0 \<le> y * d" using y d by simp
  have a_eq: "1 / y + d = a" unfolding a_def using y by (simp add: field_simps)
  have "0 < 1 / E" using E by simp
  hence "inverse a \<le> inverse (1 / E)" using h unfolding a_eq by (intro le_imp_inverse_le) simp_all
  moreover have "inverse a = y / (1 + y * d)" unfolding a_def by simp
  moreover have "inverse (1 / E) = E" by simp
  ultimately show ?thesis by simp
qed

lemma recip_le:
  fixes E y d :: real
  assumes E: "0 < E" and y: "0 < y" and d: "y * d < 1" and h: "1 / y - d \<le> 1 / E"
  shows "E \<le> y / (1 - y * d)"
proof -
  define a where "a = (1 - y * d) / y"
  have a_eq: "1 / y - d = a" unfolding a_def using y by (simp add: field_simps)
  have apos: "0 < a" unfolding a_def using y d by simp
  have "inverse (1 / E) \<le> inverse a" using h unfolding a_eq by (intro le_imp_inverse_le apos)
  moreover have "inverse a = y / (1 - y * d)" unfolding a_def by simp
  moreover have "inverse (1 / E) = E" by simp
  ultimately show ?thesis by simp
qed


context hll
begin

subsection \<open>Capped registers and the estimator for them\<close>

text \<open>
  The capped register, the number \<open>C\<^sub>k\<close> of capped registers that hold the
  value \<open>k\<close>, and the denominator \<open>D\<^sub>q\<close> of the estimator. The number of
  registers at the cap is \<open>C' = C\<^bsub>q+1\<^esub>\<close>.
\<close>

definition creg :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<times> nat) \<Rightarrow> nat" where
  "creg q j \<omega> = min (reg j \<omega>) (Suc q)"

definition ccount :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<times> nat) \<Rightarrow> nat" where
  "ccount q k \<omega> = card {j. j < m \<and> creg q j \<omega> = k}"

definition ertl_Dq :: "nat \<Rightarrow> (nat \<Rightarrow> nat \<times> nat) \<Rightarrow> real" where
  "ertl_Dq q \<omega> =
     real m * (real (ccount q 0 \<omega>) / real m + ertl_phi (real (ccount q 0 \<omega>) / real m))
     + (\<Sum>k = 1..q. real (ccount q k \<omega>) * (1/2)^k)
     + real m * ertl_tau (1 - real (ccount q (Suc q) \<omega>) / real m) * (1/2)^q"

text \<open>
  The reciprocal of the estimate \<open>\<alpha>\<^sub>\<infinity> m\<^sup>2 / D\<^sub>q\<close>, and the estimate itself, which
  is \<open>\<infinity>\<close> when the denominator vanishes.
\<close>

definition ertl_rec_q :: "nat \<Rightarrow> (nat \<Rightarrow> nat \<times> nat) \<Rightarrow> real" where
  "ertl_rec_q q \<omega> = ertl_Dq q \<omega> / (alpha_inf * (real m)^2)"

definition ertl_est_q :: "nat \<Rightarrow> (nat \<Rightarrow> nat \<times> nat) \<Rightarrow> ereal" where
  "ertl_est_q q \<omega> = (if ertl_Dq q \<omega> = 0 then \<infinity>
     else ereal (alpha_inf * (real m)^2 / ertl_Dq q \<omega>))"

lemma ccount_low:
  assumes "k \<le> q"
  shows "ccount q k \<omega> = card {j. j < m \<and> reg j \<omega> = k}"
proof -
  have "{j. j < m \<and> creg q j \<omega> = k} = {j. j < m \<and> reg j \<omega> = k}"
    using assms by (auto simp: creg_def min_def)
  thus ?thesis by (simp only: ccount_def)
qed

lemma ccount_0: "ccount q 0 \<omega> = empty_registers \<omega>"
  unfolding empty_registers_def by (rule ccount_low) simp

lemma ccount_cap: "ccount q (Suc q) \<omega> = card {j. j < m \<and> q < reg j \<omega>}"
proof -
  have "{j. j < m \<and> creg q j \<omega> = Suc q} = {j. j < m \<and> q < reg j \<omega>}"
    by (auto simp: creg_def min_def)
  thus ?thesis by (simp only: ccount_def)
qed

lemma ccount_le: "ccount q k \<omega> \<le> m"
proof -
  have "card {j. j < m \<and> creg q j \<omega> = k} \<le> card {..<m}" by (intro card_mono) auto
  thus ?thesis by (simp add: ccount_def)
qed


subsection \<open>The sum of the register weights, by the value of the register\<close>

lemma count_sum:
  "(\<Sum>j<m. of_bool (P j) * c) = real (card {j. j < m \<and> P j}) * c" for c :: real
proof -
  have s: "{..<m} \<inter> {j. P j} = {j. j < m \<and> P j}" by auto
  have c: "(\<Sum>j<m. (of_bool (P j) :: real)) = real (card ({..<m} \<inter> {j. P j}))" by simp
  have "(\<Sum>j<m. of_bool (P j) * c) = (\<Sum>j<m. of_bool (P j)) * c" by (simp only: sum_distrib_right)
  thus ?thesis by (simp only: c s)
qed

definition cap_tail :: "nat \<Rightarrow> (nat \<Rightarrow> nat \<times> nat) \<Rightarrow> real" where
  "cap_tail q \<omega> = (\<Sum>j<m. of_bool (q < reg j \<omega>) * (1/2)^(reg j \<omega>))"

lemma Z_split:
  "Z \<omega> = real (empty_registers \<omega>) + (\<Sum>k = 1..q. real (ccount q k \<omega>) * (1/2)^k) + cap_tail q \<omega>"
proof -
  have per: "(1/2 :: real)^r = (\<Sum>k\<le>q. of_bool (r = k) * (1/2)^k) + of_bool (q < r) * (1/2)^r"
    for r :: nat
  proof -
    have "(\<Sum>k\<le>q. of_bool (r = k) * (1/2 :: real)^k) = (\<Sum>k\<in>{..q}. if r = k then (1/2)^k else 0)"
      by (intro sum.cong) auto
    also have "\<dots> = (if r \<in> {..q} then (1/2)^r else 0)" by (rule sum.delta') simp
    finally show ?thesis by (auto simp: not_le)
  qed
  define cnt where "cnt k = real (card {j. j < m \<and> reg j \<omega> = k})" for k
  have inner: "(\<Sum>j<m. of_bool (reg j \<omega> = k) * (1/2 :: real)^k) = cnt k * (1/2)^k" for k
    unfolding cnt_def by (rule count_sum)
  have "Z \<omega> = (\<Sum>j<m. (\<Sum>k\<le>q. of_bool (reg j \<omega> = k) * (1/2)^k)
                 + of_bool (q < reg j \<omega>) * (1/2)^(reg j \<omega>))"
    unfolding Z_def by (rule sum.cong[OF refl per])
  also have "\<dots> = (\<Sum>j<m. \<Sum>k\<le>q. of_bool (reg j \<omega> = k) * (1/2 :: real)^k) + cap_tail q \<omega>"
    by (simp only: sum.distrib cap_tail_def)
  also have "(\<Sum>j<m. \<Sum>k\<le>q. of_bool (reg j \<omega> = k) * (1/2 :: real)^k)
      = (\<Sum>k\<le>q. \<Sum>j<m. of_bool (reg j \<omega> = k) * (1/2)^k)"
    by (rule sum.swap)
  finally have Z1: "Z \<omega> = (\<Sum>k\<le>q. cnt k * (1/2)^k) + cap_tail q \<omega>" by (simp only: inner)
  have "{..q} = {0..q}" by auto
  hence "(\<Sum>k\<le>q. cnt k * (1/2)^k) = (\<Sum>k = 0..q. cnt k * (1/2)^k)" by (simp only:)
  also have "\<dots> = cnt 0 * (1/2)^0 + (\<Sum>k = Suc 0..q. cnt k * (1/2)^k)"
    by (rule sum.atLeast_Suc_atMost) simp
  also have "(\<Sum>k = Suc 0..q. cnt k * (1/2)^k) = (\<Sum>k = Suc 0..q. real (ccount q k \<omega>) * (1/2)^k)"
    by (intro sum.cong refl) (simp add: cnt_def ccount_low)
  finally have "(\<Sum>k\<le>q. cnt k * (1/2)^k)
      = real (empty_registers \<omega>) + (\<Sum>k = 1..q. real (ccount q k \<omega>) * (1/2)^k)"
    by (simp add: cnt_def empty_registers_def)
  thus ?thesis using Z1 by (simp only:)
qed

lemma cap_tail_bounds:
  shows "0 \<le> cap_tail q \<omega>"
    and "cap_tail q \<omega> \<le> real (ccount q (Suc q) \<omega>) * (1/2)^(Suc q)"
proof -
  show "0 \<le> cap_tail q \<omega>" unfolding cap_tail_def by (intro sum_nonneg) simp
  have "cap_tail q \<omega> \<le> (\<Sum>j<m. of_bool (q < reg j \<omega>) * (1/2 :: real)^(Suc q))"
    unfolding cap_tail_def
  proof (rule sum_mono)
    fix j
    show "of_bool (q < reg j \<omega>) * (1/2 :: real)^(reg j \<omega>) \<le> of_bool (q < reg j \<omega>) * (1/2)^(Suc q)"
    proof (cases "q < reg j \<omega>")
      case True
      hence "(1/2 :: real)^(reg j \<omega>) \<le> (1/2)^(Suc q)" by (intro power_decreasing) simp_all
      thus ?thesis using True by simp
    next
      case False
      thus ?thesis by simp
    qed
  qed
  also have "\<dots> = real (card {j. j < m \<and> q < reg j \<omega>}) * (1/2)^(Suc q)" by (rule count_sum)
  finally show "cap_tail q \<omega> \<le> real (ccount q (Suc q) \<omega>) * (1/2)^(Suc q)"
    by (simp only: ccount_cap)
qed

lemma cap_term_bounds:
  shows "0 \<le> real m * ertl_tau (1 - real (ccount q (Suc q) \<omega>) / real m) * (1/2)^q"
    and "real m * ertl_tau (1 - real (ccount q (Suc q) \<omega>) / real m) * (1/2)^q
         \<le> real (ccount q (Suc q) \<omega>) * (1/2)^(Suc q)"
proof -
  define C where "C = real (ccount q (Suc q) \<omega>)"
  define \<xi> where "\<xi> = C / real m"
  have mpos: "0 < real m" using m_pos by simp
  have C0: "0 \<le> C" unfolding C_def by simp
  have Cm: "C \<le> real m" unfolding C_def using ccount_le[of q "Suc q" \<omega>] by simp
  have x0: "0 \<le> 1 - \<xi>" unfolding \<xi>_def using Cm mpos by simp
  have x1: "1 - \<xi> \<le> 1" unfolding \<xi>_def using C0 mpos by simp
  have t0: "0 \<le> ertl_tau (1 - \<xi>)" by (rule tau_bounds(1)[OF x0 x1])
  have "ertl_tau (1 - \<xi>) \<le> (1 - (1 - \<xi>)) / 3" by (rule tau_bounds(2)[OF x0 x1])
  hence t1: "ertl_tau (1 - \<xi>) \<le> \<xi> / 3" by simp
  show "0 \<le> real m * ertl_tau (1 - real (ccount q (Suc q) \<omega>) / real m) * (1/2)^q"
    unfolding C_def[symmetric] \<xi>_def[symmetric] using t0 by simp
  have "real m * ertl_tau (1 - \<xi>) \<le> real m * (\<xi> / 3)" by (intro mult_left_mono t1) simp
  also have "\<dots> = C / 3" unfolding \<xi>_def using mpos by simp
  finally have "real m * ertl_tau (1 - \<xi>) * (1/2)^q \<le> C / 3 * (1/2)^q"
    by (intro mult_right_mono) simp_all
  also have "\<dots> \<le> C / 2 * (1/2)^q" using C0 by (intro mult_right_mono) simp_all
  also have "\<dots> = C * (1/2)^(Suc q)" by simp
  finally show "real m * ertl_tau (1 - real (ccount q (Suc q) \<omega>) / real m) * (1/2)^q
      \<le> real (ccount q (Suc q) \<omega>) * (1/2)^(Suc q)"
    by (simp only: C_def \<xi>_def)
qed


subsection \<open>Proposition 1\<close>

text \<open>The difference of the two denominators, for every outcome.\<close>

lemma Dq_minus_D:
  "ertl_Dq q \<omega> - ertl_D \<omega>
     = real m * ertl_tau (1 - real (ccount q (Suc q) \<omega>) / real m) * (1/2)^q - cap_tail q \<omega>"
proof -
  have mpos: "0 < real m" using m_pos by simp
  define c0 where "c0 = real (empty_registers \<omega>)"
  define P where "P = ertl_phi (c0 / real m)"
  have lin: "real m * (c0 / real m + P) = c0 + real m * P" using mpos by (simp add: algebra_simps)
  have "ertl_Dq q \<omega> = c0 + real m * P + (\<Sum>k = 1..q. real (ccount q k \<omega>) * (1/2)^k)
      + real m * ertl_tau (1 - real (ccount q (Suc q) \<omega>) / real m) * (1/2)^q"
    unfolding ertl_Dq_def ccount_0 c0_def[symmetric] P_def[symmetric] by (simp only: lin)
  moreover have "ertl_D \<omega> = c0 + (\<Sum>k = 1..q. real (ccount q k \<omega>) * (1/2)^k) + cap_tail q \<omega>
      + real m * P"
    unfolding ertl_D_def c0_def P_def by (simp only: Z_split[of \<omega> q])
  ultimately show ?thesis by simp
qed

theorem finite_width_denominator:
  "\<bar>ertl_Dq q \<omega> - ertl_D \<omega>\<bar> \<le> real (ccount q (Suc q) \<omega>) * (1/2)^(Suc q)"
  unfolding Dq_minus_D
  using cap_tail_bounds[of q \<omega>] cap_term_bounds[of q \<omega>] by linarith

corollary finite_width_denominator_m:
  "\<bar>ertl_Dq q \<omega> - ertl_D \<omega>\<bar> \<le> real m * (1/2)^(Suc q)"
proof -
  have "real (ccount q (Suc q) \<omega>) * (1/2)^(Suc q) \<le> real m * (1/2)^(Suc q)"
    by (intro mult_right_mono) (use ccount_le[of q "Suc q" \<omega>] in simp_all)
  thus ?thesis using finite_width_denominator[of q \<omega>] by linarith
qed

text \<open>The reciprocals of the two estimates.\<close>

lemma ertl_est_recip: "1 / ertl_est \<omega> = ertl_D \<omega> / (alpha_inf * (real m)^2)"
  by (simp add: ertl_est_def)

theorem finite_width_reciprocal:
  "\<bar>ertl_rec_q q \<omega> - 1 / ertl_est \<omega>\<bar> \<le> 1 / (alpha_inf * real m * 2^(Suc q))"
proof -
  define K where "K = alpha_inf * (real m)^2"
  have mpos: "0 < real m" using m_pos by simp
  have Kpos: "0 < K" unfolding K_def using alpha_inf_pos mpos by simp
  have "ertl_rec_q q \<omega> - 1 / ertl_est \<omega> = (ertl_Dq q \<omega> - ertl_D \<omega>) / K"
    unfolding ertl_rec_q_def ertl_est_recip K_def by (simp only: diff_divide_distrib)
  hence "\<bar>ertl_rec_q q \<omega> - 1 / ertl_est \<omega>\<bar> = \<bar>ertl_Dq q \<omega> - ertl_D \<omega>\<bar> / K"
    using Kpos by simp
  also have "\<dots> \<le> real m * (1/2)^(Suc q) / K"
    by (intro divide_right_mono finite_width_denominator_m) (use Kpos in simp)
  also have "\<dots> = 1 / (alpha_inf * real m * 2^(Suc q))"
    unfolding K_def using mpos alpha_inf_pos by (simp add: field_simps power2_eq_square)
  finally show ?thesis .
qed


subsection \<open>When the denominator vanishes\<close>

lemma ertl_Dq_parts:
  assumes \<omega>: "\<omega> \<in> set_pmf \<Omega>"
  shows "real (empty_registers \<omega>)
       \<le> real m * (real (ccount q 0 \<omega>) / real m + ertl_phi (real (ccount q 0 \<omega>) / real m))"
    and "0 \<le> (\<Sum>k = 1..q. real (ccount q k \<omega>) * (1/2)^k)"
proof -
  have mpos: "0 < real m" using m_pos by simp
  define c0 where "c0 = real (empty_registers \<omega>)"
  have x1: "c0 / real m < 1" unfolding c0_def using empty_registers_less[OF \<omega>] m_pos by simp
  have x0: "0 \<le> c0 / real m" unfolding c0_def by simp
  have P0: "0 \<le> ertl_phi (c0 / real m)" by (rule phi_nonneg[OF x0 x1])
  have "real m * (c0 / real m + ertl_phi (c0 / real m)) = c0 + real m * ertl_phi (c0 / real m)"
    using mpos by (simp add: algebra_simps)
  moreover have "0 \<le> real m * ertl_phi (c0 / real m)" using P0 by simp
  ultimately have "c0 \<le> real m * (c0 / real m + ertl_phi (c0 / real m))" by linarith
  thus "real (empty_registers \<omega>)
       \<le> real m * (real (ccount q 0 \<omega>) / real m + ertl_phi (real (ccount q 0 \<omega>) / real m))"
    by (simp only: ccount_0 c0_def)
  show "0 \<le> (\<Sum>k = 1..q. real (ccount q k \<omega>) * (1/2)^k)" by (intro sum_nonneg) simp
qed

lemma ertl_Dq_nonneg:
  assumes \<omega>: "\<omega> \<in> set_pmf \<Omega>"
  shows "0 \<le> ertl_Dq q \<omega>"
proof -
  have "0 \<le> real (empty_registers \<omega>)" by simp
  thus ?thesis unfolding ertl_Dq_def
    using ertl_Dq_parts[OF \<omega>, of q] cap_term_bounds(1)[of q \<omega>] by linarith
qed

text \<open>
  The denominator vanishes exactly when every register has reached the
  cap.
\<close>

lemma ertl_Dq_zero_iff:
  assumes \<omega>: "\<omega> \<in> set_pmf \<Omega>"
  shows "ertl_Dq q \<omega> = 0 \<longleftrightarrow> (\<forall>j<m. q < reg j \<omega>)"
proof
  assume z: "ertl_Dq q \<omega> = 0"
  define S where "S = (\<Sum>k = 1..q. real (ccount q k \<omega>) * (1/2)^k)"
  have c0: "real (empty_registers \<omega>) \<le> 0" and S0: "S \<le> 0"
    using z ertl_Dq_parts[OF \<omega>, of q] cap_term_bounds(1)[of q \<omega>]
    unfolding ertl_Dq_def S_def by linarith+
  have Sge: "0 \<le> S" unfolding S_def by (intro sum_nonneg) simp
  have "S = 0" using S0 Sge by simp
  hence "\<forall>k\<in>{1..q}. real (ccount q k \<omega>) * (1/2)^k = 0"
    unfolding S_def by (subst (asm) sum_nonneg_eq_0_iff) simp_all
  hence ck: "ccount q k \<omega> = 0" if "1 \<le> k" "k \<le> q" for k using that by simp
  have e0: "empty_registers \<omega> = 0" using c0 by simp
  show "\<forall>j<m. q < reg j \<omega>"
  proof (intro allI impI, rule ccontr)
    fix j assume j: "j < m" and n: "\<not> q < reg j \<omega>"
    define k where "k = reg j \<omega>"
    have kq: "k \<le> q" unfolding k_def using n by simp
    have fin: "finite {i. i < m \<and> reg i \<omega> = k}" by simp
    have mem: "j \<in> {i. i < m \<and> reg i \<omega> = k}" using j by (simp add: k_def)
    have "card {i. i < m \<and> reg i \<omega> = k} = 0"
    proof (cases "k = 0")
      case True
      thus ?thesis using e0 by (simp add: empty_registers_def)
    next
      case False
      hence "ccount q k \<omega> = 0" using ck[of k] kq by simp
      thus ?thesis by (simp only: ccount_low[OF kq])
    qed
    hence "{i. i < m \<and> reg i \<omega> = k} = {}" using fin by simp
    thus False using mem by blast
  qed
next
  assume all: "\<forall>j<m. q < reg j \<omega>"
  have mpos: "0 < real m" using m_pos by simp
  have low: "ccount q k \<omega> = 0" if "k \<le> q" for k
  proof -
    have "{j. j < m \<and> reg j \<omega> = k} = {}" using all that by auto
    thus ?thesis by (simp add: ccount_low[OF that])
  qed
  have cap: "ccount q (Suc q) \<omega> = m"
  proof -
    have "{j. j < m \<and> q < reg j \<omega>} = {..<m}" using all by auto
    thus ?thesis by (simp add: ccount_cap)
  qed
  have s0: "(\<Sum>k = 1..q. real (ccount q k \<omega>) * (1/2)^k) = 0"
    by (intro sum.neutral) (simp add: low)
  show "ertl_Dq q \<omega> = 0"
    unfolding ertl_Dq_def s0 cap low[of 0, simplified] using mpos by (simp add: phi_0 tau_0)
qed


subsection \<open>The change of thresholds\<close>

text \<open>
  With \<open>d\<^sub>q = 1 / (\<alpha>\<^sub>\<infinity> m 2\<^sup>q\<^sup>+\<^sup>1)\<close> and a threshold \<open>y > 0\<close>: if the estimate for
  capped registers is at least \<open>y\<close>, the estimate for uncapped registers is
  at least \<open>y / (1 + y d\<^sub>q)\<close>, and if it is at most \<open>y\<close> and \<open>y d\<^sub>q < 1\<close>, the
  other is at most \<open>y / (1 - y d\<^sub>q)\<close>. Both are stated for an outcome in the
  support of the model, where the denominator \<open>D\<close> of the uncapped estimate
  is positive; \<open>D\<^sub>q\<close> may vanish there, and the capped estimate is then \<open>\<infinity>\<close>.
\<close>

lemma ertl_est_pos:
  assumes \<omega>: "\<omega> \<in> set_pmf \<Omega>"
  shows "0 < ertl_est \<omega>"
  unfolding ertl_est_def using ertl_D_pos[OF \<omega>] alpha_inf_pos m_pos by simp

theorem finite_width_ge:
  fixes y d :: real
  assumes \<omega>: "\<omega> \<in> set_pmf \<Omega>" and y: "0 < y"
    and d: "d = 1 / (alpha_inf * real m * 2^(Suc q))"
    and h: "ereal y \<le> ertl_est_q q \<omega>"
  shows "y / (1 + y * d) \<le> ertl_est \<omega>"
proof -
  define K where "K = alpha_inf * (real m)^2"
  have Kpos: "0 < K" unfolding K_def using alpha_inf_pos m_pos by simp
  have d0: "0 \<le> d" unfolding d using alpha_inf_pos m_pos by simp
  have rq: "ertl_rec_q q \<omega> \<le> 1 / y"
  proof (cases "ertl_Dq q \<omega> = 0")
    case True
    thus ?thesis using y by (simp add: ertl_rec_q_def)
  next
    case False
    hence Dpos: "0 < ertl_Dq q \<omega>" using ertl_Dq_nonneg[OF \<omega>, of q] by simp
    have "y \<le> K / ertl_Dq q \<omega>" using h False by (simp add: ertl_est_q_def K_def)
    hence "y * ertl_Dq q \<omega> \<le> K" using Dpos by (simp add: field_simps)
    hence "ertl_Dq q \<omega> / K \<le> 1 / y" using y Kpos by (simp add: field_simps)
    thus ?thesis by (simp only: ertl_rec_q_def K_def)
  qed
  have "\<bar>ertl_rec_q q \<omega> - 1 / ertl_est \<omega>\<bar> \<le> d" unfolding d by (rule finite_width_reciprocal)
  hence "1 / ertl_est \<omega> \<le> 1 / y + d" using rq by linarith
  thus ?thesis by (rule recip_ge[OF ertl_est_pos[OF \<omega>] y d0])
qed

theorem finite_width_le:
  fixes y d :: real
  assumes \<omega>: "\<omega> \<in> set_pmf \<Omega>" and y: "0 < y"
    and d: "d = 1 / (alpha_inf * real m * 2^(Suc q))" and yd: "y * d < 1"
    and h: "ertl_est_q q \<omega> \<le> ereal y"
  shows "ertl_est \<omega> \<le> y / (1 - y * d)"
proof -
  define K where "K = alpha_inf * (real m)^2"
  have Kpos: "0 < K" unfolding K_def using alpha_inf_pos m_pos by simp
  have nz: "ertl_Dq q \<omega> \<noteq> 0" using h by (auto simp: ertl_est_q_def split: if_splits)
  hence Dpos: "0 < ertl_Dq q \<omega>" using ertl_Dq_nonneg[OF \<omega>, of q] by simp
  have "K / ertl_Dq q \<omega> \<le> y" using h nz by (simp add: ertl_est_q_def K_def)
  hence "K \<le> y * ertl_Dq q \<omega>" using Dpos by (simp add: field_simps)
  hence "1 / y \<le> ertl_Dq q \<omega> / K" using y Kpos by (simp add: field_simps)
  hence rq: "1 / y \<le> ertl_rec_q q \<omega>" by (simp only: ertl_rec_q_def K_def)
  have "\<bar>ertl_rec_q q \<omega> - 1 / ertl_est \<omega>\<bar> \<le> d" unfolding d by (rule finite_width_reciprocal)
  hence "1 / y - d \<le> 1 / ertl_est \<omega>" using rq by linarith
  thus ?thesis by (rule recip_le[OF ertl_est_pos[OF \<omega>] y yd])
qed


subsection \<open>Capped and uncapped registers seldom differ\<close>

text \<open>
  Remark ``Finite hash width'' of the paper. The capped registers equal
  the uncapped ones unless some item has a rank above the cap \<open>q + 1\<close>,
  which has probability at most \<open>n 2\<^sup>-\<^sup>(\<^sup>q\<^sup>+\<^sup>1\<^sup>)\<close>. Hence the probability of any
  event about the capped registers is at most that of the same event
  about the uncapped registers plus \<open>n 2\<^sup>-\<^sup>(\<^sup>q\<^sup>+\<^sup>1\<^sup>)\<close>. This applies to every
  estimator that is a function of the registers.
\<close>

lemma prob_ranks_le:
  "measure_pmf.prob \<Omega> {\<omega>. \<forall>i<n. snd (\<omega> i) \<le> k} = (1 - (1/2)^k)^n"
proof -
  let ?B = "{v :: nat \<times> nat. snd v \<le> k}"
  have "{\<omega> :: nat \<Rightarrow> nat \<times> nat. \<forall>i<n. snd (\<omega> i) \<le> k} = Pi {..<n} (\<lambda>_. ?B)"
    by (auto simp: Pi_def)
  hence "measure_pmf.prob \<Omega> {\<omega>. \<forall>i<n. snd (\<omega> i) \<le> k} = (\<Prod>i<n. measure_pmf.prob item_pmf ?B)"
    unfolding \<Omega>_def by (simp add: measure_Pi_pmf_Pi)
  moreover have "measure_pmf.prob item_pmf ?B = 1 - (1/2)^k"
  proof -
    have B_eq: "?B = space (measure_pmf item_pmf) - {v. k < snd v}" by auto
    have c: "measure_pmf.prob item_pmf ?B = 1 - measure_pmf.prob item_pmf {v. k < snd v}"
      unfolding B_eq by (rule measure_pmf.prob_compl) simp
    have "{v :: nat \<times> nat. k < snd v} = UNIV \<times> {r. k < r}" by auto
    hence "measure_pmf.prob item_pmf {v. k < snd v}
        = measure_pmf.prob (pmf_of_set {..<m}) UNIV * measure_pmf.prob rank_pmf {r. k < r}"
      unfolding item_pmf_def by (simp add: measure_pair_pmf)
    hence "measure_pmf.prob item_pmf {v. k < snd v} = (1/2)^k" by (simp add: rank_tail)
    thus ?thesis using c by simp
  qed
  ultimately show ?thesis by simp
qed

lemma prob_rank_above:
  "measure_pmf.prob \<Omega> {\<omega>. \<exists>i<n. k < snd (\<omega> i)} \<le> real n * (1/2)^k"
proof -
  define x :: real where "x = (1/2)^k"
  have x1: "x \<le> 1" unfolding x_def by (rule power_le_one) simp_all
  have ev: "{\<omega> :: nat \<Rightarrow> nat \<times> nat. \<exists>i<n. k < snd (\<omega> i)}
      = space (measure_pmf \<Omega>) - {\<omega>. \<forall>i<n. snd (\<omega> i) \<le> k}"
    by (auto simp: not_le)
  have "measure_pmf.prob \<Omega> {\<omega>. \<exists>i<n. k < snd (\<omega> i)}
      = 1 - measure_pmf.prob \<Omega> {\<omega>. \<forall>i<n. snd (\<omega> i) \<le> k}"
    unfolding ev by (rule measure_pmf.prob_compl) simp
  hence p: "measure_pmf.prob \<Omega> {\<omega>. \<exists>i<n. k < snd (\<omega> i)} = 1 - (1 - x)^n"
    by (simp only: prob_ranks_le x_def)
  have "1 + real n * (- x) \<le> (1 + (- x))^n" by (rule Bernoulli_inequality) (use x1 in simp)
  hence "1 - (1 - x)^n \<le> real n * x" by simp
  thus ?thesis unfolding p by (simp only: x_def)
qed

lemma creg_eq_reg:
  assumes "\<forall>i<n. snd (\<omega> i) \<le> Suc q"
  shows "creg q j \<omega> = reg j \<omega>"
proof -
  have "reg j \<omega> \<le> Suc q" unfolding reg_le_iff using assms by simp
  thus ?thesis by (simp add: creg_def)
qed

theorem capped_event_bound:
  fixes E :: "(nat \<Rightarrow> nat) set"
  shows "measure_pmf.prob \<Omega> {\<omega>. (\<lambda>j. creg q j \<omega>) \<in> E}
       \<le> measure_pmf.prob \<Omega> {\<omega>. (\<lambda>j. reg j \<omega>) \<in> E} + real n * (1/2)^(Suc q)"
proof -
  have sub: "{\<omega>. (\<lambda>j. creg q j \<omega>) \<in> E}
      \<subseteq> {\<omega>. (\<lambda>j. reg j \<omega>) \<in> E} \<union> {\<omega>. \<exists>i<n. Suc q < snd (\<omega> i)}"
  proof
    fix \<omega> assume h: "\<omega> \<in> {\<omega>. (\<lambda>j. creg q j \<omega>) \<in> E}"
    show "\<omega> \<in> {\<omega>. (\<lambda>j. reg j \<omega>) \<in> E} \<union> {\<omega>. \<exists>i<n. Suc q < snd (\<omega> i)}"
    proof (cases "\<forall>i<n. snd (\<omega> i) \<le> Suc q")
      case True
      have "(\<lambda>j. creg q j \<omega>) = (\<lambda>j. reg j \<omega>)" by (rule ext) (rule creg_eq_reg[OF True])
      thus ?thesis using h by simp
    next
      case False
      thus ?thesis by (auto simp: not_le)
    qed
  qed
  have "measure_pmf.prob \<Omega> {\<omega>. (\<lambda>j. creg q j \<omega>) \<in> E}
      \<le> measure_pmf.prob \<Omega> ({\<omega>. (\<lambda>j. reg j \<omega>) \<in> E} \<union> {\<omega>. \<exists>i<n. Suc q < snd (\<omega> i)})"
    by (intro measure_pmf.finite_measure_mono sub) simp
  also have "\<dots> \<le> measure_pmf.prob \<Omega> {\<omega>. (\<lambda>j. reg j \<omega>) \<in> E}
      + measure_pmf.prob \<Omega> {\<omega>. \<exists>i<n. Suc q < snd (\<omega> i)}"
    by (rule measure_Un_le) simp_all
  also have "\<dots> \<le> measure_pmf.prob \<Omega> {\<omega>. (\<lambda>j. reg j \<omega>) \<in> E} + real n * (1/2)^(Suc q)"
    by (intro add_left_mono prob_rank_above)
  finally show ?thesis .
qed

end

end
