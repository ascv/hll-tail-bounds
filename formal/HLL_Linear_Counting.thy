section \<open>Linear counting and the number of empty registers\<close>

text \<open>
  This theory proves Lemma 11 (a) and Theorem 3 of the paper. The
  indicators that the registers are empty are decreasing functions of the
  registers, which are negatively associated. Hence the moment generating
  function of the number \<open>C\<^sub>0\<close> of empty registers is at most that of a
  binomial variable with parameters \<open>m\<close> and \<open>p\<^sub>0 = (1 - 1/m)\<^sup>n\<close>, for both
  signs of the argument, and the Chernoff bound for the binomial
  distribution holds for \<open>C\<^sub>0\<close> in its relative-entropy form. Linear
  counting, the estimate \<open>m ln (m / C\<^sub>0)\<close>, depends on the registers only
  through \<open>C\<^sub>0\<close>, and Theorem 3 rewrites the two events.

  The relative entropy is defined with the real logarithm of Isabelle/HOL,
  for which \<open>ln 0 = 0\<close>; this gives the convention \<open>0 ln 0 = 0\<close> of the paper
  at \<open>q = 0\<close> and at \<open>q = 1\<close>. The linear-counting estimate takes values in
  the extended reals and is \<open>\<infinity>\<close> when no register is empty, as in the paper.
\<close>

theory HLL_Linear_Counting
  imports HLL_Ertl_Bounds HLL_Ertl_Under
begin

subsection \<open>The relative entropy of two coins\<close>

definition kl_bern :: "real \<Rightarrow> real \<Rightarrow> real" where
  "kl_bern q p = q * ln (q / p) + (1 - q) * ln ((1 - q) / (1 - p))"

lemma kl_bern_0: "kl_bern 0 p = ln (1 / (1 - p))"
  by (simp add: kl_bern_def)

lemma kl_bern_1: "kl_bern 1 p = ln (1 / p)"
  by (simp add: kl_bern_def)

text \<open>
  The Chernoff bound for a coin with success probability \<open>p\<close> at the level
  \<open>q\<close>, evaluated at its optimal argument, is \<open>exp (- KL)\<close> for the relative
  entropy \<open>KL\<close> of \<open>q\<close> and \<open>p\<close>. The optimal argument is nonnegative for
  \<open>q \<ge> p\<close> and nonpositive for \<open>q \<le> p\<close>.
\<close>

lemma chernoff_kl:
  fixes p q s :: real
  assumes p: "0 < p" "p < 1" and q: "0 < q" "q < 1"
    and s: "s = ln (q * (1 - p) / (p * (1 - q)))"
  shows "exp (- (s * q)) * (1 + p * (exp s - 1)) = exp (- kl_bern q p)"
    and "p \<le> q \<Longrightarrow> 0 \<le> s" and "q \<le> p \<Longrightarrow> s \<le> 0"
proof -
  define r where "r = q * (1 - p) / (p * (1 - q))"
  have d: "0 < p * (1 - q)" using p q by simp
  have rpos: "0 < r" unfolding r_def using p q by simp
  have es: "exp s = r" unfolding s r_def[symmetric] using rpos by simp
  define u where "u = q / p"
  define v where "v = (1 - p) / (1 - q)"
  have upos: "0 < u" unfolding u_def using p q by simp
  have vpos: "0 < v" unfolding v_def using p q by simp
  have r_uv: "r = u * v" unfolding r_def u_def v_def by simp
  have a: "1 + p * (r - 1) = v"
    unfolding r_def v_def using p q by (simp add: field_simps)
  have ln_r: "s = ln u + ln v"
    unfolding s r_def[symmetric] r_uv using upos vpos by (simp add: ln_mult)
  have inv: "(1 - q) / (1 - p) = 1 / v" unfolding v_def by simp
  have ln_inv: "ln ((1 - q) / (1 - p)) = - ln v"
    unfolding inv using vpos by (simp add: ln_div)
  have kl: "kl_bern q p = q * ln u - (1 - q) * ln v"
    unfolding kl_bern_def ln_inv u_def by simp
  have e: "- (s * q) + ln v = - kl_bern q p"
    unfolding kl ln_r by (simp add: algebra_simps)
  have "exp (- (s * q)) * (1 + p * (exp s - 1)) = exp (- (s * q)) * exp (ln v)"
    unfolding es a using vpos by simp
  also have "\<dots> = exp (- (s * q) + ln v)" by (simp only: exp_add)
  finally show "exp (- (s * q)) * (1 + p * (exp s - 1)) = exp (- kl_bern q p)"
    by (simp only: e)
  show "0 \<le> s" if "p \<le> q"
  proof -
    have "p * (1 - q) \<le> q * (1 - p)" using that by (simp add: algebra_simps)
    hence "1 \<le> r" unfolding r_def using le_divide_eq_1_pos[OF d] by simp
    thus ?thesis unfolding s r_def[symmetric] by simp
  qed
  show "s \<le> 0" if "q \<le> p"
  proof -
    have "q * (1 - p) \<le> p * (1 - q)" using that by (simp add: algebra_simps)
    hence "r \<le> 1" unfolding r_def using divide_le_eq_1_pos[OF d] by simp
    thus ?thesis unfolding s r_def[symmetric] using rpos by simp
  qed
qed


context hll
begin

subsection \<open>The probability that a register is empty\<close>

definition p_empty :: real where
  "p_empty = (1 - 1 / real m)^n"

lemma p_empty_bounds:
  assumes m2: "2 \<le> m"
  shows "0 < p_empty" "p_empty < 1"
proof -
  have "2 \<le> real m" using m2 by simp
  hence "1 / real m \<le> 1 / 2" by (simp add: field_simps)
  hence b0: "0 < 1 - 1 / real m" by simp
  have b1: "1 - 1 / real m < 1" using m_pos by simp
  show "0 < p_empty" unfolding p_empty_def using b0 by simp
  obtain k where k: "n = Suc k" using n_pos by (cases n) auto
  have "(1 - 1 / real m)^Suc k < 1" using b0 b1 by (intro power_Suc_less_one) simp_all
  thus "p_empty < 1" unfolding p_empty_def by (simp only: k)
qed

lemma p_empty_le_exp: "p_empty \<le> exp (- lam)"
proof -
  have "1 \<le> real m" using m_pos by simp
  hence b0: "0 \<le> 1 - 1 / real m" by simp
  have "1 + (- (1 / real m)) \<le> exp (- (1 / real m))" by (rule exp_ge_add_one_self)
  hence b1: "1 - 1 / real m \<le> exp (- (1 / real m))" by simp
  have "p_empty \<le> exp (- (1 / real m))^n"
    unfolding p_empty_def by (rule power_mono[OF b1 b0])
  also have "\<dots> = exp (real n * (- (1 / real m)))" by (rule exp_of_nat_mult[symmetric])
  also have "real n * (- (1 / real m)) = - lam" by (simp add: lam_def)
  finally show ?thesis .
qed

lemma prob_empty: "measure_pmf.prob \<Omega> {\<omega>. reg 0 \<omega> = 0} = p_empty"
  unfolding p_empty_def using prob_reg_le[OF m_pos, of 0] by simp


subsection \<open>Negative association: comparison with independent registers\<close>

text \<open>
  A product over the registers of a nonnegative weight \<open>a\<close> for an empty
  register and \<open>b\<close> for an occupied one has expectation at most that for
  independent registers. The weight is a monotone function of the
  register, decreasing if \<open>b \<le> a\<close> and increasing otherwise.
\<close>

lemma empty_prod_le:
  fixes a b :: real
  assumes a: "0 \<le> a" and b: "0 \<le> b"
  shows "measure_pmf.expectation \<Omega>
           (\<lambda>\<omega>. a ^ empty_registers \<omega> * b ^ (m - empty_registers \<omega>))
       \<le> (p_empty * a + (1 - p_empty) * b)^m"
proof -
  define \<eta> where "\<eta> = (if b \<le> a then Rev else Fwd)"
  define f where "f = (\<lambda>k::nat. if k = 0 then a else b)"
  have f_mono: "monotone (\<le>) (\<le>\<ge>\<^bsub>\<eta>\<^esub>) f"
  proof (cases "b \<le> a")
    case True
    have "f l \<le> f k" if "k \<le> l" for k l using that True by (auto simp: f_def)
    thus ?thesis using True by (simp add: \<eta>_def monotone_def)
  next
    case False
    have "f k \<le> f l" if "k \<le> l" for k l using that False by (auto simp: f_def)
    thus ?thesis using False by (simp add: \<eta>_def monotone_def)
  qed
  have f_meas: "f \<in> borel_measurable borel"
  proof -
    have "f \<in> measurable (count_space UNIV) borel" by simp
    thus ?thesis using measurable_cong_sets sets_borel_eq_count_space by blast
  qed
  have f_le: "\<bar>f k\<bar> \<le> max a b" for k using a b by (simp add: f_def)
  have int_f: "integrable (measure_pmf \<Omega>) (\<lambda>\<omega>. f (reg j \<omega>))" for j
    by (rule measure_pmf.integrable_const_bound[where B = "max a b"]) (use f_le in auto)
  have prod_eq: "(\<Prod>j<m. f (reg j \<omega>)) = a ^ empty_registers \<omega> * b ^ (m - empty_registers \<omega>)"
    for \<omega>
  proof -
    let ?E = "{j. j < m \<and> reg j \<omega> = 0}"
    have E1: "{..<m} \<inter> {j. reg j \<omega> = 0} = ?E" by auto
    have E2: "{..<m} \<inter> - {j. reg j \<omega> = 0} = {..<m} - ?E" by auto
    have c2: "card ({..<m} - ?E) = m - card ?E"
      by (subst card_Diff_subset) auto
    have "(\<Prod>j<m. f (reg j \<omega>)) = (\<Prod>j\<in>{..<m}. if reg j \<omega> = 0 then a else b)"
      by (simp only: f_def)
    also have "\<dots> = (\<Prod>j\<in>{..<m} \<inter> {j. reg j \<omega> = 0}. a) * (\<Prod>j\<in>{..<m} \<inter> - {j. reg j \<omega> = 0}. b)"
      by (rule prod.If_cases) simp
    also have "\<dots> = a ^ card ?E * b ^ (m - card ?E)"
      by (simp only: E1 E2 prod_constant c2)
    finally show ?thesis by (simp only: empty_registers_def)
  qed
  have "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. a ^ empty_registers \<omega> * b ^ (m - empty_registers \<omega>))
       = measure_pmf.expectation \<Omega> (\<lambda>\<omega>. \<Prod>j<m. f (reg j \<omega>))"
    by (simp only: prod_eq)
  also have "\<dots> \<le> (\<Prod>j<m. measure_pmf.expectation \<Omega> (\<lambda>\<omega>. f (reg j \<omega>)))"
    by (intro has_int_thatD(2)[OF measure_pmf.neg_assoc_imp_prod_mono[OF _ reg_neg_assoc, where \<eta> = \<eta>]]
          int_f f_mono f_meas)
       (use a b in \<open>auto simp: f_def\<close>)
  also have "\<dots> = (\<Prod>j<m. measure_pmf.expectation \<Omega> (\<lambda>\<omega>. f (reg 0 \<omega>)))"
    by (intro prod.cong refl expectation_reg_eq) simp
  also have "\<dots> = (measure_pmf.expectation \<Omega> (\<lambda>\<omega>. f (reg 0 \<omega>)))^m" by simp
  finally have main: "measure_pmf.expectation \<Omega>
        (\<lambda>\<omega>. a ^ empty_registers \<omega> * b ^ (m - empty_registers \<omega>))
      \<le> (measure_pmf.expectation \<Omega> (\<lambda>\<omega>. f (reg 0 \<omega>)))^m" .
  have e0: "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. f (reg 0 \<omega>)) = p_empty * a + (1 - p_empty) * b"
  proof -
    define A where "A = {\<omega>. reg 0 \<omega> = 0}"
    have pA: "measure_pmf.prob \<Omega> A = p_empty" unfolding A_def by (rule prob_empty)
    define g where "g = (\<lambda>\<omega>. (a - b) * indicator A \<omega>)"
    have fg: "(\<lambda>\<omega>. f (reg 0 \<omega>)) = (\<lambda>\<omega>. b + g \<omega>)"
      by (rule ext) (simp add: f_def g_def indicator_def A_def)
    have ig: "integrable (measure_pmf \<Omega>) g"
      by (rule measure_pmf.integrable_const_bound[where B = "\<bar>a - b\<bar>"])
         (auto simp: g_def indicator_def)
    have e1: "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. b + g \<omega>)
        = measure_pmf.expectation \<Omega> (\<lambda>\<omega>. b) + measure_pmf.expectation \<Omega> g"
      by (rule Bochner_Integration.integral_add[OF _ ig]) simp
    have e2: "measure_pmf.expectation \<Omega> g = (a - b) * measure_pmf.prob \<Omega> A"
      unfolding g_def by simp
    show ?thesis unfolding fg e1 e2 pA by (simp add: algebra_simps)
  qed
  show ?thesis using main unfolding e0 .
qed

text \<open>
  The moment generating function of the number of empty registers is at
  most that of a binomial variable, for every real argument.
\<close>

lemma integrable_exp_empty:
  "integrable (measure_pmf \<Omega>) (\<lambda>\<omega>. exp (s * real (empty_registers \<omega>)))"
proof (rule measure_pmf.integrable_const_bound[where B = "exp (\<bar>s\<bar> * real m)"])
  show "AE \<omega> in measure_pmf \<Omega>. norm (exp (s * real (empty_registers \<omega>))) \<le> exp (\<bar>s\<bar> * real m)"
  proof (rule AE_I2)
    fix \<omega>
    have "s * real (empty_registers \<omega>) \<le> \<bar>s\<bar> * real (empty_registers \<omega>)"
      by (intro mult_right_mono) simp_all
    also have "\<dots> \<le> \<bar>s\<bar> * real m"
      by (intro mult_left_mono) (use empty_registers_le[of \<omega>] in simp_all)
    finally show "norm (exp (s * real (empty_registers \<omega>))) \<le> exp (\<bar>s\<bar> * real m)" by simp
  qed
qed simp

lemma mgf_empty_general:
  fixes s :: real
  shows "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp (s * real (empty_registers \<omega>)))
       \<le> (1 + p_empty * (exp s - 1))^m"
proof -
  have eq: "(\<lambda>\<omega>. exp s ^ empty_registers \<omega> * 1 ^ (m - empty_registers \<omega>))
      = (\<lambda>\<omega>. exp (s * real (empty_registers \<omega>)))"
  proof (rule ext)
    fix \<omega>
    have "exp s ^ empty_registers \<omega> = exp (real (empty_registers \<omega>) * s)"
      by (rule exp_of_nat_mult[symmetric])
    thus "exp s ^ empty_registers \<omega> * 1 ^ (m - empty_registers \<omega>)
        = exp (s * real (empty_registers \<omega>))"
      by (simp add: mult.commute)
  qed
  have rhs: "p_empty * exp s + (1 - p_empty) * 1 = 1 + p_empty * (exp s - 1)"
    by (simp add: algebra_simps)
  have "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp s ^ empty_registers \<omega> * 1 ^ (m - empty_registers \<omega>))
      \<le> (p_empty * exp s + (1 - p_empty) * 1)^m"
    by (rule empty_prod_le) simp_all
  thus ?thesis by (simp only: eq rhs)
qed


subsection \<open>Chernoff bounds for the number of empty registers\<close>

lemma exp_level_power:
  fixes s q :: real
  shows "exp (- s * (real m * q)) = exp (- (s * q))^m"
proof -
  have "- s * (real m * q) = real m * (- (s * q))" by simp
  thus ?thesis by (simp only: exp_of_nat_mult)
qed

lemma empty_chernoff_upper:
  fixes s q :: real
  assumes s: "0 \<le> s"
  shows "measure_pmf.prob \<Omega> {\<omega>. real m * q \<le> real (empty_registers \<omega>)}
       \<le> (exp (- (s * q)) * (1 + p_empty * (exp s - 1)))^m"
proof -
  have "measure_pmf.prob \<Omega> {\<omega>. real m * q \<le> real (empty_registers \<omega>)}
      \<le> exp (- s * (real m * q))
        * measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp (s * real (empty_registers \<omega>)))"
    by (rule chernoff_pmf[OF s integrable_exp_empty])
  also have "\<dots> \<le> exp (- s * (real m * q)) * (1 + p_empty * (exp s - 1))^m"
    by (intro mult_left_mono mgf_empty_general) simp
  finally show ?thesis by (simp only: exp_level_power power_mult_distrib)
qed

lemma empty_chernoff_lower:
  fixes s q :: real
  assumes s: "s \<le> 0"
  shows "measure_pmf.prob \<Omega> {\<omega>. real (empty_registers \<omega>) \<le> real m * q}
       \<le> (exp (- (s * q)) * (1 + p_empty * (exp s - 1)))^m"
proof -
  define s' where "s' = - s"
  have s'0: "0 \<le> s'" unfolding s'_def using s by simp
  have fn: "(\<lambda>\<omega>. exp (s' * (- real (empty_registers \<omega>)))) = (\<lambda>\<omega>. exp (s * real (empty_registers \<omega>)))"
    by (rule ext) (simp add: s'_def)
  have int: "integrable (measure_pmf \<Omega>) (\<lambda>\<omega>. exp (s' * (- real (empty_registers \<omega>))))"
    unfolding fn by (rule integrable_exp_empty)
  have ev: "{\<omega>. real (empty_registers \<omega>) \<le> real m * q}
      = {\<omega>. - (real m * q) \<le> - real (empty_registers \<omega>)}" by auto
  have ex: "- s' * (- (real m * q)) = - s * (real m * q)" by (simp add: s'_def)
  have "measure_pmf.prob \<Omega> {\<omega>. - (real m * q) \<le> - real (empty_registers \<omega>)}
      \<le> exp (- s' * (- (real m * q)))
        * measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp (s' * (- real (empty_registers \<omega>))))"
    by (rule chernoff_pmf[OF s'0 int])
  hence "measure_pmf.prob \<Omega> {\<omega>. real (empty_registers \<omega>) \<le> real m * q}
      \<le> exp (- s * (real m * q))
        * measure_pmf.expectation \<Omega> (\<lambda>\<omega>. exp (s * real (empty_registers \<omega>)))"
    by (simp only: ev fn ex)
  also have "\<dots> \<le> exp (- s * (real m * q)) * (1 + p_empty * (exp s - 1))^m"
    by (intro mult_left_mono mgf_empty_general) simp
  finally show ?thesis by (simp only: exp_level_power power_mult_distrib)
qed

text \<open>The two extreme levels: all registers empty, and none.\<close>

lemma prob_all_empty:
  "measure_pmf.prob \<Omega> {\<omega>. real m \<le> real (empty_registers \<omega>)} \<le> p_empty^m"
proof -
  define A where "A = {\<omega>. real m \<le> real (empty_registers \<omega>)}"
  have ind: "(\<lambda>\<omega>. (1::real) ^ empty_registers \<omega> * 0 ^ (m - empty_registers \<omega>)) = indicator A"
  proof (rule ext)
    fix \<omega>
    show "(1::real) ^ empty_registers \<omega> * 0 ^ (m - empty_registers \<omega>) = indicator A \<omega>"
      using empty_registers_le[of \<omega>] by (auto simp: A_def indicator_def power_0_left)
  qed
  have "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (1::real) ^ empty_registers \<omega> * 0 ^ (m - empty_registers \<omega>))
      \<le> (p_empty * 1 + (1 - p_empty) * 0)^m"
    by (rule empty_prod_le) simp_all
  hence "measure_pmf.expectation \<Omega> (indicator A) \<le> p_empty^m" unfolding ind by simp
  thus ?thesis unfolding A_def by simp
qed

lemma prob_none_empty:
  "measure_pmf.prob \<Omega> {\<omega>. real (empty_registers \<omega>) \<le> 0} \<le> (1 - p_empty)^m"
proof -
  define A where "A = {\<omega>. real (empty_registers \<omega>) \<le> 0}"
  have ind: "(\<lambda>\<omega>. (0::real) ^ empty_registers \<omega> * 1 ^ (m - empty_registers \<omega>)) = indicator A"
  proof (rule ext)
    fix \<omega>
    show "(0::real) ^ empty_registers \<omega> * 1 ^ (m - empty_registers \<omega>) = indicator A \<omega>"
      by (auto simp: A_def indicator_def power_0_left)
  qed
  have "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. (0::real) ^ empty_registers \<omega> * 1 ^ (m - empty_registers \<omega>))
      \<le> (p_empty * 0 + (1 - p_empty) * 1)^m"
    by (rule empty_prod_le) simp_all
  hence "measure_pmf.expectation \<Omega> (indicator A) \<le> (1 - p_empty)^m" unfolding ind by simp
  thus ?thesis unfolding A_def by simp
qed


subsection \<open>Lemma 11 (a): the relative-entropy bounds\<close>

theorem empty_registers_kl_upper:
  fixes q :: real
  assumes m2: "2 \<le> m" and q: "p_empty \<le> q" "q \<le> 1"
  shows "measure_pmf.prob \<Omega> {\<omega>. real m * q \<le> real (empty_registers \<omega>)}
       \<le> exp (- (real m * kl_bern q p_empty))"
proof (cases "q < 1")
  case True
  note p = p_empty_bounds[OF m2]
  have q0: "0 < q" using p(1) q(1) by linarith
  define s where "s = ln (q * (1 - p_empty) / (p_empty * (1 - q)))"
  have id: "exp (- (s * q)) * (1 + p_empty * (exp s - 1)) = exp (- kl_bern q p_empty)"
    by (rule chernoff_kl(1)[OF p q0 True s_def])
  have s0: "0 \<le> s" by (rule chernoff_kl(2)[OF p q0 True s_def q(1)])
  have "measure_pmf.prob \<Omega> {\<omega>. real m * q \<le> real (empty_registers \<omega>)}
      \<le> (exp (- (s * q)) * (1 + p_empty * (exp s - 1)))^m"
    by (rule empty_chernoff_upper[OF s0])
  also have "\<dots> = exp (- kl_bern q p_empty)^m" by (simp only: id)
  also have "\<dots> = exp (real m * (- kl_bern q p_empty))" by (rule exp_of_nat_mult[symmetric])
  finally show ?thesis by simp
next
  case False
  hence q1: "q = 1" using q(2) by simp
  note p = p_empty_bounds[OF m2]
  have "exp (- (real m * kl_bern 1 p_empty)) = exp (real m * ln p_empty)"
    unfolding kl_bern_1 using p(1) by (simp add: ln_div)
  also have "\<dots> = exp (ln p_empty)^m" by (rule exp_of_nat_mult)
  finally have e: "exp (- (real m * kl_bern 1 p_empty)) = p_empty^m" using p(1) by simp
  show ?thesis unfolding q1 e using prob_all_empty by simp
qed

theorem empty_registers_kl_lower:
  fixes q :: real
  assumes m2: "2 \<le> m" and q: "0 \<le> q" "q \<le> p_empty"
  shows "measure_pmf.prob \<Omega> {\<omega>. real (empty_registers \<omega>) \<le> real m * q}
       \<le> exp (- (real m * kl_bern q p_empty))"
proof (cases "0 < q")
  case True
  note p = p_empty_bounds[OF m2]
  have q1: "q < 1" using p(2) q(2) by linarith
  define s where "s = ln (q * (1 - p_empty) / (p_empty * (1 - q)))"
  have id: "exp (- (s * q)) * (1 + p_empty * (exp s - 1)) = exp (- kl_bern q p_empty)"
    by (rule chernoff_kl(1)[OF p True q1 s_def])
  have s0: "s \<le> 0" by (rule chernoff_kl(3)[OF p True q1 s_def q(2)])
  have "measure_pmf.prob \<Omega> {\<omega>. real (empty_registers \<omega>) \<le> real m * q}
      \<le> (exp (- (s * q)) * (1 + p_empty * (exp s - 1)))^m"
    by (rule empty_chernoff_lower[OF s0])
  also have "\<dots> = exp (- kl_bern q p_empty)^m" by (simp only: id)
  also have "\<dots> = exp (real m * (- kl_bern q p_empty))" by (rule exp_of_nat_mult[symmetric])
  finally show ?thesis by simp
next
  case False
  hence q0: "q = 0" using q(1) by simp
  note p = p_empty_bounds[OF m2]
  have "exp (- (real m * kl_bern 0 p_empty)) = exp (real m * ln (1 - p_empty))"
    unfolding kl_bern_0 using p(2) by (simp add: ln_div)
  also have "\<dots> = exp (ln (1 - p_empty))^m" by (rule exp_of_nat_mult)
  finally have e: "exp (- (real m * kl_bern 0 p_empty)) = (1 - p_empty)^m" using p(2) by simp
  show ?thesis unfolding q0 e using prob_none_empty by simp
qed


subsection \<open>Theorem 3: linear counting\<close>

text \<open>
  The linear-counting estimate, with the value \<open>\<infinity>\<close> when no register is
  empty.
\<close>

definition lc_est :: "(nat \<Rightarrow> nat \<times> nat) \<Rightarrow> ereal" where
  "lc_est \<omega> = (if empty_registers \<omega> = 0 then \<infinity> else ereal (linear_count \<omega>))"

text \<open>The two events in terms of the number of empty registers.\<close>

lemma lc_le_iff:
  fixes x :: real
  shows "lc_est \<omega> \<le> ereal (x * real n)
     \<longleftrightarrow> empty_registers \<omega> \<noteq> 0 \<and> real m * exp (- (x * lam)) \<le> real (empty_registers \<omega>)"
proof (cases "empty_registers \<omega> = 0")
  case True
  thus ?thesis by (simp add: lc_est_def)
next
  case False
  define C where "C = real (empty_registers \<omega>)"
  have Cpos: "0 < C" unfolding C_def using False by simp
  have mpos: "0 < real m" using m_pos by simp
  have rpos: "0 < real m / C" using Cpos mpos by simp
  have xl: "x * real n = real m * (x * lam)" unfolding lam_def using mpos by simp
  have "lc_est \<omega> \<le> ereal (x * real n) \<longleftrightarrow> real m * ln (real m / C) \<le> real m * (x * lam)"
    using False by (simp add: lc_est_def linear_count_def C_def xl)
  also have "\<dots> \<longleftrightarrow> ln (real m / C) \<le> x * lam" using mpos by simp
  also have "\<dots> \<longleftrightarrow> exp (ln (real m / C)) \<le> exp (x * lam)" by simp
  also have "\<dots> \<longleftrightarrow> real m / C \<le> exp (x * lam)" using rpos by simp
  also have "\<dots> \<longleftrightarrow> real m \<le> exp (x * lam) * C" using Cpos by (simp add: field_simps)
  also have "\<dots> \<longleftrightarrow> real m * exp (- (x * lam)) \<le> C"
    by (simp add: exp_minus field_simps)
  finally show ?thesis using False by (simp add: C_def)
qed

lemma lc_ge_iff:
  fixes x :: real
  shows "ereal (x * real n) \<le> lc_est \<omega>
     \<longleftrightarrow> real (empty_registers \<omega>) \<le> real m * exp (- (x * lam))"
proof (cases "empty_registers \<omega> = 0")
  case True
  thus ?thesis by (simp add: lc_est_def)
next
  case False
  define C where "C = real (empty_registers \<omega>)"
  have Cpos: "0 < C" unfolding C_def using False by simp
  have mpos: "0 < real m" using m_pos by simp
  have rpos: "0 < real m / C" using Cpos mpos by simp
  have xl: "x * real n = real m * (x * lam)" unfolding lam_def using mpos by simp
  have "ereal (x * real n) \<le> lc_est \<omega> \<longleftrightarrow> real m * (x * lam) \<le> real m * ln (real m / C)"
    using False by (simp add: lc_est_def linear_count_def C_def xl)
  also have "\<dots> \<longleftrightarrow> x * lam \<le> ln (real m / C)" using mpos by simp
  also have "\<dots> \<longleftrightarrow> exp (x * lam) \<le> exp (ln (real m / C))" by simp
  also have "\<dots> \<longleftrightarrow> exp (x * lam) \<le> real m / C" using rpos by simp
  also have "\<dots> \<longleftrightarrow> exp (x * lam) * C \<le> real m" using Cpos by (simp add: field_simps)
  also have "\<dots> \<longleftrightarrow> C \<le> real m * exp (- (x * lam))"
    by (simp add: exp_minus field_simps)
  finally show ?thesis by (simp add: C_def)
qed

theorem linear_counting_lower_tail:
  fixes \<epsilon> :: real
  assumes m2: "2 \<le> m" and eps: "0 < \<epsilon>" "\<epsilon> \<le> 1"
  shows "measure_pmf.prob \<Omega> {\<omega>. lc_est \<omega> \<le> ereal ((1 - \<epsilon>) * real n)}
       \<le> exp (- (real m * kl_bern (exp (- ((1 - \<epsilon>) * lam))) p_empty))"
proof -
  define q where "q = exp (- ((1 - \<epsilon>) * lam))"
  have "0 \<le> (1 - \<epsilon>) * lam" using eps lam_pos by simp
  hence q1: "q \<le> 1" unfolding q_def by simp
  have "(1 - \<epsilon>) * lam \<le> 1 * lam" using eps lam_pos by (intro mult_right_mono) simp_all
  hence "exp (- lam) \<le> q" unfolding q_def by simp
  hence pq: "p_empty \<le> q" using p_empty_le_exp by linarith
  have "measure_pmf.prob \<Omega> {\<omega>. lc_est \<omega> \<le> ereal ((1 - \<epsilon>) * real n)}
      \<le> measure_pmf.prob \<Omega> {\<omega>. real m * q \<le> real (empty_registers \<omega>)}"
    by (intro measure_pmf.finite_measure_mono) (auto simp: lc_le_iff q_def)
  also have "\<dots> \<le> exp (- (real m * kl_bern q p_empty))"
    by (rule empty_registers_kl_upper[OF m2 pq q1])
  finally show ?thesis by (simp only: q_def)
qed

theorem linear_counting_upper_tail:
  fixes \<epsilon> :: real
  assumes m2: "2 \<le> m" and cond: "exp (- ((1 + \<epsilon>) * lam)) < p_empty"
  shows "measure_pmf.prob \<Omega> {\<omega>. ereal ((1 + \<epsilon>) * real n) \<le> lc_est \<omega>}
       \<le> exp (- (real m * kl_bern (exp (- ((1 + \<epsilon>) * lam))) p_empty))"
proof -
  define q where "q = exp (- ((1 + \<epsilon>) * lam))"
  have q0: "0 \<le> q" unfolding q_def by simp
  have pq: "q \<le> p_empty" using cond unfolding q_def by simp
  have "measure_pmf.prob \<Omega> {\<omega>. ereal ((1 + \<epsilon>) * real n) \<le> lc_est \<omega>}
      = measure_pmf.prob \<Omega> {\<omega>. real (empty_registers \<omega>) \<le> real m * q}"
    by (simp only: lc_ge_iff q_def)
  also have "\<dots> \<le> exp (- (real m * kl_bern q p_empty))"
    by (rule empty_registers_kl_lower[OF m2 q0 pq])
  finally show ?thesis by (simp only: q_def)
qed

text \<open>
  The two remarks that close the statement of the theorem: for \<open>\<epsilon> > 1\<close>
  the first event is empty, and the condition of the second bound holds
  for \<open>\<epsilon> \<ge> 1 / (m - 1)\<close>.
\<close>

lemma linear_counting_lower_empty:
  fixes \<epsilon> :: real
  assumes eps: "1 < \<epsilon>"
  shows "{\<omega>. lc_est \<omega> \<le> ereal ((1 - \<epsilon>) * real n)} = {}"
proof -
  have False if h: "lc_est \<omega> \<le> ereal ((1 - \<epsilon>) * real n)" for \<omega>
  proof -
    have C0: "empty_registers \<omega> \<noteq> 0"
      and ge: "real m * exp (- ((1 - \<epsilon>) * lam)) \<le> real (empty_registers \<omega>)"
      using h unfolding lc_le_iff by simp_all
    have "0 < - ((1 - \<epsilon>) * lam)" using eps lam_pos by (simp add: mult_less_0_iff)
    hence "1 < exp (- ((1 - \<epsilon>) * lam))" by simp
    hence "real m * 1 < real m * exp (- ((1 - \<epsilon>) * lam))"
      using m_pos by (intro mult_strict_left_mono) simp_all
    hence "real m < real (empty_registers \<omega>)" using ge by simp
    thus False using empty_registers_le[of \<omega>] by simp
  qed
  thus ?thesis by auto
qed

lemma linear_counting_condition:
  fixes \<epsilon> :: real
  assumes m2: "2 \<le> m" and eps: "1 / (real m - 1) \<le> \<epsilon>"
  shows "exp (- ((1 + \<epsilon>) * lam)) < p_empty"
proof -
  define M where "M = real m"
  have M2: "2 \<le> M" unfolding M_def using m2 by simp
  define u where "u = 1 / (M - 1)"
  define b where "b = 1 - 1 / M"
  have upos: "0 < u" unfolding u_def using M2 by simp
  have bpos: "0 < b" unfolding b_def using M2 by (simp add: field_simps)
  have bu: "b * (1 + u) = 1" unfolding b_def u_def using M2 by (simp add: field_simps)
  have "ln b + ln (1 + u) = ln (b * (1 + u))" using bpos upos by (simp add: ln_mult)
  hence lnb: "ln b = - ln (1 + u)" unfolding bu by simp
  have "ln (1 + u) < u" by (rule ln_add_one_self_less_self[OF upos])
  hence lb: "- u < ln b" unfolding lnb by simp
  have npos: "0 < real n" using n_pos by simp
  have "real n * (- u) < real n * ln b" by (rule mult_strict_left_mono[OF lb npos])
  hence "exp (real n * (- u)) < exp (real n * ln b)" by simp
  also have "exp (real n * ln b) = exp (ln b)^n" by (rule exp_of_nat_mult)
  also have "\<dots> = p_empty" unfolding p_empty_def b_def M_def using bpos[unfolded b_def M_def] by simp
  finally have lt: "exp (real n * (- u)) < p_empty" .
  have nu: "(1 + u) * lam = real n * u"
    unfolding lam_def u_def M_def[symmetric] using M2 by (simp add: field_simps)
  have "(1 + u) * lam \<le> (1 + \<epsilon>) * lam"
    using eps lam_pos unfolding u_def M_def by (intro mult_right_mono) simp_all
  hence "real n * u \<le> (1 + \<epsilon>) * lam" unfolding nu .
  hence "exp (- ((1 + \<epsilon>) * lam)) \<le> exp (real n * (- u))" by simp
  thus ?thesis using lt by linarith
qed

end

end
