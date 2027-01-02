section \<open>Poisson windows, and tilting the Poisson model\<close>

text \<open>
  Theorem 4 of the paper returns from the Poisson model to the model with
  \<open>n\<close> items by conditioning on the number of items lying in a window
  \<open>[n, n + w]\<close>, and Theorem 5 uses a window \<open>[n - w, n]\<close>. This theory bounds
  the probability of such windows from below (Lemma 7 (iii) of the
  paper): the single point \<open>w = 0\<close> by a bound of Stirling type on the
  factorial, and a window of width about \<open>2 \<surd>n\<close> on either side by
  Cantelli's inequality. It also contains the two identities
  for Poisson laws on which the regression adjustment rests: the
  size-bias identity \<open>E[N f(N)] = a E[f(N + 1)]\<close>, and the tilting identity
  \<open>E[z\<^sup>N G] = e\<^sup>a\<^sup>(\<^sup>z\<^sup>-\<^sup>1\<^sup>) E\<^sub>a\<^sub>z[G]\<close> for a function \<open>G\<close> of the registers.
\<close>

theory HLL_Window
  imports HLL_Poisson
begin

subsection \<open>From integrals of nonnegative functions to expectations\<close>

lemma nn_integral_to_expectation:
  fixes f :: "'a \<Rightarrow> real"
  assumes nn: "\<And>x. 0 \<le> f x" and c: "0 \<le> c"
    and eq: "(\<integral>\<^sup>+x. ennreal (f x) \<partial>measure_pmf p) = ennreal c"
  shows "integrable (measure_pmf p) f" and "measure_pmf.expectation p f = c"
proof -
  show int: "integrable (measure_pmf p) f"
    by (rule integrableI_nn_integral_finite[OF _ _ eq]) (simp_all add: nn)
  have "(\<integral>\<^sup>+x. ennreal (f x) \<partial>measure_pmf p) = ennreal (measure_pmf.expectation p f)"
    by (rule nn_integral_eq_integral[OF int]) (simp add: nn)
  hence "ennreal (measure_pmf.expectation p f) = ennreal c" using eq by simp
  moreover have "0 \<le> measure_pmf.expectation p f"
    by (rule integral_nonneg_AE) (simp add: nn)
  ultimately show "measure_pmf.expectation p f = c" using c by simp
qed


subsection \<open>The size-bias identity, and the first two moments\<close>

lemma poisson_pmf_Suc:
  fixes a :: real
  assumes "0 < a"
  shows "real (Suc k) * pmf (poisson_pmf a) (Suc k) = a * pmf (poisson_pmf a) k"
proof -
  have f: "(fact (Suc k) :: real) = real (Suc k) * fact k" by simp
  have nz: "real (Suc k) \<noteq> 0" by simp
  have aux: "c * (a * p / (c * F) * E) = a * (p / F * E)" if "c \<noteq> 0" for c p F E :: real
    using that by simp
  have "real (Suc k) * (a * a^k / (real (Suc k) * fact k) * exp (- a)) = a * (a^k / fact k * exp (- a))"
    by (rule aux[OF nz])
  thus ?thesis using assms by (simp only: pmf_poisson f power_Suc)
qed

lemma poisson_shift_nn:
  fixes a :: real and f :: "nat \<Rightarrow> ennreal"
  assumes a: "0 < a"
  shows "(\<integral>\<^sup>+k. ennreal (real k) * f k \<partial>measure_pmf (poisson_pmf a))
       = ennreal a * (\<integral>\<^sup>+k. f (Suc k) \<partial>measure_pmf (poisson_pmf a))"
proof -
  let ?p = "poisson_pmf a"
  define g where "g k = ennreal (pmf ?p k) * (ennreal (real k) * f k)" for k
  have g0: "g 0 = 0" by (simp add: g_def)
  have gS: "g (Suc k) = ennreal a * (ennreal (pmf ?p k) * f (Suc k))" for k
  proof -
    have "ennreal (real (Suc k) * pmf ?p (Suc k))
        = ennreal (real (Suc k)) * ennreal (pmf ?p (Suc k))"
      by (rule ennreal_mult) simp_all
    hence "ennreal (pmf ?p (Suc k)) * ennreal (real (Suc k))
        = ennreal (real (Suc k) * pmf ?p (Suc k))"
      by (simp only: mult.commute)
    also have "\<dots> = ennreal (a * pmf ?p k)" by (simp only: poisson_pmf_Suc[OF a])
    also have "\<dots> = ennreal a * ennreal (pmf ?p k)"
      by (rule ennreal_mult) (use a in simp_all)
    finally have e: "ennreal (pmf ?p (Suc k)) * ennreal (real (Suc k))
        = ennreal a * ennreal (pmf ?p k)" .
    have "g (Suc k) = (ennreal (pmf ?p (Suc k)) * ennreal (real (Suc k))) * f (Suc k)"
      by (simp only: g_def mult.assoc)
    also have "\<dots> = (ennreal a * ennreal (pmf ?p k)) * f (Suc k)" by (simp only: e)
    finally show ?thesis by (simp only: mult.assoc)
  qed
  have "(\<integral>\<^sup>+k. ennreal (real k) * f k \<partial>measure_pmf ?p) = (\<integral>\<^sup>+k. g k \<partial>count_space UNIV)"
    unfolding g_def by (rule nn_integral_measure_pmf)
  also have "\<dots> = (\<Sum>k. g k)" by (rule nn_integral_count_space_nat)
  also have "\<dots> = (\<Sum>k. g (k + 1)) + (\<Sum>j<1. g j)" by (rule suminf_offset) simp
  also have "\<dots> = (\<Sum>k. ennreal a * (ennreal (pmf ?p k) * f (Suc k)))" by (simp add: g0 gS)
  also have "\<dots> = ennreal a * (\<Sum>k. ennreal (pmf ?p k) * f (Suc k))"
    by (rule ennreal_suminf_cmult)
  also have "\<dots> = ennreal a * (\<integral>\<^sup>+k. ennreal (pmf ?p k) * f (Suc k) \<partial>count_space UNIV)"
    by (simp only: nn_integral_count_space_nat)
  also have "\<dots> = ennreal a * (\<integral>\<^sup>+k. f (Suc k) \<partial>measure_pmf ?p)"
    by (simp only: nn_integral_measure_pmf)
  finally show ?thesis .
qed

lemma poisson_moment1:
  fixes a :: real
  assumes a: "0 < a"
  shows "integrable (measure_pmf (poisson_pmf a)) (\<lambda>k. real k)"
    and "measure_pmf.expectation (poisson_pmf a) (\<lambda>k. real k) = a"
proof -
  have "(\<integral>\<^sup>+k. ennreal (real k) \<partial>measure_pmf (poisson_pmf a)) = ennreal a"
    using poisson_shift_nn[OF a, of "\<lambda>_. 1"] by simp
  from nn_integral_to_expectation[OF _ _ this]
  show "integrable (measure_pmf (poisson_pmf a)) (\<lambda>k. real k)"
    and "measure_pmf.expectation (poisson_pmf a) (\<lambda>k. real k) = a"
    using a by simp_all
qed

lemma poisson_moment2:
  fixes a :: real
  assumes a: "0 < a"
  shows "integrable (measure_pmf (poisson_pmf a)) (\<lambda>k. (real k)^2)"
    and "measure_pmf.expectation (poisson_pmf a) (\<lambda>k. (real k)^2) = a^2 + a"
proof -
  let ?p = "poisson_pmf a"
  have m1: "(\<integral>\<^sup>+k. ennreal (real k) \<partial>measure_pmf ?p) = ennreal a"
    using poisson_shift_nn[OF a, of "\<lambda>_. 1"] by simp
  have "(\<integral>\<^sup>+k. ennreal ((real k)^2) \<partial>measure_pmf ?p)
      = (\<integral>\<^sup>+k. ennreal (real k) * ennreal (real k) \<partial>measure_pmf ?p)"
    by (simp add: power2_eq_square ennreal_mult)
  also have "\<dots> = ennreal a * (\<integral>\<^sup>+k. ennreal (real (Suc k)) \<partial>measure_pmf ?p)"
    by (rule poisson_shift_nn[OF a])
  also have "(\<integral>\<^sup>+k. ennreal (real (Suc k)) \<partial>measure_pmf ?p)
      = (\<integral>\<^sup>+k. ennreal (real k) + 1 \<partial>measure_pmf ?p)"
  proof (intro nn_integral_cong)
    fix k :: nat
    have "ennreal (real k + 1) = ennreal (real k) + ennreal 1" by (rule ennreal_plus) simp_all
    thus "ennreal (real (Suc k)) = ennreal (real k) + 1" by (simp add: add.commute)
  qed
  also have "\<dots> = ennreal a + 1"
    by (subst nn_integral_add) (simp_all add: m1)
  also have "ennreal a * (ennreal a + 1) = ennreal (a^2 + a)"
    using a by (simp add: ennreal_mult[symmetric] ennreal_plus[symmetric] power2_eq_square
        algebra_simps del: ennreal_plus)
  finally have e: "(\<integral>\<^sup>+k. ennreal ((real k)^2) \<partial>measure_pmf ?p) = ennreal (a^2 + a)" .
  from nn_integral_to_expectation[OF _ _ e]
  show "integrable (measure_pmf ?p) (\<lambda>k. (real k)^2)"
    and "measure_pmf.expectation ?p (\<lambda>k. (real k)^2) = a^2 + a"
    using a by simp_all
qed


subsection \<open>Cantelli's inequality for the upper tail of a Poisson law\<close>

lemma poisson_cantelli:
  fixes a d :: real
  assumes a: "0 < a" and d: "0 < d"
  shows "measure_pmf.prob (poisson_pmf a) {k. a + d \<le> real k} \<le> a / (a + d^2)"
proof -
  let ?p = "poisson_pmf a"
  define u where "u = a / d"
  have u: "0 < u" unfolding u_def using a d by simp
  define b where "b = a - u"
  define q where "q k = (real k - b)^2" for k :: nat
  note i1 = poisson_moment1[OF a] and i2 = poisson_moment2[OF a]
  have q_eq: "q = (\<lambda>k. (real k)^2 - 2 * b * real k + b^2)"
    by (rule ext) (simp add: q_def power2_eq_square algebra_simps)
  have iq: "integrable (measure_pmf ?p) q"
    unfolding q_eq
    by (intro Bochner_Integration.integrable_add Bochner_Integration.integrable_diff
          integrable_mult_right i1(1) i2(1)) simp
  have "measure_pmf.expectation ?p q
      = measure_pmf.expectation ?p (\<lambda>k. (real k)^2) - 2 * b * measure_pmf.expectation ?p (\<lambda>k. real k) + b^2"
    unfolding q_eq using i1(1) i2(1) by simp
  also have "\<dots> = a + u^2"
    unfolding i1(2) i2(2) b_def by (simp add: power2_eq_square algebra_simps)
  finally have eq: "measure_pmf.expectation ?p q = a + u^2" .
  have du: "0 < d + u" using d u by simp
  have pt: "indicator {k. a + d \<le> real k} k \<le> q k / (d + u)^2" for k :: nat
  proof (cases "a + d \<le> real k")
    case True
    have "d + u \<le> real k - b" using True by (simp add: b_def)
    hence "(d + u)^2 \<le> (real k - b)^2" using du by (intro power_mono) auto
    hence "1 \<le> q k / (d + u)^2" using du by (simp add: q_def)
    thus ?thesis using True by simp
  next
    case False
    have "0 \<le> q k / (d + u)^2" by (simp add: q_def)
    thus ?thesis using False by simp
  qed
  have "measure_pmf.prob ?p {k. a + d \<le> real k}
      = measure_pmf.expectation ?p (indicator {k. a + d \<le> real k})"
    by simp
  also have "\<dots> \<le> measure_pmf.expectation ?p (\<lambda>k. q k / (d + u)^2)"
    by (intro integral_mono pt Bochner_Integration.integrable_divide iq)
       (rule measure_pmf.integrable_const_bound[where B = 1], auto simp: indicator_def)
  also have "\<dots> = (a + u^2) / (d + u)^2" by (simp add: eq)
  also have "\<dots> = a / (a + d^2)"
  proof -
    define X where "X = a + d^2"
    have X: "X \<noteq> 0" unfolding X_def using a by (simp add: add_pos_nonneg pos_add_strict less_imp_neq[symmetric])
    have d2: "d^2 \<noteq> 0" using d by simp
    have A: "a + u^2 = a * X / d^2"
      unfolding u_def X_def using d by (simp add: field_simps power2_eq_square)
    have B: "(d + u)^2 = X^2 / d^2"
      unfolding u_def X_def using d by (simp add: field_simps power2_eq_square)
    have aux: "(a * X / D) / (X^2 / D) = a / X" if "X \<noteq> 0" "D \<noteq> 0" for D :: real
      using that by (simp add: power2_eq_square)
    show ?thesis unfolding A B X_def[symmetric] by (rule aux[OF X d2])
  qed
  finally show ?thesis .
qed


subsection \<open>The probability of a window\<close>

text \<open>Lemma 7 (iii) of the paper, first for the windows to the right of \<open>n\<close>.\<close>

lemma poisson_window:
  assumes n: "0 < n"
  shows "1/2 - real n / (real n + (real w + 1)^2)
       \<le> measure_pmf.prob (poisson_pmf (real n)) {n..n + w}"
proof -
  let ?p = "poisson_pmf (real n)"
  have rn: "0 < real n" using n by simp
  have "{n..} = {n..n + w} \<union> {k. real n + (real w + 1) \<le> real k}"
  proof (intro set_eqI iffI)
    fix k assume "k \<in> {n..}"
    thus "k \<in> {n..n + w} \<union> {k. real n + (real w + 1) \<le> real k}"
      by (cases "k \<le> n + w") auto
  next
    fix k assume "k \<in> {n..n + w} \<union> {k. real n + (real w + 1) \<le> real k}"
    thus "k \<in> {n..}" by auto
  qed
  hence "measure_pmf.prob ?p {n..}
      \<le> measure_pmf.prob ?p {n..n + w} + measure_pmf.prob ?p {k. real n + (real w + 1) \<le> real k}"
    using measure_Un_le[of "{n..n + w}" "measure_pmf ?p" "{k. real n + (real w + 1) \<le> real k}"]
    by simp
  moreover have "measure_pmf.prob ?p {k. real n + (real w + 1) \<le> real k}
      \<le> real n / (real n + (real w + 1)^2)"
    by (rule poisson_cantelli[OF rn]) simp
  moreover have "1/2 \<le> measure_pmf.prob ?p {n..}" by (rule poisson_ge_half[OF n])
  ultimately show ?thesis by linarith
qed

lemma poisson_window_sqrt:
  assumes n: "0 < n" and w: "4 * real n \<le> (real w + 1)^2"
  shows "3/10 \<le> measure_pmf.prob (poisson_pmf (real n)) {n..n + w}"
proof -
  have rn: "0 < real n" using n by simp
  have "real n / (real n + (real w + 1)^2) \<le> real n / (5 * real n)"
    using w rn by (intro divide_left_mono) auto
  also have "\<dots> = 1/5" using rn by simp
  finally have "real n / (real n + (real w + 1)^2) \<le> 1/5" .
  thus ?thesis using poisson_window[OF n, of w] by linarith
qed

text \<open>A bound of Stirling type: \<open>n! \<le> e \<surd>n (n/e)\<^sup>n\<close> for \<open>n \<ge> 1\<close>, in logarithmic form.\<close>

lemma ln_fact_le:
  assumes "0 < n"
  shows "ln (fact n :: real) \<le> 1 + ln (real n) / 2 + real n * ln (real n) - real n"
  using assms
proof (induction n rule: nat_induct_non_zero)
  case 1
  show ?case by simp
next
  case (Suc n)
  define x where "x = real n"
  have x: "0 < x" unfolding x_def using Suc.hyps by simp
  have step: "2 * ((x + 1) - x) / (x + (x + 1)) \<le> ln (x + 1) - ln x"
    by (rule ln_inverse_approx_ge[OF x]) simp
  have "1 \<le> (x + 1/2) * (2 * ((x + 1) - x) / (x + (x + 1)))"
    using x by (simp add: field_simps)
  also have "\<dots> \<le> (x + 1/2) * (ln (x + 1) - ln x)"
    using x by (intro mult_left_mono step) simp
  finally have key: "1 \<le> (x + 1/2) * (ln (x + 1) - ln x)" .
  have "ln (fact (Suc n) :: real) = ln (x + 1) + ln (fact n)"
    unfolding x_def by (simp add: ln_mult add.commute)
  also have "\<dots> \<le> ln (x + 1) + (1 + ln x / 2 + x * ln x - x)"
    using Suc.IH by (simp add: x_def)
  also have "\<dots> \<le> 1 + ln (x + 1) / 2 + (x + 1) * ln (x + 1) - (x + 1)"
    using key by (simp add: algebra_simps)
  finally show ?case by (simp add: x_def add.commute)
qed

lemma poisson_point:
  assumes n: "0 < n"
  shows "1 / (exp 1 * sqrt (real n)) \<le> pmf (poisson_pmf (real n)) n"
proof -
  define x where "x = real n"
  have x: "0 < x" unfolding x_def using n by simp
  have L: "ln (fact n :: real) \<le> 1 + ln x / 2 + x * ln x - x"
    unfolding x_def by (rule ln_fact_le[OF n])
  have "(fact n :: real) = exp (ln (fact n))" by simp
  also have "\<dots> \<le> exp (1 + ln x / 2 + x * ln x - x)"
    by (rule iffD2[OF exp_le_cancel_iff L])
  also have "\<dots> = exp 1 * exp (ln x / 2) * exp (x * ln x) * exp (- x)"
    by (simp add: exp_add[symmetric] exp_diff exp_minus field_simps)
  also have "exp (ln x / 2) = sqrt x"
    using x by (simp add: ln_sqrt[symmetric])
  also have "exp (x * ln x) = x^n"
    unfolding x_def using x by (simp add: exp_of_nat_mult x_def)
  finally have f: "(fact n :: real) \<le> exp 1 * sqrt x * x^n * exp (- x)" .
  have pos: "0 < exp 1 * sqrt x" using x by simp
  have xn: "0 < x^n * exp (- x)" using x by simp
  have "1 / (exp 1 * sqrt x) = (x^n * exp (- x)) / (exp 1 * sqrt x * (x^n * exp (- x)))"
    using xn by simp
  also have "\<dots> \<le> (x^n * exp (- x)) / fact n"
  proof (rule divide_left_mono)
    show "fact n \<le> exp 1 * sqrt x * (x^n * exp (- x))" using f by (simp add: mult.assoc)
    show "0 \<le> x^n * exp (- x)" using xn by simp
    have "0 < (fact n :: real)" by simp
    thus "0 < exp 1 * sqrt x * (x^n * exp (- x)) * fact n"
      using mult_pos_pos[OF mult_pos_pos[OF pos xn]] by blast
  qed
  also have "\<dots> = pmf (poisson_pmf x) n" using x by simp
  finally show ?thesis by (simp only: x_def)
qed


subsection \<open>The windows to the left of \<open>n\<close>\<close>

lemma poisson_cantelli_lower:
  fixes a d :: real
  assumes a: "0 < a" and d: "0 < d"
  shows "measure_pmf.prob (poisson_pmf a) {k. real k \<le> a - d} \<le> a / (a + d^2)"
proof -
  let ?p = "poisson_pmf a"
  define u where "u = a / d"
  have u: "0 < u" unfolding u_def using a d by simp
  define b where "b = a + u"
  define q where "q k = (real k - b)^2" for k :: nat
  note i1 = poisson_moment1[OF a] and i2 = poisson_moment2[OF a]
  have q_eq: "q = (\<lambda>k. (real k)^2 - 2 * b * real k + b^2)"
    by (rule ext) (simp add: q_def power2_eq_square algebra_simps)
  have iq: "integrable (measure_pmf ?p) q"
    unfolding q_eq
    by (intro Bochner_Integration.integrable_add Bochner_Integration.integrable_diff
          integrable_mult_right i1(1) i2(1)) simp
  have "measure_pmf.expectation ?p q
      = measure_pmf.expectation ?p (\<lambda>k. (real k)^2) - 2 * b * measure_pmf.expectation ?p (\<lambda>k. real k) + b^2"
    unfolding q_eq using i1(1) i2(1) by simp
  also have "\<dots> = a + u^2"
    unfolding i1(2) i2(2) b_def by (simp add: power2_eq_square algebra_simps)
  finally have eq: "measure_pmf.expectation ?p q = a + u^2" .
  have du: "0 < d + u" using d u by simp
  have pt: "indicator {k. real k \<le> a - d} k \<le> q k / (d + u)^2" for k :: nat
  proof (cases "real k \<le> a - d")
    case True
    have "d + u \<le> b - real k" using True by (simp add: b_def)
    hence "(d + u)^2 \<le> (b - real k)^2" using du by (intro power_mono) auto
    also have "(b - real k)^2 = (real k - b)^2" by (rule power2_commute)
    finally have "1 \<le> q k / (d + u)^2" using du by (simp add: q_def)
    thus ?thesis using True by simp
  next
    case False
    have "0 \<le> q k / (d + u)^2" by (simp add: q_def)
    thus ?thesis using False by simp
  qed
  have "measure_pmf.prob ?p {k. real k \<le> a - d}
      = measure_pmf.expectation ?p (indicator {k. real k \<le> a - d})"
    by simp
  also have "\<dots> \<le> measure_pmf.expectation ?p (\<lambda>k. q k / (d + u)^2)"
    by (intro integral_mono pt Bochner_Integration.integrable_divide iq)
       (rule measure_pmf.integrable_const_bound[where B = 1], auto simp: indicator_def)
  also have "\<dots> = (a + u^2) / (d + u)^2" by (simp add: eq)
  also have "\<dots> = a / (a + d^2)"
  proof -
    define X where "X = a + d^2"
    have "0 < X" unfolding X_def using a by (intro add_pos_nonneg) simp_all
    hence X: "X \<noteq> 0" by simp
    have d2: "d^2 \<noteq> 0" using d by simp
    have A: "a + u^2 = a * X / d^2"
      unfolding u_def X_def using d by (simp add: field_simps power2_eq_square)
    have B: "(d + u)^2 = X^2 / d^2"
      unfolding u_def X_def using d by (simp add: field_simps power2_eq_square)
    have aux: "(a * X / D) / (X^2 / D) = a / X" if "X \<noteq> 0" "D \<noteq> 0" for D :: real
      using that by (simp add: power2_eq_square)
    show ?thesis unfolding A B X_def[symmetric] by (rule aux[OF X d2])
  qed
  finally show ?thesis .
qed

text \<open>
  Lemma 7 (iii) of the paper for the windows to the left of \<open>n\<close>. The
  difference \<open>n - w\<close> is that of natural numbers, so a width \<open>w \<ge> n\<close> gives
  the whole half-line \<open>{..n}\<close>.
\<close>

lemma poisson_window_left:
  assumes n: "0 < n"
  shows "1/2 - real n / (real n + (real w + 1)^2)
       \<le> measure_pmf.prob (poisson_pmf (real n)) {n - w..n}"
proof -
  let ?p = "poisson_pmf (real n)"
  let ?B = "{k. real k \<le> real n - (real w + 1)}"
  have rn: "0 < real n" using n by simp
  have sub: "{..n} \<subseteq> {n - w..n} \<union> ?B"
  proof
    fix k assume "k \<in> {..n}"
    hence kn: "k \<le> n" by simp
    show "k \<in> {n - w..n} \<union> ?B"
    proof (cases "n - w \<le> k")
      case True
      thus ?thesis using kn by simp
    next
      case False
      hence "k + w + 1 \<le> n" by linarith
      hence "real (k + w + 1) \<le> real n" by (rule of_nat_mono)
      hence "real k \<le> real n - (real w + 1)" by simp
      thus ?thesis by simp
    qed
  qed
  have "measure_pmf.prob ?p {..n} \<le> measure_pmf.prob ?p ({n - w..n} \<union> ?B)"
    by (rule measure_pmf.finite_measure_mono[OF sub]) simp
  also have "\<dots> \<le> measure_pmf.prob ?p {n - w..n} + measure_pmf.prob ?p ?B"
    by (rule measure_Un_le) simp_all
  finally have "measure_pmf.prob ?p {..n}
      \<le> measure_pmf.prob ?p {n - w..n} + measure_pmf.prob ?p ?B" .
  moreover have "measure_pmf.prob ?p ?B \<le> real n / (real n + (real w + 1)^2)"
    by (rule poisson_cantelli_lower[OF rn]) simp
  moreover have "1/2 \<le> measure_pmf.prob ?p {..n}" by (rule poisson_le_half[OF n])
  ultimately show ?thesis by linarith
qed

lemma poisson_window_left_sqrt:
  assumes n: "0 < n" and w: "4 * real n \<le> (real w + 1)^2"
  shows "3/10 \<le> measure_pmf.prob (poisson_pmf (real n)) {n - w..n}"
proof -
  have rn: "0 < real n" using n by simp
  have "real n / (real n + (real w + 1)^2) \<le> real n / (5 * real n)"
    using w rn by (intro divide_left_mono) auto
  also have "\<dots> = 1/5" using rn by simp
  finally have "real n / (real n + (real w + 1)^2) \<le> 1/5" .
  thus ?thesis using poisson_window_left[OF n, of w] by linarith
qed


subsection \<open>Tilting the Poisson model\<close>

lemma poisson_tilt_pmf:
  fixes a z :: real
  assumes a: "0 < a" and z: "0 < z"
  shows "pmf (poisson_pmf a) k * z^k = exp (a * (z - 1)) * pmf (poisson_pmf (a * z)) k"
proof -
  have az: "0 < a * z" using a z by simp
  have e: "exp (a * (z - 1)) * exp (- (a * z)) = exp (- a)"
    by (simp add: exp_add[symmetric] algebra_simps)
  have "exp (a * (z - 1)) * ((a * z)^k / fact k * exp (- (a * z)))
      = (a * z)^k / fact k * (exp (a * (z - 1)) * exp (- (a * z)))"
    by simp
  also have "\<dots> = a^k / fact k * exp (- a) * z^k"
    unfolding e by (simp add: power_mult_distrib)
  finally show ?thesis using a az by simp
qed

text \<open>
  Weighting the Poisson model with mean \<open>a\<close> by \<open>z\<^sup>N\<close>, where \<open>N\<close> is the number
  of items, gives \<open>e\<^sup>a\<^sup>(\<^sup>z\<^sup>-\<^sup>1\<^sup>)\<close> times the Poisson model with mean \<open>a z\<close>. So the
  moment generating function of a statistic of the registers plus a
  multiple of \<open>N\<close> is, up to this explicit factor, that of the statistic
  alone in another Poisson model, in which the registers are again
  independent.
\<close>

lemma poi_joint_tilt:
  fixes a z :: real and G :: "(nat \<Rightarrow> nat) \<Rightarrow> ennreal"
  assumes a: "0 < a" and z: "0 < z"
  shows "(\<integral>\<^sup>+x. ennreal (z^(fst x)) * G (snd x) \<partial>measure_pmf (poi_joint m a))
       = ennreal (exp (a * (z - 1))) * (\<integral>\<^sup>+v. G v \<partial>measure_pmf (poi_regs m (a * z)))"
proof -
  let ?p = "poisson_pmf a" and ?q = "poisson_pmf (a * z)"
  define E where "E k = (\<integral>\<^sup>+v. G v \<partial>measure_pmf (regs_pmf m k))" for k
  define c where "c = exp (a * (z - 1))"
  have "(\<integral>\<^sup>+x. ennreal (z^(fst x)) * G (snd x) \<partial>measure_pmf (poi_joint m a))
      = (\<integral>\<^sup>+k. ennreal (z^k) * E k \<partial>measure_pmf ?p)"
    unfolding poi_joint_def E_def by (simp add: nn_integral_cmult)
  also have "\<dots> = (\<integral>\<^sup>+k. ennreal (pmf ?p k) * (ennreal (z^k) * E k) \<partial>count_space UNIV)"
    by (rule nn_integral_measure_pmf)
  also have "\<dots> = (\<integral>\<^sup>+k. ennreal c * (ennreal (pmf ?q k) * E k) \<partial>count_space UNIV)"
  proof (intro nn_integral_cong)
    fix k
    have "ennreal (pmf ?p k) * ennreal (z^k) = ennreal (pmf ?p k * z^k)"
      using z by (simp add: ennreal_mult)
    also have "\<dots> = ennreal (c * pmf ?q k)" unfolding c_def by (simp only: poisson_tilt_pmf[OF a z])
    also have "\<dots> = ennreal c * ennreal (pmf ?q k)"
      by (rule ennreal_mult) (simp_all add: c_def)
    finally have e: "ennreal (pmf ?p k) * ennreal (z^k) = ennreal c * ennreal (pmf ?q k)" .
    show "ennreal (pmf ?p k) * (ennreal (z^k) * E k) = ennreal c * (ennreal (pmf ?q k) * E k)"
      by (simp only: mult.assoc[symmetric] e)
  qed
  also have "\<dots> = ennreal c * (\<integral>\<^sup>+k. ennreal (pmf ?q k) * E k \<partial>count_space UNIV)"
    by (rule nn_integral_cmult) simp
  also have "\<dots> = ennreal c * (\<integral>\<^sup>+k. E k \<partial>measure_pmf ?q)"
    by (simp only: nn_integral_measure_pmf)
  also have "\<dots> = ennreal c * (\<integral>\<^sup>+v. G v \<partial>measure_pmf (poi_regs m (a * z)))"
    unfolding poi_regs_def E_def by simp
  finally show ?thesis by (simp only: c_def)
qed

end
