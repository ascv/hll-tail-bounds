section \<open>The Poisson model\<close>

text \<open>
  The second half of the paper analyses Ertl's estimator through a model
  in which the number of items is a Poisson variable (Section 10 of the
  paper). This theory defines that model as a mixture: draw the number
  of items \<open>N\<close> from a Poisson law, then fill the registers with \<open>N\<close> items
  as in the model of Section 2.1. It proves the two facts the analysis
  needs.

  \<^item> The registers of the Poisson model are independent and identically
    distributed (\<open>poisson_registers_independent\<close>).
  \<^item> An increasing or decreasing event of the registers is at most twice
    as likely with exactly \<open>n\<close> items as in the Poisson model with mean \<open>n\<close>
    (Lemma 7 of the paper for the half-line window; \<open>transfer_window_up\<close>
    and \<open>transfer_window_down\<close> are the statements for a general window).
    The factor two is the fact that \<open>n\<close> is a median of the Poisson law
    with mean \<open>n\<close>, which is proved here directly.
\<close>

theory HLL_Poisson
  imports HLL_Model
begin

subsection \<open>The median of a Poisson law with integer mean\<close>

text \<open>
  For the upper half we pair the point \<open>n - 1 - j\<close> with the point \<open>n + j\<close>:
  the second has at least the probability of the first.
\<close>

lemma poisson_pair:
  fixes n j :: nat
  assumes "j < n"
  shows "(fact (n + j) :: real) \<le> real n ^ (2 * j + 1) * fact (n - Suc j)"
  using assms
proof (induct j)
  case 0
  then obtain k where n: "n = Suc k" by (cases n) auto
  show ?case by (simp add: n)
next
  case (Suc j)
  then obtain k where n: "n = Suc (Suc j + k)" using less_iff_Suc_add by auto
  have e1: "n - Suc j = Suc k" and e2: "n - Suc (Suc j) = k" using n by arith+
  have IH: "(fact (n + j) :: real) \<le> real n ^ (2 * j + 1) * fact (Suc k)"
    using Suc.hyps Suc.prems e1 by simp
  have q: "real (n + j + 1) * real (Suc k) \<le> (real n)^2"
  proof -
    have a: "real (Suc k) = real n - real j - 1" using n by simp
    have b: "real (n + j + 1) = real n + real j + 1" by simp
    have "real (n + j + 1) * real (Suc k) = (real n)^2 - (real j + 1)^2"
      unfolding a b by (simp add: power2_eq_square algebra_simps)
    thus ?thesis by simp
  qed
  have ex: "2 * Suc j + 1 = 2 + (2 * j + 1)" by simp
  have "(fact (n + Suc j) :: real) = real (n + j + 1) * fact (n + j)" by simp
  also have "\<dots> \<le> real (n + j + 1) * (real n ^ (2 * j + 1) * fact (Suc k))"
    by (intro mult_left_mono IH) simp
  also have "\<dots> = (real (n + j + 1) * real (Suc k)) * (real n ^ (2 * j + 1) * fact k)"
    by (simp only: fact_Suc of_nat_mult mult_ac)
  also have "\<dots> \<le> (real n)^2 * (real n ^ (2 * j + 1) * fact k)"
    by (intro mult_right_mono q) simp
  also have "\<dots> = real n ^ (2 * Suc j + 1) * fact k"
    unfolding ex by (simp only: power_add mult.assoc)
  finally show ?case by (simp only: e2)
qed

lemma poisson_pmf_pair:
  fixes n j :: nat
  assumes "j < n"
  shows "pmf (poisson_pmf (real n)) (n - Suc j) \<le> pmf (poisson_pmf (real n)) (n + j)"
proof -
  have n0: "0 < real n" using assms by simp
  define a where "a = n - Suc j"
  have e: "a + (2 * j + 1) = n + j" using assms by (simp add: a_def)
  have "real n ^ a * fact (n + j) \<le> real n ^ a * (real n ^ (2 * j + 1) * fact a)"
    unfolding a_def by (intro mult_left_mono poisson_pair[OF assms]) simp
  also have "\<dots> = real n ^ (n + j) * fact a"
    by (simp only: e[symmetric] power_add mult.assoc)
  finally have "real n ^ a * fact (n + j) \<le> real n ^ (n + j) * fact a" .
  hence "real n ^ a / fact a \<le> real n ^ (n + j) / fact (n + j)"
    by (simp add: field_simps)
  hence "real n ^ a / fact a * exp (- real n) \<le> real n ^ (n + j) / fact (n + j) * exp (- real n)"
    by (intro mult_right_mono) simp_all
  thus ?thesis using n0 by (simp add: a_def)
qed

lemma poisson_ge_half:
  fixes n :: nat
  assumes "0 < n"
  shows "1/2 \<le> measure_pmf.prob (poisson_pmf (real n)) {n..}"
proof -
  let ?p = "poisson_pmf (real n)"
  have "measure_pmf.prob ?p {..<n} = (\<Sum>k<n. pmf ?p k)"
    by (rule measure_measure_pmf_finite) simp
  also have "\<dots> = (\<Sum>i<n. pmf ?p (n - Suc i))"
    by (rule sum.nat_diff_reindex[symmetric])
  also have "\<dots> \<le> (\<Sum>i<n. pmf ?p (n + i))"
    by (intro sum_mono poisson_pmf_pair) simp
  also have "\<dots> = (\<Sum>i\<in>{0..<n}. pmf ?p (i + n))"
    by (simp add: atLeast0LessThan add.commute)
  also have "\<dots> = (\<Sum>k\<in>{0 + n..<n + n}. pmf ?p k)"
    by (rule sum.shift_bounds_nat_ivl[symmetric])
  also have "\<dots> = measure_pmf.prob ?p {0 + n..<n + n}"
    by (rule measure_measure_pmf_finite[symmetric]) simp
  also have "\<dots> \<le> measure_pmf.prob ?p {n..}"
    by (intro measure_pmf.finite_measure_mono) auto
  finally have le: "measure_pmf.prob ?p {..<n} \<le> measure_pmf.prob ?p {n..}" .
  have "{n..} = space (measure_pmf ?p) - {..<n}" by auto
  hence "measure_pmf.prob ?p {n..} = 1 - measure_pmf.prob ?p {..<n}"
    by (simp only: measure_pmf.prob_compl sets_measure_pmf UNIV_I)
  thus ?thesis using le by simp
qed

text \<open>
  For the lower half we use the derivative of the distribution function
  with respect to the mean, and compare the means \<open>n - s\<close> and \<open>n + s\<close>.
\<close>

lemma poisson_cdf_deriv:
  "((\<lambda>x::real. \<Sum>k\<le>n. x^k / fact k * exp (- x)) has_real_derivative
      - (x^n / fact n * exp (- x))) (at x)"
proof (induct n)
  case 0
  show ?case by (auto intro!: derivative_eq_intros)
next
  case (Suc n)
  have p1: "((\<lambda>x::real. x^Suc n) has_real_derivative real (Suc n) * x^n) (at x)"
    using DERIV_pow[of "Suc n" x] by simp
  have p2: "((\<lambda>x::real. exp (- x)) has_real_derivative - exp (- x)) (at x)"
    by (auto intro!: derivative_eq_intros)
  have p: "((\<lambda>x::real. x^Suc n * exp (- x)) has_real_derivative
      (real (Suc n) * x^n) * exp (- x) + (- exp (- x)) * x^Suc n) (at x)"
    by (rule DERIV_mult[OF p1 p2])
  have c: "((\<lambda>x::real. (1 / fact (Suc n)) * (x^Suc n * exp (- x))) has_real_derivative
      (1 / fact (Suc n)) * ((real (Suc n) * x^n) * exp (- x) + (- exp (- x)) * x^Suc n)) (at x)"
    by (rule DERIV_cmult[OF p])
  have r: "(1 / fact (Suc n)) * ((real (Suc n) * x^n) * exp (- x) + (- exp (- x)) * x^Suc n)
      = x^n / fact n * exp (- x) - x^Suc n / fact (Suc n) * exp (- x)"
  proof -
    have gen: "(1 / F) * ((k * A) * e + (- e) * B) = (k / F) * A * e - B / F * e"
      for F k A B e :: real
      by (simp add: algebra_simps divide_inverse)
    have "(fact (Suc n) :: real) = real (Suc n) * fact n" by (rule fact_Suc)
    hence kf: "real (Suc n) / fact (Suc n) = 1 / (fact n :: real)"
      by (simp del: fact_Suc of_nat_Suc)
    show ?thesis unfolding gen kf by simp
  qed
  have s: "(\<lambda>x::real. \<Sum>k\<le>Suc n. x^k / fact k * exp (- x))
      = (\<lambda>x. (\<Sum>k\<le>n. x^k / fact k * exp (- x)) + (1 / fact (Suc n)) * (x^Suc n * exp (- x)))"
    by (rule ext) simp
  have "((\<lambda>x::real. \<Sum>k\<le>Suc n. x^k / fact k * exp (- x)) has_real_derivative
      - (x^n / fact n * exp (- x))
        + (x^n / fact n * exp (- x) - x^Suc n / fact (Suc n) * exp (- x))) (at x)"
    unfolding s r[symmetric] by (rule DERIV_add[OF Suc c])
  thus ?case by simp
qed

lemma one_minus_exp_two:
  fixes x :: real
  assumes "0 \<le> x"
  shows "(1 - x) * exp (2 * x) \<le> 1 + x"
proof -
  define g where "g = (\<lambda>y::real. (1 + y) * exp (- (2 * y)) - (1 - y))"
  have d: "(g has_real_derivative (1 - (1 + 2 * y) * exp (- (2 * y)))) (at y)" for y
    unfolding g_def by (auto intro!: derivative_eq_intros simp: algebra_simps)
  have nn: "0 \<le> 1 - (1 + 2 * y) * exp (- (2 * y))" for y :: real
  proof -
    have "1 + 2 * y \<le> exp (2 * y)" by (rule exp_ge_add_one_self)
    hence "(1 + 2 * y) * exp (- (2 * y)) \<le> exp (2 * y) * exp (- (2 * y))"
      by (intro mult_right_mono) simp_all
    also have "\<dots> = 1" by (simp add: exp_minus)
    finally show ?thesis by simp
  qed
  have "g 0 \<le> g x"
  proof (rule DERIV_nonneg_imp_nondecreasing[of 0 x g, OF assms])
    fix y :: real
    show "\<exists>z. (g has_real_derivative z) (at y) \<and> 0 \<le> z" using d[of y] nn[of y] by blast
  qed
  hence "1 - x \<le> (1 + x) * exp (- (2 * x))" by (simp add: g_def)
  hence "(1 - x) * exp (2 * x) \<le> (1 + x) * exp (- (2 * x)) * exp (2 * x)"
    by (intro mult_right_mono) simp_all
  also have "\<dots> = 1 + x" by (simp add: exp_minus)
  finally show ?thesis .
qed

lemma poisson_le_half:
  fixes n :: nat
  assumes "0 < n"
  shows "1/2 \<le> measure_pmf.prob (poisson_pmf (real n)) {..n}"
proof -
  define Q where "Q = (\<lambda>x::real. \<Sum>k\<le>n. x^k / fact k * exp (- x))"
  define f where "f = (\<lambda>x::real. x^n / fact n * exp (- x))"
  define \<Psi> where "\<Psi> = (\<lambda>s::real. Q (real n - s) + Q (real n + s))"
  have n0: "0 < real n" using assms by simp
  have dQ: "(Q has_real_derivative - f x) (at x)" for x
    unfolding Q_def f_def by (rule poisson_cdf_deriv)
  have a: "((\<lambda>s. Q (real n - s)) has_real_derivative (- f (real n - s)) * (- 1)) (at s)" for s
    by (rule DERIV_chain'[OF _ dQ]) (auto intro!: derivative_eq_intros)
  have b: "((\<lambda>s. Q (real n + s)) has_real_derivative (- f (real n + s)) * 1) (at s)" for s
    by (rule DERIV_chain'[OF _ dQ]) (auto intro!: derivative_eq_intros)
  have d\<Psi>: "(\<Psi> has_real_derivative (f (real n - s) - f (real n + s))) (at s)" for s
    using DERIV_add[OF a b, of s] unfolding \<Psi>_def by simp
  have key: "f (real n - s) \<le> f (real n + s)" if s: "0 \<le> s" "s \<le> real n" for s
  proof -
    define x where "x = s / real n"
    have x0: "0 \<le> x" using s n0 by (simp add: x_def)
    have sx: "s = x * real n" using n0 by (simp add: x_def)
    have "(real n - s) * exp (2 * x) = real n * ((1 - x) * exp (2 * x))"
      unfolding sx by (simp add: algebra_simps)
    also have "\<dots> \<le> real n * (1 + x)"
      by (intro mult_left_mono one_minus_exp_two x0) simp
    also have "\<dots> = real n + s" unfolding sx by (simp add: algebra_simps)
    finally have base: "(real n - s) * exp (2 * x) \<le> real n + s" .
    have "((real n - s) * exp (2 * x))^n \<le> (real n + s)^n"
      using s by (intro power_mono base mult_nonneg_nonneg) simp_all
    moreover have "((real n - s) * exp (2 * x))^n = (real n - s)^n * exp (2 * s)"
    proof -
      have "exp (2 * x) ^ n = exp (real n * (2 * x))" by (rule exp_of_nat_mult[symmetric])
      also have "real n * (2 * x) = 2 * s" unfolding sx by simp
      finally show ?thesis by (simp add: power_mult_distrib)
    qed
    ultimately have pw: "(real n - s)^n * exp (2 * s) \<le> (real n + s)^n" by simp
    have ee: "exp (- (real n - s)) = exp (2 * s) * exp (- (real n + s))"
      by (simp add: exp_add[symmetric])
    have "f (real n - s) = ((real n - s)^n * exp (2 * s)) * (exp (- (real n + s)) / fact n)"
      unfolding f_def ee by simp
    also have "\<dots> \<le> (real n + s)^n * (exp (- (real n + s)) / fact n)"
      by (intro mult_right_mono pw) simp
    also have "\<dots> = f (real n + s)" by (simp add: f_def)
    finally show ?thesis .
  qed
  have "\<Psi> (real n) \<le> \<Psi> 0"
  proof (rule DERIV_nonpos_imp_nonincreasing[of 0 "real n" \<Psi>])
    show "0 \<le> real n" by simp
    fix s :: real assume "0 \<le> s" "s \<le> real n"
    hence "f (real n - s) - f (real n + s) \<le> 0" using key by simp
    thus "\<exists>y. (\<Psi> has_real_derivative y) (at s) \<and> y \<le> 0" using d\<Psi> by blast
  qed
  moreover have "Q 0 = 1" by (simp add: Q_def sum.atMost_shift)
  moreover have "0 \<le> Q (real n + real n)"
    unfolding Q_def by (intro sum_nonneg) simp
  ultimately have "1 \<le> 2 * Q (real n)" by (simp add: \<Psi>_def)
  moreover have "measure_pmf.prob (poisson_pmf (real n)) {..n} = Q (real n)"
  proof -
    have "measure_pmf.prob (poisson_pmf (real n)) {..n} = (\<Sum>k\<le>n. pmf (poisson_pmf (real n)) k)"
      by (rule measure_measure_pmf_finite) simp
    thus ?thesis using n0 by (simp add: Q_def)
  qed
  ultimately show ?thesis by simp
qed


subsection \<open>Two general facts about discrete laws\<close>

text \<open>The probability of an event under a mixture.\<close>

lemma prob_bind_pmf:
  "measure_pmf.prob (bind_pmf p f) X
     = measure_pmf.expectation p (\<lambda>x. measure_pmf.prob (f x) X)"
proof -
  have int: "integrable (measure_pmf p) (\<lambda>x. measure_pmf.prob (f x) X)"
    by (rule measure_pmf.integrable_const_bound[where B = 1]) auto
  have "ennreal (measure_pmf.prob (bind_pmf p f) X) = emeasure (measure_pmf (bind_pmf p f)) X"
    by (simp add: measure_pmf.emeasure_eq_measure)
  also have "\<dots> = (\<integral>\<^sup>+x. emeasure (measure_pmf (f x)) X \<partial>measure_pmf p)" by simp
  also have "\<dots> = (\<integral>\<^sup>+x. ennreal (measure_pmf.prob (f x) X) \<partial>measure_pmf p)"
    by (simp add: measure_pmf.emeasure_eq_measure)
  also have "\<dots> = ennreal (measure_pmf.expectation p (\<lambda>x. measure_pmf.prob (f x) X))"
    by (rule nn_integral_eq_integral[OF int]) simp
  finally show ?thesis
    by (subst (asm) ennreal_inj) (auto intro!: integral_nonneg_AE)
qed

text \<open>
  A law on vectors of \<open>m\<close> natural numbers is determined by its joint
  distribution function.
\<close>

lemma vector_pmf_eqI:
  fixes p q :: "(nat \<Rightarrow> nat) pmf"
  assumes sp: "\<And>v j. v \<in> set_pmf p \<Longrightarrow> m \<le> j \<Longrightarrow> v j = undefined"
    and sq: "\<And>v j. v \<in> set_pmf q \<Longrightarrow> m \<le> j \<Longrightarrow> v j = undefined"
    and cdf: "\<And>l. measure_pmf.prob p {v. \<forall>j<m. v j \<le> l j} = measure_pmf.prob q {v. \<forall>j<m. v j \<le> l j}"
  shows "p = q"
proof -
  define E where "E S a l = {v::nat \<Rightarrow> nat. (\<forall>j\<in>S. v j = a j) \<and> (\<forall>j\<in>{..<m} - S. v j \<le> l j)}"
    for S :: "nat set" and a l :: "nat \<Rightarrow> nat"
  have step: "measure_pmf.prob p (E S a l) = measure_pmf.prob q (E S a l)"
    if "finite S" "S \<subseteq> {..<m}" for S a l
    using that
  proof (induct S arbitrary: l)
    case empty
    have "E {} a l = {v. \<forall>j<m. v j \<le> l j}" by (auto simp: E_def)
    thus ?case by (simp only: cdf)
  next
    case (insert x S)
    have xm: "x < m" and xS: "x \<notin> S" and Sm: "S \<subseteq> {..<m}" using insert by auto
    have mem: "v \<in> E T a l' \<longleftrightarrow> (\<forall>j\<in>T. v j = a j) \<and> (\<forall>j\<in>{..<m} - T. v j \<le> l' j)"
      for v T l'
      by (simp add: E_def)
    have xin: "x \<in> {..<m} - S" using xm xS by simp
    have upd: "(\<forall>j\<in>{..<m} - S. v j \<le> (l(x := c)) j)
        \<longleftrightarrow> v x \<le> c \<and> (\<forall>j\<in>{..<m} - insert x S. v j \<le> l j)" for v c
    proof
      assume h: "\<forall>j\<in>{..<m} - S. v j \<le> (l(x := c)) j"
      have "v x \<le> (l(x := c)) x" using h xin by blast
      hence hx: "v x \<le> c" by simp
      have "v j \<le> l j" if "j \<in> {..<m} - insert x S" for j
      proof -
        have jS: "j \<in> {..<m} - S" and jx: "j \<noteq> x" using that by auto
        have "v j \<le> (l(x := c)) j" using h jS by blast
        thus ?thesis using jx by simp
      qed
      thus "v x \<le> c \<and> (\<forall>j\<in>{..<m} - insert x S. v j \<le> l j)" using hx by blast
    next
      assume h: "v x \<le> c \<and> (\<forall>j\<in>{..<m} - insert x S. v j \<le> l j)"
      show "\<forall>j\<in>{..<m} - S. v j \<le> (l(x := c)) j"
      proof
        fix j assume "j \<in> {..<m} - S"
        thus "v j \<le> (l(x := c)) j" using h by (cases "j = x") auto
      qed
    qed
    have ins: "v \<in> E (insert x S) a l
        \<longleftrightarrow> (\<forall>j\<in>S. v j = a j) \<and> v x = a x \<and> (\<forall>j\<in>{..<m} - insert x S. v j \<le> l j)" for v
      unfolding mem by auto
    show ?case
    proof (cases "a x")
      case 0
      have e0: "E (insert x S) a l = E S a (l(x := 0))"
      proof (intro set_eqI)
        fix v
        show "v \<in> E (insert x S) a l \<longleftrightarrow> v \<in> E S a (l(x := 0))"
          unfolding ins mem[of v S] upd using 0 by auto
      qed
      show ?thesis unfolding e0 by (rule insert.hyps(3)[OF Sm])
    next
      case (Suc b)
      have arith: "k = Suc b \<longleftrightarrow> k \<le> Suc b \<and> \<not> k \<le> b" for k :: nat by auto
      have eq: "E (insert x S) a l = E S a (l(x := Suc b)) - E S a (l(x := b))"
      proof (intro set_eqI)
        fix v
        show "v \<in> E (insert x S) a l \<longleftrightarrow> v \<in> E S a (l(x := Suc b)) - E S a (l(x := b))"
          unfolding Diff_iff ins mem[of v S] upd Suc arith[of "v x"] by blast
      qed
      have sub: "E S a (l(x := b)) \<subseteq> E S a (l(x := Suc b))"
      proof
        fix v assume "v \<in> E S a (l(x := b))"
        thus "v \<in> E S a (l(x := Suc b))" unfolding mem[of v S] upd by auto
      qed
      have d: "measure_pmf.prob r (E (insert x S) a l)
          = measure_pmf.prob r (E S a (l(x := Suc b))) - measure_pmf.prob r (E S a (l(x := b)))"
        for r :: "(nat \<Rightarrow> nat) pmf"
        unfolding eq by (rule measure_pmf.finite_measure_Diff[OF _ _ sub]) simp_all
      show ?thesis unfolding d by (simp only: insert.hyps(3)[OF Sm])
    qed
  qed
  have pt: "measure_pmf.prob p {v. \<forall>j<m. v j = a j} = measure_pmf.prob q {v. \<forall>j<m. v j = a j}" for a
  proof -
    have "E {..<m} a a = {v. \<forall>j<m. v j = a j}" by (auto simp: E_def)
    thus ?thesis using step[of "{..<m}" a a] by simp
  qed
  have single: "pmf r a = measure_pmf.prob r {v. \<forall>j<m. v j = a j}"
    if r: "\<forall>v\<in>set_pmf r. \<forall>j\<ge>m. v j = undefined"
      and a: "\<forall>j\<ge>m. a j = undefined"
    for r :: "(nat \<Rightarrow> nat) pmf" and a
  proof -
    have "{v. \<forall>j<m. v j = a j} \<inter> set_pmf r = {a} \<inter> set_pmf r"
    proof (intro set_eqI iffI)
      fix v assume "v \<in> {v. \<forall>j<m. v j = a j} \<inter> set_pmf r"
      hence v: "\<forall>j<m. v j = a j" "v \<in> set_pmf r" by auto
      have "v j = a j" for j using v r a by (cases "j < m") auto
      hence "v = a" by (rule ext)
      thus "v \<in> {a} \<inter> set_pmf r" using v by simp
    qed auto
    hence inter: "{v. \<forall>j<m. v j = a j} \<inter> set_pmf r = {a} \<inter> set_pmf r" .
    have "measure_pmf.prob r {v. \<forall>j<m. v j = a j}
        = measure_pmf.prob r ({v. \<forall>j<m. v j = a j} \<inter> set_pmf r)"
      by (rule measure_Int_set_pmf[symmetric])
    also have "\<dots> = measure_pmf.prob r ({a} \<inter> set_pmf r)" by (simp only: inter)
    also have "\<dots> = measure_pmf.prob r {a}" by (rule measure_Int_set_pmf)
    finally show ?thesis by (simp add: measure_pmf_single)
  qed
  show ?thesis
  proof (rule pmf_eqI)
    fix a :: "nat \<Rightarrow> nat"
    show "pmf p a = pmf q a"
    proof (cases "\<forall>j\<ge>m. a j = undefined")
      case True
      have spb: "\<forall>v\<in>set_pmf p. \<forall>j\<ge>m. v j = undefined"
      proof (intro ballI allI impI)
        fix v j assume "v \<in> set_pmf p" "m \<le> j"
        thus "v j = undefined" by (rule sp)
      qed
      have sqb: "\<forall>v\<in>set_pmf q. \<forall>j\<ge>m. v j = undefined"
      proof (intro ballI allI impI)
        fix v j assume "v \<in> set_pmf q" "m \<le> j"
        thus "v j = undefined" by (rule sq)
      qed
      show ?thesis using single[OF spb True] single[OF sqb True] pt[of a] by simp
    next
      case False
      then obtain j where j: "m \<le> j" "a j \<noteq> undefined" by blast
      have "a \<notin> set_pmf p" using sp[of a j] j by blast
      moreover have "a \<notin> set_pmf q" using sq[of a j] j by blast
      ultimately have "pmf p a = 0" "pmf q a = 0" by (simp_all add: pmf_eq_0_set_pmf)
      thus ?thesis by simp
    qed
  qed
qed


subsection \<open>The model with a given number of items\<close>

text \<open>
  The model of Section 2.1 for any number \<open>k \<ge> 0\<close> of items, as a law on the
  vector of the \<open>m\<close> registers. For \<open>k = n\<close> it is the model of the locale
  \<open>hll\<close> (lemma \<open>prob_regs\<close> below).
\<close>

definition hitem :: "nat \<Rightarrow> (nat \<times> nat) pmf" where
  "hitem m = pair_pmf (pmf_of_set {..<m}) rank_pmf"

definition items_pmf :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<times> nat) pmf" where
  "items_pmf m k = prod_pmf {..<k} (\<lambda>_. hitem m)"

definition regv :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<times> nat) \<Rightarrow> nat \<Rightarrow> nat" where
  "regv m k \<omega> = (\<lambda>j\<in>{..<m}. Max (insert 0 {snd (\<omega> i) |i. i < k \<and> fst (\<omega> i) = j}))"

definition regs_pmf :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) pmf" where
  "regs_pmf m k = map_pmf (regv m k) (items_pmf m k)"

lemma regv_le_iff:
  assumes "j < m"
  shows "regv m k \<omega> j \<le> l \<longleftrightarrow> (\<forall>i<k. fst (\<omega> i) = j \<longrightarrow> snd (\<omega> i) \<le> l)"
proof -
  have "finite {snd (\<omega> i) |i. i < k \<and> fst (\<omega> i) = j}" by simp
  thus ?thesis using assms unfolding regv_def by (subst restrict_apply') (auto simp: Max_le_iff)
qed

lemma regv_outside: "m \<le> j \<Longrightarrow> regv m k \<omega> j = undefined"
  by (simp add: regv_def)

lemma set_regs_pmf: "v \<in> set_pmf (regs_pmf m k) \<Longrightarrow> m \<le> j \<Longrightarrow> v j = undefined"
  by (auto simp: regs_pmf_def regv_outside)

text \<open>A set of register vectors is increasing if raising registers does not leave it.\<close>

definition up_closed :: "nat \<Rightarrow> (nat \<Rightarrow> nat) set \<Rightarrow> bool" where
  "up_closed m A \<longleftrightarrow> (\<forall>f g. f \<in> A \<longrightarrow> (\<forall>j<m. f j \<le> g j) \<longrightarrow> g \<in> A)"

definition down_closed :: "nat \<Rightarrow> (nat \<Rightarrow> nat) set \<Rightarrow> bool" where
  "down_closed m A \<longleftrightarrow> (\<forall>f g. g \<in> A \<longrightarrow> (\<forall>j<m. f j \<le> g j) \<longrightarrow> f \<in> A)"

text \<open>Adding an item can only raise registers.\<close>

lemma regv_upd: "regv m k (fun_upd \<omega> k y) = regv m k \<omega>"
proof -
  have "{snd ((fun_upd \<omega> k y) i) |i. i < k \<and> fst ((fun_upd \<omega> k y) i) = j}
      = {snd (\<omega> i) |i. i < k \<and> fst (\<omega> i) = j}" for j
    by auto
  thus ?thesis by (simp add: regv_def)
qed

lemma regv_Suc_ge:
  assumes "j < m"
  shows "regv m k \<omega> j \<le> regv m (Suc k) \<omega> j"
proof -
  have "regv m k \<omega> j \<le> l" if "regv m (Suc k) \<omega> j \<le> l" for l
    using that by (simp add: regv_le_iff[OF assms])
  thus ?thesis by blast
qed

lemma items_pmf_Suc:
  "items_pmf m (Suc k) = map_pmf (\<lambda>(y, \<omega>). (fun_upd \<omega> k y)) (pair_pmf (hitem m) (items_pmf m k))"
proof -
  have "{..<Suc k} = insert k {..<k}" by auto
  thus ?thesis unfolding items_pmf_def by (simp add: Pi_pmf_insert)
qed

lemma prob_regs_pair:
  "measure_pmf.prob (regs_pmf m k) A
     = measure_pmf.prob (pair_pmf (hitem m) (items_pmf m k)) {z. regv m k (snd z) \<in> A}"
proof -
  have "regs_pmf m k = map_pmf (regv m k) (map_pmf snd (pair_pmf (hitem m) (items_pmf m k)))"
    by (simp only: regs_pmf_def map_snd_pair_pmf)
  also have "\<dots> = map_pmf (\<lambda>z. regv m k (snd z)) (pair_pmf (hitem m) (items_pmf m k))"
    by (rule map_pmf_comp)
  finally show ?thesis by (simp add: vimage_def)
qed

lemma prob_regs_Suc_pair:
  "measure_pmf.prob (regs_pmf m (Suc k)) A
     = measure_pmf.prob (pair_pmf (hitem m) (items_pmf m k))
         {z. regv m (Suc k) ((snd z)(k := fst z)) \<in> A}"
proof -
  have "regs_pmf m (Suc k)
      = map_pmf (\<lambda>z. regv m (Suc k) ((snd z)(k := fst z))) (pair_pmf (hitem m) (items_pmf m k))"
    unfolding regs_pmf_def items_pmf_Suc by (simp add: map_pmf_comp case_prod_unfold)
  thus ?thesis by (simp add: vimage_def)
qed

lemma regs_mono_Suc:
  assumes "up_closed m A"
  shows "measure_pmf.prob (regs_pmf m k) A \<le> measure_pmf.prob (regs_pmf m (Suc k)) A"
proof -
  let ?PP = "pair_pmf (hitem m) (items_pmf m k)"
  have "measure_pmf.prob (regs_pmf m k) A = measure_pmf.prob ?PP {z. regv m k (snd z) \<in> A}"
    by (rule prob_regs_pair)
  also have "\<dots> \<le> measure_pmf.prob ?PP {z. regv m (Suc k) ((snd z)(k := fst z)) \<in> A}"
  proof (intro measure_pmf.finite_measure_mono subsetI)
    fix z :: "(nat \<times> nat) \<times> (nat \<Rightarrow> nat \<times> nat)"
    assume "z \<in> {z. regv m k (snd z) \<in> A}"
    hence a: "regv m k ((snd z)(k := fst z)) \<in> A" by (simp add: regv_upd)
    have "\<forall>j<m. regv m k ((snd z)(k := fst z)) j \<le> regv m (Suc k) ((snd z)(k := fst z)) j"
      using regv_Suc_ge by blast
    hence "regv m (Suc k) ((snd z)(k := fst z)) \<in> A"
      using assms a unfolding up_closed_def by blast
    thus "z \<in> {z. regv m (Suc k) ((snd z)(k := fst z)) \<in> A}" by simp
  qed simp
  also have "\<dots> = measure_pmf.prob (regs_pmf m (Suc k)) A"
    by (rule prob_regs_Suc_pair[symmetric])
  finally show ?thesis .
qed

lemma regs_anti_Suc:
  assumes "down_closed m A"
  shows "measure_pmf.prob (regs_pmf m (Suc k)) A \<le> measure_pmf.prob (regs_pmf m k) A"
proof -
  let ?PP = "pair_pmf (hitem m) (items_pmf m k)"
  have "measure_pmf.prob (regs_pmf m (Suc k)) A
      = measure_pmf.prob ?PP {z. regv m (Suc k) ((snd z)(k := fst z)) \<in> A}"
    by (rule prob_regs_Suc_pair)
  also have "\<dots> \<le> measure_pmf.prob ?PP {z. regv m k (snd z) \<in> A}"
  proof (intro measure_pmf.finite_measure_mono subsetI)
    fix z :: "(nat \<times> nat) \<times> (nat \<Rightarrow> nat \<times> nat)"
    assume "z \<in> {z. regv m (Suc k) ((snd z)(k := fst z)) \<in> A}"
    hence a: "regv m (Suc k) ((snd z)(k := fst z)) \<in> A" by simp
    have "\<forall>j<m. regv m k ((snd z)(k := fst z)) j \<le> regv m (Suc k) ((snd z)(k := fst z)) j"
      using regv_Suc_ge by blast
    hence "regv m k ((snd z)(k := fst z)) \<in> A"
      using assms a unfolding down_closed_def by blast
    thus "z \<in> {z. regv m k (snd z) \<in> A}" by (simp add: regv_upd)
  qed simp
  also have "\<dots> = measure_pmf.prob (regs_pmf m k) A"
    by (rule prob_regs_pair[symmetric])
  finally show ?thesis .
qed

lemma regs_mono:
  assumes "up_closed m A" "k \<le> l"
  shows "measure_pmf.prob (regs_pmf m k) A \<le> measure_pmf.prob (regs_pmf m l) A"
  by (rule lift_Suc_mono_le[of "\<lambda>k. measure_pmf.prob (regs_pmf m k) A",
        OF regs_mono_Suc[OF assms(1)] assms(2)])

lemma regs_anti:
  assumes "down_closed m A" "k \<le> l"
  shows "measure_pmf.prob (regs_pmf m l) A \<le> measure_pmf.prob (regs_pmf m k) A"
  by (rule lift_Suc_antimono_le[of "\<lambda>k. measure_pmf.prob (regs_pmf m k) A",
        OF regs_anti_Suc[OF assms(1)] assms(2)])


subsection \<open>The Poisson model and the transfer lemma\<close>

text \<open>
  The number of items is Poisson with mean \<open>a\<close>; given that it equals \<open>k\<close>,
  the registers are those of the model with \<open>k\<close> items. The first
  definition keeps the number of items, the second only the registers.
\<close>

definition poi_joint :: "nat \<Rightarrow> real \<Rightarrow> (nat \<times> (nat \<Rightarrow> nat)) pmf" where
  "poi_joint m a = bind_pmf (poisson_pmf a) (\<lambda>k. map_pmf (Pair k) (regs_pmf m k))"

definition poi_regs :: "nat \<Rightarrow> real \<Rightarrow> (nat \<Rightarrow> nat) pmf" where
  "poi_regs m a = bind_pmf (poisson_pmf a) (regs_pmf m)"

lemma poi_regs_eq: "poi_regs m a = map_pmf snd (poi_joint m a)"
  by (simp add: poi_regs_def poi_joint_def map_bind_pmf map_pmf_comp)

text \<open>
  Lemma 7 (i) and (ii) of the paper. The window \<open>W\<close> is any set of counts
  on the appropriate side of \<open>n\<close>, and the event \<open>B\<close> of the Poisson model
  may involve the number of items.
\<close>

lemma transfer_window_up:
  assumes up: "up_closed m A"
    and W: "\<And>k. k \<in> W \<Longrightarrow> n \<le> k"
    and B: "\<And>k v. k \<in> W \<Longrightarrow> v \<in> A \<Longrightarrow> (k, v) \<in> B"
  shows "measure_pmf.prob (regs_pmf m n) A * measure_pmf.prob (poisson_pmf a) W
       \<le> measure_pmf.prob (poi_joint m a) B"
proof -
  let ?P = "poisson_pmf a"
  define g where "g k = measure_pmf.prob (regs_pmf m k) {v. (k, v) \<in> B}" for k
  have int_g: "integrable (measure_pmf ?P) g"
    unfolding g_def by (rule measure_pmf.integrable_const_bound[where B = 1]) auto
  have pt: "measure_pmf.prob (regs_pmf m n) A * indicator W k \<le> g k" for k
  proof (cases "k \<in> W")
    case True
    have "measure_pmf.prob (regs_pmf m n) A \<le> measure_pmf.prob (regs_pmf m k) A"
      by (rule regs_mono[OF up W[OF True]])
    also have "\<dots> \<le> g k"
      unfolding g_def using B[OF True] by (intro measure_pmf.finite_measure_mono) auto
    finally show ?thesis using True by simp
  next
    case False
    thus ?thesis by (simp add: g_def)
  qed
  have "measure_pmf.prob (regs_pmf m n) A * measure_pmf.prob ?P W
      = measure_pmf.expectation ?P (\<lambda>k. measure_pmf.prob (regs_pmf m n) A * indicator W k)"
    by simp
  also have "\<dots> \<le> measure_pmf.expectation ?P g"
    by (intro integral_mono int_g pt)
       (rule measure_pmf.integrable_const_bound[where B = 1], auto simp: indicator_def)
  also have "\<dots> = measure_pmf.prob (poi_joint m a) B"
    unfolding poi_joint_def prob_bind_pmf g_def by (simp add: vimage_def)
  finally show ?thesis .
qed

lemma transfer_window_down:
  assumes down: "down_closed m A"
    and W: "\<And>k. k \<in> W \<Longrightarrow> k \<le> n"
    and B: "\<And>k v. k \<in> W \<Longrightarrow> v \<in> A \<Longrightarrow> (k, v) \<in> B"
  shows "measure_pmf.prob (regs_pmf m n) A * measure_pmf.prob (poisson_pmf a) W
       \<le> measure_pmf.prob (poi_joint m a) B"
proof -
  let ?P = "poisson_pmf a"
  define g where "g k = measure_pmf.prob (regs_pmf m k) {v. (k, v) \<in> B}" for k
  have int_g: "integrable (measure_pmf ?P) g"
    unfolding g_def by (rule measure_pmf.integrable_const_bound[where B = 1]) auto
  have pt: "measure_pmf.prob (regs_pmf m n) A * indicator W k \<le> g k" for k
  proof (cases "k \<in> W")
    case True
    have "measure_pmf.prob (regs_pmf m n) A \<le> measure_pmf.prob (regs_pmf m k) A"
      by (rule regs_anti[OF down W[OF True]])
    also have "\<dots> \<le> g k"
      unfolding g_def using B[OF True] by (intro measure_pmf.finite_measure_mono) auto
    finally show ?thesis using True by simp
  next
    case False
    thus ?thesis by (simp add: g_def)
  qed
  have "measure_pmf.prob (regs_pmf m n) A * measure_pmf.prob ?P W
      = measure_pmf.expectation ?P (\<lambda>k. measure_pmf.prob (regs_pmf m n) A * indicator W k)"
    by simp
  also have "\<dots> \<le> measure_pmf.expectation ?P g"
    by (intro integral_mono int_g pt)
       (rule measure_pmf.integrable_const_bound[where B = 1], auto simp: indicator_def)
  also have "\<dots> = measure_pmf.prob (poi_joint m a) B"
    unfolding poi_joint_def prob_bind_pmf g_def by (simp add: vimage_def)
  finally show ?thesis .
qed

text \<open>The half-line window, with the Poisson median: the factor two.\<close>

lemma prob_poi_joint_snd:
  "measure_pmf.prob (poi_joint m a) {z. snd z \<in> A} = measure_pmf.prob (poi_regs m a) A"
  by (simp add: poi_regs_eq vimage_def)

theorem transfer_up:
  assumes "up_closed m A" "0 < n"
  shows "measure_pmf.prob (regs_pmf m n) A \<le> 2 * measure_pmf.prob (poi_regs m (real n)) A"
proof -
  have "measure_pmf.prob (regs_pmf m n) A * measure_pmf.prob (poisson_pmf (real n)) {n..}
      \<le> measure_pmf.prob (poi_joint m (real n)) {z. snd z \<in> A}"
    by (rule transfer_window_up[OF assms(1)]) auto
  moreover have "measure_pmf.prob (regs_pmf m n) A * (1/2)
      \<le> measure_pmf.prob (regs_pmf m n) A * measure_pmf.prob (poisson_pmf (real n)) {n..}"
    by (intro mult_left_mono poisson_ge_half[OF assms(2)]) simp
  ultimately show ?thesis by (simp add: prob_poi_joint_snd)
qed

theorem transfer_down:
  assumes "down_closed m A" "0 < n"
  shows "measure_pmf.prob (regs_pmf m n) A \<le> 2 * measure_pmf.prob (poi_regs m (real n)) A"
proof -
  have "measure_pmf.prob (regs_pmf m n) A * measure_pmf.prob (poisson_pmf (real n)) {..n}
      \<le> measure_pmf.prob (poi_joint m (real n)) {z. snd z \<in> A}"
    by (rule transfer_window_down[OF assms(1)]) auto
  moreover have "measure_pmf.prob (regs_pmf m n) A * (1/2)
      \<le> measure_pmf.prob (regs_pmf m n) A * measure_pmf.prob (poisson_pmf (real n)) {..n}"
    by (intro mult_left_mono poisson_le_half[OF assms(2)]) simp
  ultimately show ?thesis by (simp add: prob_poi_joint_snd)
qed


subsection \<open>The registers of the Poisson model are independent\<close>

text \<open>The joint distribution function of the registers with \<open>k\<close> items.\<close>

lemma hitem_prob:
  assumes m: "0 < m" and j: "j < m"
  shows "measure_pmf.prob (hitem m) {y. fst y = j \<and> l < snd y} = (1/2)^l / real m"
proof -
  have ne: "{..<m} \<noteq> {}" using m by blast
  have fin: "finite {..<m}" by simp
  have "pmf (pmf_of_set {..<m}) j = indicator {..<m} j / real (card {..<m})"
    by (rule pmf_of_set[OF ne fin])
  hence pj: "measure_pmf.prob (pmf_of_set {..<m}) {j} = 1 / real m"
    using j by (simp add: measure_pmf_single)
  have "{y :: nat \<times> nat. fst y = j \<and> l < snd y} = {j} \<times> {r. l < r}" by auto
  hence "measure_pmf.prob (hitem m) {y. fst y = j \<and> l < snd y}
       = measure_pmf.prob (pmf_of_set {..<m}) {j} * measure_pmf.prob rank_pmf {r. l < r}"
    unfolding hitem_def by (simp only: measure_pair_pmf)
  thus ?thesis unfolding pj by (simp add: rank_tail)
qed

lemma set_hitem:
  assumes m: "0 < m" and y: "y \<in> set_pmf (hitem m)"
  shows "fst y < m"
proof -
  have ne: "{..<m} \<noteq> {}" using m by blast
  have fin: "finite {..<m}" by simp
  have sp: "set_pmf (pmf_of_set {..<m}) = {..<m}" by (rule set_pmf_of_set[OF ne fin])
  have "y \<in> set_pmf (pmf_of_set {..<m}) \<times> set_pmf rank_pmf"
    using y unfolding hitem_def set_pair_pmf .
  hence "fst y \<in> set_pmf (pmf_of_set {..<m})" by (cases y) simp
  thus ?thesis unfolding sp by simp
qed

lemma hitem_below:
  assumes m: "0 < m"
  shows "measure_pmf.prob (hitem m) {y. snd y \<le> l (fst y)} = 1 - (\<Sum>j<m. (1/2)^(l j)) / real m"
proof -
  define C where "C j = {y :: nat \<times> nat. fst y = j \<and> l j < snd y}" for j
  have dj: "disjoint_family_on C {..<m}" by (auto simp: disjoint_family_on_def C_def)
  have un: "measure_pmf.prob (hitem m) (\<Union>j<m. C j) = (\<Sum>j<m. measure_pmf.prob (hitem m) (C j))"
    by (rule measure_pmf.finite_measure_finite_Union[OF _ _ dj]) auto
  have "measure_pmf.prob (hitem m) {y. snd y \<le> l (fst y)}
      = measure_pmf.prob (hitem m) (space (measure_pmf (hitem m)) - (\<Union>j<m. C j))"
  proof (rule measure_pmf.finite_measure_eq_AE)
    have eqs: "(y \<in> {y. snd y \<le> l (fst y)})
        = (y \<in> space (measure_pmf (hitem m)) - (\<Union>j<m. C j))"
      if y: "y \<in> set_pmf (hitem m)" for y
    proof -
      have fy: "fst y < m" by (rule set_hitem[OF m y])
      have "y \<in> (\<Union>j<m. C j) \<longleftrightarrow> l (fst y) < snd y"
      proof
        assume "y \<in> (\<Union>j<m. C j)"
        then obtain j where "j < m" "y \<in> C j" by blast
        thus "l (fst y) < snd y" by (simp add: C_def)
      next
        assume "l (fst y) < snd y"
        hence "y \<in> C (fst y)" by (simp add: C_def)
        thus "y \<in> (\<Union>j<m. C j)" using fy by blast
      qed
      thus ?thesis by (simp add: not_less)
    qed
    show "AE y in measure_pmf (hitem m).
        (y \<in> {y. snd y \<le> l (fst y)}) = (y \<in> space (measure_pmf (hitem m)) - (\<Union>j<m. C j))"
      unfolding AE_measure_pmf_iff using eqs by blast
  qed simp_all
  also have "\<dots> = 1 - measure_pmf.prob (hitem m) (\<Union>j<m. C j)"
    by (rule measure_pmf.prob_compl) simp
  finally have e: "measure_pmf.prob (hitem m) {y. snd y \<le> l (fst y)}
      = 1 - measure_pmf.prob (hitem m) (\<Union>j<m. C j)" .
  have "(\<Sum>j<m. measure_pmf.prob (hitem m) (C j)) = (\<Sum>j<m. (1/2)^(l j) / real m)"
    unfolding C_def by (intro sum.cong refl hitem_prob[OF m]) simp
  thus ?thesis unfolding e un by (simp add: sum_divide_distrib)
qed

lemma regs_cdf:
  assumes m: "0 < m"
  shows "measure_pmf.prob (regs_pmf m k) {v. \<forall>j<m. v j \<le> l j}
       = (1 - (\<Sum>j<m. (1/2)^(l j)) / real m)^k"
proof -
  let ?B = "{y :: nat \<times> nat. fst y < m \<longrightarrow> snd y \<le> l (fst y)}"
  have "regv m k -` {v. \<forall>j<m. v j \<le> l j} = Pi {..<k} (\<lambda>_. ?B)"
  proof (intro set_eqI)
    fix \<omega> :: "nat \<Rightarrow> nat \<times> nat"
    have "\<omega> \<in> regv m k -` {v. \<forall>j<m. v j \<le> l j}
        \<longleftrightarrow> (\<forall>j<m. \<forall>i<k. fst (\<omega> i) = j \<longrightarrow> snd (\<omega> i) \<le> l j)"
      by (simp add: regv_le_iff)
    also have "\<dots> \<longleftrightarrow> (\<forall>i<k. fst (\<omega> i) < m \<longrightarrow> snd (\<omega> i) \<le> l (fst (\<omega> i)))" by blast
    also have "\<dots> \<longleftrightarrow> \<omega> \<in> Pi {..<k} (\<lambda>_. ?B)" by (simp add: Pi_def)
    finally show "\<omega> \<in> regv m k -` {v. \<forall>j<m. v j \<le> l j} \<longleftrightarrow> \<omega> \<in> Pi {..<k} (\<lambda>_. ?B)" .
  qed
  hence "measure_pmf.prob (regs_pmf m k) {v. \<forall>j<m. v j \<le> l j}
      = (\<Prod>i<k. measure_pmf.prob (hitem m) ?B)"
    unfolding regs_pmf_def items_pmf_def by (simp add: measure_Pi_pmf_Pi)
  also have "measure_pmf.prob (hitem m) ?B = measure_pmf.prob (hitem m) {y. snd y \<le> l (fst y)}"
  proof (rule measure_pmf.finite_measure_eq_AE)
    show "AE y in measure_pmf (hitem m). (y \<in> ?B) = (y \<in> {y. snd y \<le> l (fst y)})"
      unfolding AE_measure_pmf_iff
    proof
      fix y assume "y \<in> set_pmf (hitem m)"
      hence "fst y < m" by (rule set_hitem[OF m])
      thus "(y \<in> ?B) = (y \<in> {y. snd y \<le> l (fst y)})" by simp
    qed
  qed simp_all
  finally show ?thesis by (simp add: hitem_below[OF m])
qed

text \<open>The probability generating function of a Poisson law.\<close>

lemma expectation_nat_pmf_suminf:
  fixes f :: "nat \<Rightarrow> real"
  assumes "summable (\<lambda>k. pmf p k * \<bar>f k\<bar>)"
  shows "measure_pmf.expectation p f = (\<Sum>k. pmf p k * f k)"
proof -
  have "Infinite_Set_Sum.abs_summable_on (\<lambda>k. pmf p k * f k) UNIV"
    unfolding abs_summable_on_nat_iff' using assms by (simp add: abs_mult)
  thus ?thesis unfolding pmf_expectation_eq_infsetsum by (rule infsetsum_nat')
qed

lemma poisson_pgf:
  fixes a q :: real
  assumes a: "0 < a" and q: "0 \<le> q"
  shows "measure_pmf.expectation (poisson_pmf a) (\<lambda>k. q^k) = exp (- (a * (1 - q)))"
proof -
  have s: "(\<lambda>k. (a * q)^k /\<^sub>R fact k) sums exp (a * q)" by (rule exp_converges)
  have t: "pmf (poisson_pmf a) k * q^k = exp (- a) * ((a * q)^k /\<^sub>R fact k)" for k
    using a by (simp add: power_mult_distrib field_simps)
  have sm: "(\<lambda>k. pmf (poisson_pmf a) k * q^k) sums (exp (- a) * exp (a * q))"
    unfolding t by (rule sums_mult[OF s])
  have "summable (\<lambda>k. pmf (poisson_pmf a) k * \<bar>q^k\<bar>)"
    using sums_summable[OF sm] q by simp
  hence "measure_pmf.expectation (poisson_pmf a) (\<lambda>k. q^k) = (\<Sum>k. pmf (poisson_pmf a) k * q^k)"
    by (rule expectation_nat_pmf_suminf)
  also have "\<dots> = exp (- a) * exp (a * q)" by (rule sums_unique[OF sm, symmetric])
  also have "\<dots> = exp (- (a * (1 - q)))"
    by (simp add: exp_add[symmetric] algebra_simps)
  finally show ?thesis .
qed

text \<open>The joint distribution function of the registers of the Poisson model.\<close>

lemma poi_regs_cdf:
  assumes m: "0 < m" and a: "0 < a"
  shows "measure_pmf.prob (poi_regs m a) {v. \<forall>j<m. v j \<le> l j}
       = exp (- (a / real m * (\<Sum>j<m. (1/2)^(l j))))"
proof -
  define s where "s = (\<Sum>j<m. (1/2 :: real)^(l j))"
  define q where "q = 1 - s / real m"
  have s0: "0 \<le> s" unfolding s_def by (intro sum_nonneg) simp
  have "s \<le> (\<Sum>j<m. 1)" unfolding s_def by (intro sum_mono) (simp add: power_le_one)
  hence s1: "s \<le> real m" by simp
  have q0: "0 \<le> q" unfolding q_def using s1 m by (simp add: field_simps)
  have "measure_pmf.prob (poi_regs m a) {v. \<forall>j<m. v j \<le> l j}
      = measure_pmf.expectation (poisson_pmf a) (\<lambda>k. q^k)"
    unfolding poi_regs_def prob_bind_pmf regs_cdf[OF m] q_def s_def by simp
  also have "\<dots> = exp (- (a * (1 - q)))" by (rule poisson_pgf[OF a q0])
  also have "a * (1 - q) = a / real m * s" by (simp add: q_def)
  finally show ?thesis by (simp only: s_def)
qed

text \<open>
  One register of the Poisson model with \<open>\<nu>\<close> items per register on
  average: the only register of the model with \<open>m = 1\<close>.
\<close>

definition preg_pmf :: "real \<Rightarrow> nat pmf" where
  "preg_pmf \<nu> = map_pmf (\<lambda>v. v 0) (poi_regs 1 \<nu>)"

lemma preg_cdf:
  assumes "0 < \<nu>"
  shows "measure_pmf.prob (preg_pmf \<nu>) {..l} = exp (- (\<nu> * (1/2)^l))"
proof -
  have "(\<lambda>v::nat \<Rightarrow> nat. v 0) -` {..l} = {v. \<forall>j<1. v j \<le> (\<lambda>_. l) j}" by auto
  hence "measure_pmf.prob (preg_pmf \<nu>) {..l}
      = measure_pmf.prob (poi_regs 1 \<nu>) {v. \<forall>j<1. v j \<le> (\<lambda>_. l) j}"
    by (simp add: preg_pmf_def)
  also have "\<dots> = exp (- (\<nu> / real 1 * (\<Sum>j<(1::nat). (1/2)^l)))"
    using poi_regs_cdf[of 1 \<nu> "\<lambda>_. l"] assms by simp
  finally show ?thesis by simp
qed

text \<open>
  The Poisson model with mean \<open>\<nu> m\<close> is the product of \<open>m\<close> copies of the
  law of one register.
\<close>

theorem poisson_registers_independent:
  assumes m: "0 < m" and \<nu>: "0 < \<nu>"
  shows "poi_regs m (\<nu> * real m) = prod_pmf {..<m} (\<lambda>_. preg_pmf \<nu>)"
proof (rule vector_pmf_eqI[where m = m])
  fix v :: "nat \<Rightarrow> nat" and j :: nat
  assume "v \<in> set_pmf (poi_regs m (\<nu> * real m))" "m \<le> j"
  thus "v j = undefined" by (auto simp: poi_regs_def dest: set_regs_pmf)
next
  fix v :: "nat \<Rightarrow> nat" and j :: nat
  assume "v \<in> set_pmf (prod_pmf {..<m} (\<lambda>_. preg_pmf \<nu>))" "m \<le> j"
  thus "v j = undefined"
    using set_Pi_pmf_subset[of "{..<m}" undefined "\<lambda>_. preg_pmf \<nu>"] by auto
next
  fix l :: "nat \<Rightarrow> nat"
  have am: "0 < \<nu> * real m" using m \<nu> by simp
  have "measure_pmf.prob (poi_regs m (\<nu> * real m)) {v. \<forall>j<m. v j \<le> l j}
      = exp (- (\<nu> * real m / real m * (\<Sum>j<m. (1/2)^(l j))))"
    by (rule poi_regs_cdf[OF m am])
  also have "\<dots> = exp (\<Sum>j<m. - (\<nu> * (1/2)^(l j)))"
    using m by (simp add: sum_distrib_left sum_negf)
  also have "\<dots> = (\<Prod>j<m. measure_pmf.prob (preg_pmf \<nu>) {..l j})"
    by (simp add: exp_sum preg_cdf[OF \<nu>])
  also have "\<dots> = measure_pmf.prob (prod_pmf {..<m} (\<lambda>_. preg_pmf \<nu>)) (Pi {..<m} (\<lambda>j. {..l j}))"
    by (rule measure_Pi_pmf_Pi[symmetric]) simp
  also have "Pi {..<m} (\<lambda>j. {..l j}) = {v. \<forall>j<m. v j \<le> l j}" by (auto simp: Pi_def)
  finally show "measure_pmf.prob (poi_regs m (\<nu> * real m)) {v. \<forall>j<m. v j \<le> l j}
      = measure_pmf.prob (prod_pmf {..<m} (\<lambda>_. preg_pmf \<nu>)) {v. \<forall>j<m. v j \<le> l j}" .
qed


subsection \<open>The model of the locale, and the transfer in the form used later\<close>

context hll
begin

lemma \<Omega>_items: "\<Omega> = items_pmf m n"
  by (simp add: \<Omega>_def item_pmf_def items_pmf_def hitem_def)

lemma regv_reg: "regv m n \<omega> = (\<lambda>j\<in>{..<m}. reg j \<omega>)"
  by (simp add: regv_def reg_def)

lemma prob_regs:
  "measure_pmf.prob \<Omega> {\<omega>. (\<lambda>j\<in>{..<m}. reg j \<omega>) \<in> A} = measure_pmf.prob (regs_pmf m n) A"
  by (simp add: regs_pmf_def \<Omega>_items regv_reg vimage_def)

lemma poi_regs_product: "poi_regs m (real n) = prod_pmf {..<m} (\<lambda>_. preg_pmf lam)"
proof -
  have "real n = lam * real m" using m_pos by (simp add: lam_def)
  thus ?thesis using poisson_registers_independent[OF m_pos lam_pos] by simp
qed

text \<open>
  Lemma 7 of the paper with the half-line window: a monotone event of
  the registers is at most twice as likely with exactly \<open>n\<close> items as for
  \<open>m\<close> independent registers of the Poisson model with \<open>\<lambda> = n / m\<close>.
\<close>

theorem transfer_increasing:
  assumes "up_closed m A"
  shows "measure_pmf.prob \<Omega> {\<omega>. (\<lambda>j\<in>{..<m}. reg j \<omega>) \<in> A}
       \<le> 2 * measure_pmf.prob (prod_pmf {..<m} (\<lambda>_. preg_pmf lam)) A"
  unfolding prob_regs poi_regs_product[symmetric] by (rule transfer_up[OF assms n_pos])

theorem transfer_decreasing:
  assumes "down_closed m A"
  shows "measure_pmf.prob \<Omega> {\<omega>. (\<lambda>j\<in>{..<m}. reg j \<omega>) \<in> A}
       \<le> 2 * measure_pmf.prob (prod_pmf {..<m} (\<lambda>_. preg_pmf lam)) A"
  unfolding prob_regs poi_regs_product[symmetric] by (rule transfer_down[OF assms n_pos])

end

end
