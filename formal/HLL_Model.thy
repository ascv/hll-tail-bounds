section \<open>The HyperLogLog sketch under an ideal hash function\<close>

text \<open>
  This theory defines the model of Section 2.1 of the paper and proves the
  facts about the registers that the tail bounds need: they are negatively
  associated (Lemma 1), each has the distribution function of Lemma 2, and
  the rescaled weight of a register is dominated by an exponential
  variable (Lemma 3).
\<close>

theory HLL_Model
  imports
    HLL_Analytic
    Negative_Association.Negative_Association_Definition
begin

subsection \<open>Ranks\<close>

text \<open>
  The rank of an item is the position of the first one-bit in an infinite
  sequence of fair bits: it equals \<open>k\<close> with probability \<open>2\<^sup>-\<^sup>k\<close> for
  \<open>k = 1, 2, \<dots>\<close>.
\<close>

definition rank_pmf :: "nat pmf" where
  "rank_pmf = map_pmf Suc (geometric_pmf (1/2))"

lemma pmf_rank: "pmf rank_pmf k = (if k = 0 then 0 else (1/2)^k)"
proof (cases k)
  case 0
  have "pmf rank_pmf 0 = measure_pmf.prob (geometric_pmf (1/2)) (Suc -` {0})"
    unfolding rank_pmf_def by (rule pmf_map)
  moreover have "Suc -` {0} = {}" by auto
  ultimately show ?thesis using 0 by simp
next
  case (Suc k')
  have "pmf rank_pmf (Suc k') = pmf (geometric_pmf (1/2)) k'"
    unfolding rank_pmf_def by (rule pmf_map_inj') (simp add: inj_Suc)
  thus ?thesis using Suc by simp
qed

lemma rank_tail: "measure_pmf.prob rank_pmf {r. k < r} = (1/2)^k"
proof -
  let ?G = "geometric_pmf (1/2)"
  have "measure_pmf.prob rank_pmf {r. k < r} = measure_pmf.prob ?G (Suc -` {r. k < r})"
    unfolding rank_pmf_def by simp
  also have "Suc -` {r. k < r} = UNIV - {..<k}" by auto
  also have "measure_pmf.prob ?G (UNIV - {..<k}) = 1 - measure_pmf.prob ?G {..<k}"
    by (subst measure_pmf.prob_compl[symmetric]) auto
  also have "measure_pmf.prob ?G {..<k} = (\<Sum>i<k. pmf ?G i)"
    by (rule measure_measure_pmf_finite) simp
  also have "\<dots> = (\<Sum>i<k. (1/2)^i) * (1/2 :: real)"
    by (simp add: sum_distrib_right)
  also have "(\<Sum>i<k. (1/2)^i) = (1 - (1/2)^k) / (1 - 1/2 :: real)"
    by (subst sum_gp_strict) simp
  finally show ?thesis by (simp add: field_simps)
qed


subsection \<open>The model\<close>

text \<open>
  There are \<open>n\<close> distinct items and \<open>m\<close> registers. Item \<open>i\<close> is assigned a
  register, uniform on \<open>{0, \<dots>, m - 1}\<close>, and a rank; all of these are
  independent. An outcome \<open>\<omega>\<close> gives for each item the pair of its register
  and its rank.
\<close>

locale hll =
  fixes n m :: nat
  assumes n_pos: "0 < n" and m_pos: "0 < m"
begin

definition item_pmf :: "(nat \<times> nat) pmf" where
  "item_pmf = pair_pmf (pmf_of_set {..<m}) rank_pmf"

definition \<Omega> :: "(nat \<Rightarrow> nat \<times> nat) pmf" where
  "\<Omega> = prod_pmf {..<n} (\<lambda>_. item_pmf)"

text \<open>Register \<open>j\<close> holds the largest rank among its items, and \<open>0\<close> if it has none.\<close>

definition reg :: "nat \<Rightarrow> (nat \<Rightarrow> nat \<times> nat) \<Rightarrow> nat" where
  "reg j \<omega> = Max (insert 0 {snd (\<omega> i) |i. i < n \<and> fst (\<omega> i) = j})"

text \<open>The load, and the rescaled weight \<open>Y\<^sub>j = \<lambda> 2\<^sup>-\<^sup>M\<^sup>j\<close> of a register.\<close>

definition lam :: real where "lam = real n / real m"

definition Y :: "nat \<Rightarrow> (nat \<Rightarrow> nat \<times> nat) \<Rightarrow> real" where
  "Y j \<omega> = lam * (1/2)^(reg j \<omega>)"

lemma lam_pos: "0 < lam"
  using n_pos m_pos by (simp add: lam_def)

lemma reg_le_iff: "reg j \<omega> \<le> k \<longleftrightarrow> (\<forall>i<n. fst (\<omega> i) = j \<longrightarrow> snd (\<omega> i) \<le> k)"
proof -
  have "finite {snd (\<omega> i) |i. i < n \<and> fst (\<omega> i) = j}" by simp
  thus ?thesis unfolding reg_def by (subst Max_le_iff) auto
qed


subsection \<open>Lemma 2: the distribution of one register\<close>

lemma item_prob:
  assumes "j < m"
  shows "measure_pmf.prob item_pmf {v. fst v = j \<and> k < snd v} = (1/2)^k / real m"
proof -
  have "{v :: nat \<times> nat. fst v = j \<and> k < snd v} = {j} \<times> {r. k < r}" by auto
  hence "measure_pmf.prob item_pmf {v. fst v = j \<and> k < snd v}
       = measure_pmf.prob (pmf_of_set {..<m}) {j} * measure_pmf.prob rank_pmf {r. k < r}"
    unfolding item_pmf_def by (simp add: measure_pair_pmf)
  also have "measure_pmf.prob (pmf_of_set {..<m}) {j} = 1 / real m"
  proof -
    have "{..<m} \<noteq> {}" using m_pos by auto
    thus ?thesis using assms by (simp add: measure_pmf_single pmf_of_set)
  qed
  finally show ?thesis by (simp add: rank_tail)
qed

lemma prob_reg_le:
  assumes "j < m"
  shows "measure_pmf.prob \<Omega> {\<omega>. reg j \<omega> \<le> k} = (1 - (1/2)^k / real m)^n"
proof -
  let ?B = "{v :: nat \<times> nat. \<not> (fst v = j \<and> k < snd v)}"
  have "{\<omega>. reg j \<omega> \<le> k} = Pi {..<n} (\<lambda>_. ?B)"
    by (auto simp: reg_le_iff Pi_def not_less)
  hence "measure_pmf.prob \<Omega> {\<omega>. reg j \<omega> \<le> k} = (\<Prod>i<n. measure_pmf.prob item_pmf ?B)"
    unfolding \<Omega>_def by (simp add: measure_Pi_pmf_Pi)
  also have "measure_pmf.prob item_pmf ?B = 1 - measure_pmf.prob item_pmf {v. fst v = j \<and> k < snd v}"
  proof -
    have B_eq: "?B = space (measure_pmf item_pmf) - {v. fst v = j \<and> k < snd v}" by auto
    show ?thesis unfolding B_eq by (rule measure_pmf.prob_compl) simp
  qed
  finally show ?thesis by (simp add: item_prob[OF assms])
qed

text \<open>The registers are identically distributed.\<close>

lemma nat_pmf_eqI:
  fixes p q :: "nat pmf"
  assumes "\<And>k. measure_pmf.prob p {..k} = measure_pmf.prob q {..k}"
  shows "p = q"
proof (rule pmf_eqI)
  fix k
  have *: "pmf r k = measure_pmf.prob r {..k} - measure_pmf.prob r {..<k}" for r :: "nat pmf"
  proof -
    have "measure_pmf.prob r ({..k} - {..<k}) = measure_pmf.prob r {..k} - measure_pmf.prob r {..<k}"
      by (rule measure_pmf.finite_measure_Diff) auto
    moreover have "{..k} - {..<k} = {k}" by auto
    ultimately show ?thesis by (simp add: measure_pmf_single)
  qed
  have **: "measure_pmf.prob p {..<k} = measure_pmf.prob q {..<k}"
  proof (cases k)
    case 0
    thus ?thesis by simp
  next
    case (Suc k')
    hence "{..<k} = {..k'}" by auto
    thus ?thesis using assms by simp
  qed
  show "pmf p k = pmf q k" using assms ** by (simp add: *)
qed

lemma reg_distr:
  assumes "j < m"
  shows "map_pmf (reg j) \<Omega> = map_pmf (reg 0) \<Omega>"
proof (rule nat_pmf_eqI)
  fix k
  have "measure_pmf.prob (map_pmf (reg i) \<Omega>) {..k} = measure_pmf.prob \<Omega> {\<omega>. reg i \<omega> \<le> k}" for i
    by (simp add: vimage_def)
  thus "measure_pmf.prob (map_pmf (reg j) \<Omega>) {..k} = measure_pmf.prob (map_pmf (reg 0) \<Omega>) {..k}"
    using prob_reg_le[OF assms] prob_reg_le[OF m_pos] by simp
qed

lemma expectation_reg_eq:
  assumes "j < m"
  shows "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. g (reg j \<omega>)) = measure_pmf.expectation \<Omega> (\<lambda>\<omega>. g (reg 0 \<omega>) :: real)"
proof -
  have "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. g (reg j \<omega>)) = measure_pmf.expectation (map_pmf (reg j) \<Omega>) g"
    by simp
  also have "\<dots> = measure_pmf.expectation (map_pmf (reg 0) \<Omega>) g"
    by (simp only: reg_distr[OF assms])
  also have "\<dots> = measure_pmf.expectation \<Omega> (\<lambda>\<omega>. g (reg 0 \<omega>))"
    by simp
  finally show ?thesis .
qed


subsection \<open>Lemma 3: exponential domination\<close>

lemma Y_pos: "0 < Y j \<omega>"
  unfolding Y_def using lam_pos by simp

lemma Y_le: "Y j \<omega> \<le> lam"
proof -
  have "(1/2 :: real)^(reg j \<omega>) \<le> 1" by (simp add: power_le_one)
  thus ?thesis unfolding Y_def using lam_pos by (simp add: mult_le_cancel_left1)
qed

lemma Y_exp_dominated:
  assumes "j < m"
  shows "exp_dominated \<Omega> (Y j)"
  unfolding exp_dominated_def
proof (intro allI impI)
  fix u :: real
  assume u: "0 \<le> u"
  show "measure_pmf.prob \<Omega> {\<omega>. u \<le> Y j \<omega>} \<le> exp (- u)"
  proof (cases "u \<le> lam")
    case False
    hence "{\<omega>. u \<le> Y j \<omega>} = {}" using Y_le[of j] by (auto simp: not_le intro: le_less_trans)
    thus ?thesis by simp
  next
    case True
    show ?thesis
    proof (cases "u = 0")
      case True
      thus ?thesis by simp
    next
      case False
      hence u_pos: "0 < u" using u by simp
      define k where "k = nat \<lfloor>log 2 (lam / u)\<rfloor>"
      have ratio: "1 \<le> lam / u" using True u_pos by simp
      hence log_nonneg: "0 \<le> log 2 (lam / u)" by simp
      have k_le: "real k \<le> log 2 (lam / u)"
        unfolding k_def using log_nonneg by (simp add: of_nat_nat)
      have pow_k: "(2::real)^k \<le> lam / u"
      proof -
        have "(2::real) powr real k \<le> 2 powr log 2 (lam / u)"
          using k_le by (simp add: powr_mono)
        also have "\<dots> = lam / u" using ratio by simp
        finally show ?thesis by (simp add: powr_realpow)
      qed
      have sub: "{\<omega>. u \<le> Y j \<omega>} \<subseteq> {\<omega>. reg j \<omega> \<le> k}"
      proof
        fix \<omega> assume "\<omega> \<in> {\<omega>. u \<le> Y j \<omega>}"
        hence "u \<le> lam * (1/2)^(reg j \<omega>)" by (simp add: Y_def)
        hence "u * 2^(reg j \<omega>) \<le> lam"
          by (simp add: power_one_over field_simps)
        hence "(2::real)^(reg j \<omega>) \<le> lam / u"
          using u_pos by (simp add: field_simps)
        hence "log 2 ((2::real)^(reg j \<omega>)) \<le> log 2 (lam / u)"
          using ratio by (subst log_le_cancel_iff) auto
        hence "real (reg j \<omega>) \<le> log 2 (lam / u)"
          by (simp add: log_nat_power)
        hence "int (reg j \<omega>) \<le> \<lfloor>log 2 (lam / u)\<rfloor>"
          by (simp add: le_floor_iff)
        thus "\<omega> \<in> {\<omega>. reg j \<omega> \<le> k}"
          unfolding k_def by simp
      qed
      define x where "x = (1/2)^k / real m"
      have x0: "0 \<le> x" unfolding x_def by simp
      have x1: "x \<le> 1"
      proof -
        have "(1/2 :: real)^k \<le> 1" by (simp add: power_le_one)
        moreover have "1 \<le> real m" using m_pos by simp
        ultimately have "(1/2)^k / real m \<le> 1 / 1"
          by (intro frac_le) auto
        thus ?thesis by (simp add: x_def)
      qed
      have "measure_pmf.prob \<Omega> {\<omega>. u \<le> Y j \<omega>} \<le> measure_pmf.prob \<Omega> {\<omega>. reg j \<omega> \<le> k}"
        by (intro measure_pmf.finite_measure_mono sub) simp
      also have "\<dots> = (1 - x)^n"
        unfolding x_def by (rule prob_reg_le[OF assms])
      also have "\<dots> \<le> (exp (- x))^n"
        using x1 exp_ge_add_one_self[of "- x"] by (intro power_mono) auto
      also have "\<dots> = exp (- (real n * x))"
        by (simp add: exp_of_nat_mult[symmetric])
      also have "\<dots> \<le> exp (- u)"
      proof -
        have "u * 2^k \<le> lam" using pow_k u_pos by (simp add: field_simps)
        hence "u \<le> lam * (1/2)^k"
          by (simp add: power_one_over field_simps)
        also have "\<dots> = real n * x"
          by (simp add: x_def lam_def)
        finally show ?thesis by simp
      qed
      finally show ?thesis .
    qed
  qed
qed


subsection \<open>Lemma 1: the registers are negatively associated\<close>

text \<open>
  \<open>W (i, j)\<close> is the rank of item \<open>i\<close> if the item falls into register \<open>j\<close>,
  and \<open>0\<close> otherwise, so that register \<open>j\<close> is the maximum of \<open>W (i, j)\<close> over
  the items \<open>i\<close>.
\<close>

definition W :: "nat \<times> nat \<Rightarrow> (nat \<Rightarrow> nat \<times> nat) \<Rightarrow> nat" where
  "W k \<omega> = (if fst (\<omega> (fst k)) = snd k then snd (\<omega> (fst k)) else 0)"

lemma reg_eq_Max: "reg j \<omega> = Max ((\<lambda>i. W (i, j) \<omega>) ` {..<n})"
proof -
  have ne: "(\<lambda>i. W (i, j) \<omega>) ` {..<n} \<noteq> {}" using n_pos by auto
  define A where "A = Max ((\<lambda>i. W (i, j) \<omega>) ` {..<n})"
  have h: "A \<le> k \<longleftrightarrow> reg j \<omega> \<le> k" for k
    unfolding A_def using ne by (subst Max_le_iff) (auto simp: reg_le_iff W_def)
  have "A \<le> reg j \<omega>" using h[of "reg j \<omega>"] by simp
  moreover have "reg j \<omega> \<le> A" using h[of A] by simp
  ultimately show ?thesis unfolding A_def by simp
qed

text \<open>
  For a single item the vector \<open>(W (i, j))\<^sub>j\<close> has at most one nonzero entry.
  Hence of two nondecreasing functions of disjoint sets of its entries, at
  least one takes its smallest value, and their covariance is nonpositive.
\<close>

lemma item_neg_assoc:
  "measure_pmf.neg_assoc \<Omega> W ({i} \<times> {..<m})"
proof (rule measure_pmf.neg_assocI2)
  fix f g :: "(nat \<times> nat \<Rightarrow> nat) \<Rightarrow> real" and J
  assume J: "J \<subseteq> {i} \<times> {..<m}"
    and df: "depends_on f J" and dg: "depends_on g ({i} \<times> {..<m} - J)"
    and mf: "mono f" and mg: "mono g"
    and bf: "bounded (range f)" and bg: "bounded (range g)"
  define f0 where "f0 = f (\<lambda>_. 0)"
  define g0 where "g0 = g (\<lambda>_. 0)"
  let ?F = "\<lambda>\<omega>. f (\<lambda>k. W k \<omega>)" and ?G = "\<lambda>\<omega>. g (\<lambda>k. W k \<omega>)"
  have F_ge: "f0 \<le> ?F \<omega>" for \<omega>
    unfolding f0_def by (rule monoD[OF mf]) (simp add: le_fun_def)
  have G_ge: "g0 \<le> ?G \<omega>" for \<omega>
    unfolding g0_def by (rule monoD[OF mg]) (simp add: le_fun_def)
  have zero: "?F \<omega> = f0 \<or> ?G \<omega> = g0" for \<omega>
  proof (cases "(i, fst (\<omega> i)) \<in> J")
    case True
    have "restrict (\<lambda>k. W k \<omega>) ({i} \<times> {..<m} - J) = restrict (\<lambda>_. 0) ({i} \<times> {..<m} - J)"
    proof (rule restrict_ext)
      fix k assume k: "k \<in> {i} \<times> {..<m} - J"
      hence "fst k = i" by auto
      with k True show "W k \<omega> = 0" unfolding W_def by (cases k) auto
    qed
    hence "?G \<omega> = g0" unfolding g0_def by (rule depends_onD2[OF dg])
    thus ?thesis ..
  next
    case False
    have "restrict (\<lambda>k. W k \<omega>) J = restrict (\<lambda>_. 0) J"
    proof (rule restrict_ext)
      fix k assume k: "k \<in> J"
      hence "fst k = i" using J by auto
      with k False show "W k \<omega> = 0" unfolding W_def by (cases k) auto
    qed
    hence "?F \<omega> = f0" unfolding f0_def by (rule depends_onD2[OF df])
    thus ?thesis ..
  qed
  have prod_eq: "?F \<omega> * ?G \<omega> = f0 * ?G \<omega> + g0 * ?F \<omega> - f0 * g0" for \<omega>
    using zero[of \<omega>] by (auto simp: algebra_simps)
  have int_F: "integrable (measure_pmf \<Omega>) ?F"
    by (rule integrable_bounded_pmf, rule bounded_range_imp[OF bf])
  have int_G: "integrable (measure_pmf \<Omega>) ?G"
    by (rule integrable_bounded_pmf, rule bounded_range_imp[OF bg])
  have EF: "f0 \<le> measure_pmf.expectation \<Omega> ?F"
  proof -
    have "measure_pmf.expectation \<Omega> (\<lambda>_. f0) \<le> measure_pmf.expectation \<Omega> ?F"
      by (intro integral_mono int_F F_ge) simp
    thus ?thesis by simp
  qed
  have EG: "g0 \<le> measure_pmf.expectation \<Omega> ?G"
  proof -
    have "measure_pmf.expectation \<Omega> (\<lambda>_. g0) \<le> measure_pmf.expectation \<Omega> ?G"
      by (intro integral_mono int_G G_ge) simp
    thus ?thesis by simp
  qed
  have "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. ?F \<omega> * ?G \<omega>)
      = f0 * measure_pmf.expectation \<Omega> ?G + g0 * measure_pmf.expectation \<Omega> ?F - f0 * g0"
    by (simp add: prod_eq int_F int_G)
  moreover have "0 \<le> (measure_pmf.expectation \<Omega> ?F - f0) * (measure_pmf.expectation \<Omega> ?G - g0)"
    using EF EG by (intro mult_nonneg_nonneg) auto
  ultimately show "measure_pmf.expectation \<Omega> (\<lambda>\<omega>. ?F \<omega> * ?G \<omega>)
      \<le> measure_pmf.expectation \<Omega> ?F * measure_pmf.expectation \<Omega> ?G"
    by (simp add: algebra_simps)
qed simp

text \<open>The vectors of different items are independent.\<close>

lemma items_indep:
  "prob_space.indep_vars (measure_pmf \<Omega>) (\<lambda>i. PiM ({i} \<times> {..<m}) (\<lambda>_. borel))
     (\<lambda>i \<omega>. \<lambda>k\<in>{i} \<times> {..<m}. W k \<omega>) {..<n}"
proof -
  define V where "V i v = (\<lambda>k\<in>{i} \<times> {..<m}. if fst v = snd k then snd v else (0::nat))"
    for i :: nat and v :: "nat \<times> nat"
  have "prob_space.indep_vars (measure_pmf \<Omega>) (\<lambda>_. count_space UNIV) (\<lambda>i \<omega>. \<omega> i) {..<n}"
    unfolding \<Omega>_def by (rule indep_vars_Pi_pmf) simp
  hence "prob_space.indep_vars (measure_pmf \<Omega>) (\<lambda>i. PiM ({i} \<times> {..<m}) (\<lambda>_. borel))
           (\<lambda>i. V i \<circ> (\<lambda>\<omega>. \<omega> i)) {..<n}"
    by (rule prob_space.indep_vars_compose[OF prob_space_measure_pmf]) (auto simp: V_def space_PiM)
  moreover have "V i \<circ> (\<lambda>\<omega>. \<omega> i) = (\<lambda>\<omega>. \<lambda>k\<in>{i} \<times> {..<m}. W k \<omega>)" for i
    by (auto simp: V_def W_def fun_eq_iff restrict_def)
  ultimately show ?thesis by simp
qed

lemma W_neg_assoc: "measure_pmf.neg_assoc \<Omega> W ({..<n} \<times> {..<m})"
proof (rule measure_pmf.neg_assoc_union[where p = "\<lambda>i. {i} \<times> {..<m}" and J = "{..<n}"])
  show "disjoint_family_on (\<lambda>i. {i} \<times> {..<m}) {..<n}"
    by (auto simp: disjoint_family_on_def)
qed (auto intro: items_indep item_neg_assoc)

theorem reg_neg_assoc: "measure_pmf.neg_assoc \<Omega> reg {..<m}"
proof -
  define f where "f j x = Max ((\<lambda>i. x (i, j)) ` {..<n})" for j :: nat and x :: "nat \<times> nat \<Rightarrow> nat"
  have "measure_pmf.neg_assoc \<Omega> (\<lambda>j \<omega>. f j (\<lambda>k. W k \<omega>)) {..<m}"
  proof (rule measure_pmf.neg_assoc_compose[OF _ W_neg_assoc,
          where deps = "\<lambda>j. {..<n} \<times> {j}" and \<eta> = Fwd])
    fix j assume "j \<in> {..<m}"
    show "monotone (\<le>) (\<le>\<ge>\<^bsub>Fwd\<^esub>) (f j)"
      unfolding dir_le
    proof (rule monotoneI)
      fix x y :: "nat \<times> nat \<Rightarrow> nat" assume "x \<le> y"
      hence le: "x (i, j) \<le> y (i, j)" for i by (simp add: le_fun_def)
      show "f j x \<le> f j y"
        unfolding f_def
      proof (rule Max.boundedI)
        show "finite ((\<lambda>i. x (i, j)) ` {..<n})" by simp
        show "(\<lambda>i. x (i, j)) ` {..<n} \<noteq> {}" using n_pos by auto
        fix a assume "a \<in> (\<lambda>i. x (i, j)) ` {..<n}"
        then obtain i where i: "i < n" "a = x (i, j)" by auto
        have "y (i, j) \<le> Max ((\<lambda>i. y (i, j)) ` {..<n})"
          using i(1) by (intro Max_ge) auto
        thus "a \<le> Max ((\<lambda>i. y (i, j)) ` {..<n})"
          using le[of i] i(2) by simp
      qed
    qed
    show "depends_on (f j) ({..<n} \<times> {j})"
      unfolding depends_on_def
    proof (intro allI impI)
      fix x y :: "nat \<times> nat \<Rightarrow> nat"
      assume r: "restrict x ({..<n} \<times> {j}) = restrict y ({..<n} \<times> {j})"
      have "x (i, j) = y (i, j)" if "i < n" for i
        using fun_cong[OF r, of "(i, j)"] that by simp
      thus "f j x = f j y"
        unfolding f_def by (intro arg_cong[where f = Max] image_cong) auto
    qed
    show "f j \<in> borel_measurable (Pi\<^sub>M ({..<n} \<times> {j}) (\<lambda>_. borel))"
      unfolding f_def by (intro borel_measurable_Max) (auto intro: measurable_component_singleton)
  qed auto
  moreover have "(\<lambda>j \<omega>. f j (\<lambda>k. W k \<omega>)) = reg"
    by (intro ext) (simp add: f_def reg_eq_Max)
  ultimately show ?thesis by simp
qed

end

end
