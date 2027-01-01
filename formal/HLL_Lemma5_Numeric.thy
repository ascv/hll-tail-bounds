section \<open>Lemma 5 on one period: the computation\<close>

text \<open>
  The dyadic sum \<open>F\<^sub>r\<close> is periodic in \<open>log\<^sub>2 \<lambda>\<close>, so it suffices to bound it
  for \<open>1 \<le> \<lambda> \<le> 2\<close>. On that interval \<open>F\<^sub>r(x)\<close> is, up to tails that are
  bounded in the theory \<open>HLL_Lemma5\<close>, the sum \<open>dyadic_main r x\<close> of twenty
  terms plus one monomial. This theory encloses that sum by interval
  arithmetic with a Taylor expansion of order three (the \<open>approximation\<close>
  method), on eight pieces of the interval.

  The sixty-four lemmas for the pieces are mechanical. The splitting depth
  of each piece was chosen by a numerical experiment; the method verifies
  every bound stated here, so nothing rests on that experiment.
\<close>

theory HLL_Lemma5_Numeric
  imports HLL_Dyadic
begin

text \<open>
  The terms of \<open>F\<^sub>r(x)\<close> with \<open>u = x 2\<^sup>-\<^sup>k\<close> for \<open>k = 0, \<dots>, 15\<close> and
  \<open>u = 2 x, 4 x, 8 x, 16 x\<close>.
\<close>

definition dyadic_main :: "nat \<Rightarrow> real \<Rightarrow> real" where
  "dyadic_main r x =
     dterm r x + dterm r (x / 2) + dterm r (x / 4) + dterm r (x / 8) +
     dterm r (x / 16) + dterm r (x / 32) + dterm r (x / 64) + dterm r (x / 128) +
     dterm r (x / 256) + dterm r (x / 512) + dterm r (x / 1024) + dterm r (x / 2048) +
     dterm r (x / 4096) + dterm r (x / 8192) + dterm r (x / 16384) +
     dterm r (x / 32768) + dterm r (2 * x) + dterm r (4 * x) + dterm r (8 * x) +
     dterm r (16 * x)"

lemma pieces8:
  fixes P :: "real \<Rightarrow> bool" and x :: real
  assumes "\<And>x. x \<in> {1..9/8} \<Longrightarrow> P x" "\<And>x. x \<in> {9/8..5/4} \<Longrightarrow> P x"
    "\<And>x. x \<in> {5/4..11/8} \<Longrightarrow> P x" "\<And>x. x \<in> {11/8..3/2} \<Longrightarrow> P x"
    "\<And>x. x \<in> {3/2..13/8} \<Longrightarrow> P x" "\<And>x. x \<in> {13/8..7/4} \<Longrightarrow> P x"
    "\<And>x. x \<in> {7/4..15/8} \<Longrightarrow> P x" "\<And>x. x \<in> {15/8..2} \<Longrightarrow> P x"
    and "1 \<le> x" "x \<le> 2"
  shows "P x"
proof -
  have "x \<in> {1..9/8} \<or> x \<in> {9/8..5/4} \<or> x \<in> {5/4..11/8} \<or> x \<in> {11/8..3/2}
      \<or> x \<in> {3/2..13/8} \<or> x \<in> {13/8..7/4} \<or> x \<in> {7/4..15/8} \<or> x \<in> {15/8..2}"
    using assms(9,10) by auto
  thus ?thesis using assms(1-8) by blast
qed


subsection \<open>The case \<open>r = 1\<close>\<close>

lemma main1_lo_0: "x \<in> {1..9/8} \<Longrightarrow> 1.442680760 \<le> dyadic_main 1 x + x / 32768"
  unfolding dyadic_main_def dterm_def power_one_right
  by (approximation 44 splitting: x=2 taylor: x=3)

lemma main1_lo_1: "x \<in> {9/8..5/4} \<Longrightarrow> 1.442680760 \<le> dyadic_main 1 x + x / 32768"
  unfolding dyadic_main_def dterm_def power_one_right
  by (approximation 44 splitting: x=3 taylor: x=3)

lemma main1_lo_2: "x \<in> {5/4..11/8} \<Longrightarrow> 1.442680760 \<le> dyadic_main 1 x + x / 32768"
  unfolding dyadic_main_def dterm_def power_one_right
  by (approximation 44 splitting: x=4 taylor: x=3)

lemma main1_lo_3: "x \<in> {11/8..3/2} \<Longrightarrow> 1.442680760 \<le> dyadic_main 1 x + x / 32768"
  unfolding dyadic_main_def dterm_def power_one_right
  by (approximation 44 splitting: x=2 taylor: x=3)

lemma main1_lo_4: "x \<in> {3/2..13/8} \<Longrightarrow> 1.442680760 \<le> dyadic_main 1 x + x / 32768"
  unfolding dyadic_main_def dterm_def power_one_right
  by (approximation 44 splitting: x=2 taylor: x=3)

lemma main1_lo_5: "x \<in> {13/8..7/4} \<Longrightarrow> 1.442680760 \<le> dyadic_main 1 x + x / 32768"
  unfolding dyadic_main_def dterm_def power_one_right
  by (approximation 44 splitting: x=1 taylor: x=3)

lemma main1_lo_6: "x \<in> {7/4..15/8} \<Longrightarrow> 1.442680760 \<le> dyadic_main 1 x + x / 32768"
  unfolding dyadic_main_def dterm_def power_one_right
  by (approximation 44 splitting: x=1 taylor: x=3)

lemma main1_lo_7: "x \<in> {15/8..2} \<Longrightarrow> 1.442680760 \<le> dyadic_main 1 x + x / 32768"
  unfolding dyadic_main_def dterm_def power_one_right
  by (approximation 44 splitting: x=1 taylor: x=3)

lemma main1_hi_0: "x \<in> {1..9/8} \<Longrightarrow> dyadic_main 1 x + x / 32768 \<le> 1.442709323"
  unfolding dyadic_main_def dterm_def power_one_right
  by (approximation 44 splitting: x=2 taylor: x=3)

lemma main1_hi_1: "x \<in> {9/8..5/4} \<Longrightarrow> dyadic_main 1 x + x / 32768 \<le> 1.442709323"
  unfolding dyadic_main_def dterm_def power_one_right
  by (approximation 44 splitting: x=2 taylor: x=3)

lemma main1_hi_2: "x \<in> {5/4..11/8} \<Longrightarrow> dyadic_main 1 x + x / 32768 \<le> 1.442709323"
  unfolding dyadic_main_def dterm_def power_one_right
  by (approximation 44 splitting: x=2 taylor: x=3)

lemma main1_hi_3: "x \<in> {11/8..3/2} \<Longrightarrow> dyadic_main 1 x + x / 32768 \<le> 1.442709323"
  unfolding dyadic_main_def dterm_def power_one_right
  by (approximation 44 splitting: x=1 taylor: x=3)

lemma main1_hi_4: "x \<in> {3/2..13/8} \<Longrightarrow> dyadic_main 1 x + x / 32768 \<le> 1.442709323"
  unfolding dyadic_main_def dterm_def power_one_right
  by (approximation 44 splitting: x=2 taylor: x=3)

lemma main1_hi_5: "x \<in> {13/8..7/4} \<Longrightarrow> dyadic_main 1 x + x / 32768 \<le> 1.442709323"
  unfolding dyadic_main_def dterm_def power_one_right
  by (approximation 44 splitting: x=2 taylor: x=3)

lemma main1_hi_6: "x \<in> {7/4..15/8} \<Longrightarrow> dyadic_main 1 x + x / 32768 \<le> 1.442709323"
  unfolding dyadic_main_def dterm_def power_one_right
  by (approximation 44 splitting: x=4 taylor: x=3)

lemma main1_hi_7: "x \<in> {15/8..2} \<Longrightarrow> dyadic_main 1 x + x / 32768 \<le> 1.442709323"
  unfolding dyadic_main_def dterm_def power_one_right
  by (approximation 44 splitting: x=2 taylor: x=3)

lemma main1_lower: "1 \<le> x \<Longrightarrow> x \<le> 2 \<Longrightarrow> 1.442680760 \<le> dyadic_main 1 x + x / 32768"
  by (rule pieces8[where P = "\<lambda>x. 1.442680760 \<le> dyadic_main 1 x + x / 32768",
        OF main1_lo_0 main1_lo_1 main1_lo_2 main1_lo_3 main1_lo_4 main1_lo_5 main1_lo_6 main1_lo_7])

lemma main1_upper: "1 \<le> x \<Longrightarrow> x \<le> 2 \<Longrightarrow> dyadic_main 1 x + x / 32768 \<le> 1.442709323"
  by (rule pieces8[where P = "\<lambda>x. dyadic_main 1 x + x / 32768 \<le> 1.442709323",
        OF main1_hi_0 main1_hi_1 main1_hi_2 main1_hi_3 main1_hi_4 main1_hi_5 main1_hi_6 main1_hi_7])


subsection \<open>The case \<open>r = 2\<close>\<close>

lemma main2_lo_0: "x \<in> {1..9/8} \<Longrightarrow> 1.44256491 \<le> dyadic_main 2 x + x^2 / 3221225472"
  unfolding dyadic_main_def dterm_def
  by (approximation 42 splitting: x=2 taylor: x=3)

lemma main2_lo_1: "x \<in> {9/8..5/4} \<Longrightarrow> 1.44256491 \<le> dyadic_main 2 x + x^2 / 3221225472"
  unfolding dyadic_main_def dterm_def
  by (approximation 42 splitting: x=2 taylor: x=3)

lemma main2_lo_2: "x \<in> {5/4..11/8} \<Longrightarrow> 1.44256491 \<le> dyadic_main 2 x + x^2 / 3221225472"
  unfolding dyadic_main_def dterm_def
  by (approximation 42 splitting: x=2 taylor: x=3)

lemma main2_lo_3: "x \<in> {11/8..3/2} \<Longrightarrow> 1.44256491 \<le> dyadic_main 2 x + x^2 / 3221225472"
  unfolding dyadic_main_def dterm_def
  by (approximation 42 splitting: x=4 taylor: x=3)

lemma main2_lo_4: "x \<in> {3/2..13/8} \<Longrightarrow> 1.44256491 \<le> dyadic_main 2 x + x^2 / 3221225472"
  unfolding dyadic_main_def dterm_def
  by (approximation 42 splitting: x=5 taylor: x=3)

lemma main2_lo_5: "x \<in> {13/8..7/4} \<Longrightarrow> 1.44256491 \<le> dyadic_main 2 x + x^2 / 3221225472"
  unfolding dyadic_main_def dterm_def
  by (approximation 42 splitting: x=2 taylor: x=3)

lemma main2_lo_6: "x \<in> {7/4..15/8} \<Longrightarrow> 1.44256491 \<le> dyadic_main 2 x + x^2 / 3221225472"
  unfolding dyadic_main_def dterm_def
  by (approximation 42 splitting: x=1 taylor: x=3)

lemma main2_lo_7: "x \<in> {15/8..2} \<Longrightarrow> 1.44256491 \<le> dyadic_main 2 x + x^2 / 3221225472"
  unfolding dyadic_main_def dterm_def
  by (approximation 42 splitting: x=1 taylor: x=3)

lemma main2_hi_0: "x \<in> {1..9/8} \<Longrightarrow> dyadic_main 2 x + x^2 / 3221225472 \<le> 1.44282517"
  unfolding dyadic_main_def dterm_def
  by (approximation 42 splitting: x=5 taylor: x=3)

lemma main2_hi_1: "x \<in> {9/8..5/4} \<Longrightarrow> dyadic_main 2 x + x^2 / 3221225472 \<le> 1.44282517"
  unfolding dyadic_main_def dterm_def
  by (approximation 42 splitting: x=3 taylor: x=3)

lemma main2_hi_2: "x \<in> {5/4..11/8} \<Longrightarrow> dyadic_main 2 x + x^2 / 3221225472 \<le> 1.44282517"
  unfolding dyadic_main_def dterm_def
  by (approximation 42 splitting: x=2 taylor: x=3)

lemma main2_hi_3: "x \<in> {11/8..3/2} \<Longrightarrow> dyadic_main 2 x + x^2 / 3221225472 \<le> 1.44282517"
  unfolding dyadic_main_def dterm_def
  by (approximation 42 splitting: x=1 taylor: x=3)

lemma main2_hi_4: "x \<in> {3/2..13/8} \<Longrightarrow> dyadic_main 2 x + x^2 / 3221225472 \<le> 1.44282517"
  unfolding dyadic_main_def dterm_def
  by (approximation 42 splitting: x=1 taylor: x=3)

lemma main2_hi_5: "x \<in> {13/8..7/4} \<Longrightarrow> dyadic_main 2 x + x^2 / 3221225472 \<le> 1.44282517"
  unfolding dyadic_main_def dterm_def
  by (approximation 42 splitting: x=1 taylor: x=3)

lemma main2_hi_6: "x \<in> {7/4..15/8} \<Longrightarrow> dyadic_main 2 x + x^2 / 3221225472 \<le> 1.44282517"
  unfolding dyadic_main_def dterm_def
  by (approximation 42 splitting: x=1 taylor: x=3)

lemma main2_hi_7: "x \<in> {15/8..2} \<Longrightarrow> dyadic_main 2 x + x^2 / 3221225472 \<le> 1.44282517"
  unfolding dyadic_main_def dterm_def
  by (approximation 42 splitting: x=2 taylor: x=3)

lemma main2_lower: "1 \<le> x \<Longrightarrow> x \<le> 2 \<Longrightarrow> 1.44256491 \<le> dyadic_main 2 x + x^2 / 3221225472"
  by (rule pieces8[where P = "\<lambda>x. 1.44256491 \<le> dyadic_main 2 x + x^2 / 3221225472",
        OF main2_lo_0 main2_lo_1 main2_lo_2 main2_lo_3 main2_lo_4 main2_lo_5 main2_lo_6 main2_lo_7])

lemma main2_upper: "1 \<le> x \<Longrightarrow> x \<le> 2 \<Longrightarrow> dyadic_main 2 x + x^2 / 3221225472 \<le> 1.44282517"
  by (rule pieces8[where P = "\<lambda>x. dyadic_main 2 x + x^2 / 3221225472 \<le> 1.44282517",
        OF main2_hi_0 main2_hi_1 main2_hi_2 main2_hi_3 main2_hi_4 main2_hi_5 main2_hi_6 main2_hi_7])


subsection \<open>The case \<open>r = 3\<close>\<close>

lemma main3_lo_0: "x \<in> {1..9/8} \<Longrightarrow> 2.8841812 \<le> dyadic_main 3 x + x^3 / 246290604621824"
  unfolding dyadic_main_def dterm_def
  by (approximation 38 splitting: x=2 taylor: x=3)

lemma main3_lo_1: "x \<in> {9/8..5/4} \<Longrightarrow> 2.8841812 \<le> dyadic_main 3 x + x^3 / 246290604621824"
  unfolding dyadic_main_def dterm_def
  by (approximation 38 splitting: x=2 taylor: x=3)

lemma main3_lo_2: "x \<in> {5/4..11/8} \<Longrightarrow> 2.8841812 \<le> dyadic_main 3 x + x^3 / 246290604621824"
  unfolding dyadic_main_def dterm_def
  by (approximation 38 splitting: x=1 taylor: x=3)

lemma main3_lo_3: "x \<in> {11/8..3/2} \<Longrightarrow> 2.8841812 \<le> dyadic_main 3 x + x^3 / 246290604621824"
  unfolding dyadic_main_def dterm_def
  by (approximation 38 splitting: x=2 taylor: x=3)

lemma main3_lo_4: "x \<in> {3/2..13/8} \<Longrightarrow> 2.8841812 \<le> dyadic_main 3 x + x^3 / 246290604621824"
  unfolding dyadic_main_def dterm_def
  by (approximation 38 splitting: x=2 taylor: x=3)

lemma main3_lo_5: "x \<in> {13/8..7/4} \<Longrightarrow> 2.8841812 \<le> dyadic_main 3 x + x^3 / 246290604621824"
  unfolding dyadic_main_def dterm_def
  by (approximation 38 splitting: x=4 taylor: x=3)

lemma main3_lo_6: "x \<in> {7/4..15/8} \<Longrightarrow> 2.8841812 \<le> dyadic_main 3 x + x^3 / 246290604621824"
  unfolding dyadic_main_def dterm_def
  by (approximation 38 splitting: x=4 taylor: x=3)

lemma main3_lo_7: "x \<in> {15/8..2} \<Longrightarrow> 2.8841812 \<le> dyadic_main 3 x + x^3 / 246290604621824"
  unfolding dyadic_main_def dterm_def
  by (approximation 38 splitting: x=2 taylor: x=3)

lemma main3_hi_0: "x \<in> {1..9/8} \<Longrightarrow> dyadic_main 3 x + x^3 / 246290604621824 \<le> 2.886599"
  unfolding dyadic_main_def dterm_def
  by (approximation 38 splitting: x=2 taylor: x=3)

lemma main3_hi_1: "x \<in> {9/8..5/4} \<Longrightarrow> dyadic_main 3 x + x^3 / 246290604621824 \<le> 2.886599"
  unfolding dyadic_main_def dterm_def
  by (approximation 38 splitting: x=4 taylor: x=3)

lemma main3_hi_2: "x \<in> {5/4..11/8} \<Longrightarrow> dyadic_main 3 x + x^3 / 246290604621824 \<le> 2.886599"
  unfolding dyadic_main_def dterm_def
  by (approximation 38 splitting: x=4 taylor: x=3)

lemma main3_hi_3: "x \<in> {11/8..3/2} \<Longrightarrow> dyadic_main 3 x + x^3 / 246290604621824 \<le> 2.886599"
  unfolding dyadic_main_def dterm_def
  by (approximation 38 splitting: x=2 taylor: x=3)

lemma main3_hi_4: "x \<in> {3/2..13/8} \<Longrightarrow> dyadic_main 3 x + x^3 / 246290604621824 \<le> 2.886599"
  unfolding dyadic_main_def dterm_def
  by (approximation 38 splitting: x=1 taylor: x=3)

lemma main3_hi_5: "x \<in> {13/8..7/4} \<Longrightarrow> dyadic_main 3 x + x^3 / 246290604621824 \<le> 2.886599"
  unfolding dyadic_main_def dterm_def
  by (approximation 38 splitting: x=1 taylor: x=3)

lemma main3_hi_6: "x \<in> {7/4..15/8} \<Longrightarrow> dyadic_main 3 x + x^3 / 246290604621824 \<le> 2.886599"
  unfolding dyadic_main_def dterm_def
  by (approximation 38 splitting: x=1 taylor: x=3)

lemma main3_hi_7: "x \<in> {15/8..2} \<Longrightarrow> dyadic_main 3 x + x^3 / 246290604621824 \<le> 2.886599"
  unfolding dyadic_main_def dterm_def
  by (approximation 38 splitting: x=1 taylor: x=3)

lemma main3_lower: "1 \<le> x \<Longrightarrow> x \<le> 2 \<Longrightarrow> 2.8841812 \<le> dyadic_main 3 x + x^3 / 246290604621824"
  by (rule pieces8[where P = "\<lambda>x. 2.8841812 \<le> dyadic_main 3 x + x^3 / 246290604621824",
        OF main3_lo_0 main3_lo_1 main3_lo_2 main3_lo_3 main3_lo_4 main3_lo_5 main3_lo_6 main3_lo_7])

lemma main3_upper: "1 \<le> x \<Longrightarrow> x \<le> 2 \<Longrightarrow> dyadic_main 3 x + x^3 / 246290604621824 \<le> 2.886599"
  by (rule pieces8[where P = "\<lambda>x. dyadic_main 3 x + x^3 / 246290604621824 \<le> 2.886599",
        OF main3_hi_0 main3_hi_1 main3_hi_2 main3_hi_3 main3_hi_4 main3_hi_5 main3_hi_6 main3_hi_7])


subsection \<open>The case \<open>r = 4\<close>\<close>

lemma main4_lo_0: "x \<in> {1..9/8} \<Longrightarrow> 8.644571 \<le> dyadic_main 4 x + x^4 / 17293822569102704640"
  unfolding dyadic_main_def dterm_def
  by (approximation 32 splitting: x=4 taylor: x=3)

lemma main4_lo_1: "x \<in> {9/8..5/4} \<Longrightarrow> 8.644571 \<le> dyadic_main 4 x + x^4 / 17293822569102704640"
  unfolding dyadic_main_def dterm_def
  by (approximation 32 splitting: x=2 taylor: x=3)

lemma main4_lo_2: "x \<in> {5/4..11/8} \<Longrightarrow> 8.644571 \<le> dyadic_main 4 x + x^4 / 17293822569102704640"
  unfolding dyadic_main_def dterm_def
  by (approximation 32 splitting: x=2 taylor: x=3)

lemma main4_lo_3: "x \<in> {11/8..3/2} \<Longrightarrow> 8.644571 \<le> dyadic_main 4 x + x^4 / 17293822569102704640"
  unfolding dyadic_main_def dterm_def
  by (approximation 32 splitting: x=1 taylor: x=3)

lemma main4_lo_4: "x \<in> {3/2..13/8} \<Longrightarrow> 8.644571 \<le> dyadic_main 4 x + x^4 / 17293822569102704640"
  unfolding dyadic_main_def dterm_def
  by (approximation 32 splitting: x=1 taylor: x=3)

lemma main4_lo_5: "x \<in> {13/8..7/4} \<Longrightarrow> 8.644571 \<le> dyadic_main 4 x + x^4 / 17293822569102704640"
  unfolding dyadic_main_def dterm_def
  by (approximation 32 splitting: x=1 taylor: x=3)

lemma main4_lo_6: "x \<in> {7/4..15/8} \<Longrightarrow> 8.644571 \<le> dyadic_main 4 x + x^4 / 17293822569102704640"
  unfolding dyadic_main_def dterm_def
  by (approximation 32 splitting: x=2 taylor: x=3)

lemma main4_lo_7: "x \<in> {15/8..2} \<Longrightarrow> 8.644571 \<le> dyadic_main 4 x + x^4 / 17293822569102704640"
  unfolding dyadic_main_def dterm_def
  by (approximation 32 splitting: x=3 taylor: x=3)

lemma main4_hi_0: "x \<in> {1..9/8} \<Longrightarrow> dyadic_main 4 x + x^4 / 17293822569102704640 \<le> 8.667769"
  unfolding dyadic_main_def dterm_def
  by (approximation 32 splitting: x=2 taylor: x=3)

lemma main4_hi_1: "x \<in> {9/8..5/4} \<Longrightarrow> dyadic_main 4 x + x^4 / 17293822569102704640 \<le> 8.667769"
  unfolding dyadic_main_def dterm_def
  by (approximation 32 splitting: x=2 taylor: x=3)

lemma main4_hi_2: "x \<in> {5/4..11/8} \<Longrightarrow> dyadic_main 4 x + x^4 / 17293822569102704640 \<le> 8.667769"
  unfolding dyadic_main_def dterm_def
  by (approximation 32 splitting: x=2 taylor: x=3)

lemma main4_hi_3: "x \<in> {11/8..3/2} \<Longrightarrow> dyadic_main 4 x + x^4 / 17293822569102704640 \<le> 8.667769"
  unfolding dyadic_main_def dterm_def
  by (approximation 32 splitting: x=3 taylor: x=3)

lemma main4_hi_4: "x \<in> {3/2..13/8} \<Longrightarrow> dyadic_main 4 x + x^4 / 17293822569102704640 \<le> 8.667769"
  unfolding dyadic_main_def dterm_def
  by (approximation 32 splitting: x=2 taylor: x=3)

lemma main4_hi_5: "x \<in> {13/8..7/4} \<Longrightarrow> dyadic_main 4 x + x^4 / 17293822569102704640 \<le> 8.667769"
  unfolding dyadic_main_def dterm_def
  by (approximation 32 splitting: x=1 taylor: x=3)

lemma main4_hi_6: "x \<in> {7/4..15/8} \<Longrightarrow> dyadic_main 4 x + x^4 / 17293822569102704640 \<le> 8.667769"
  unfolding dyadic_main_def dterm_def
  by (approximation 32 splitting: x=1 taylor: x=3)

lemma main4_hi_7: "x \<in> {15/8..2} \<Longrightarrow> dyadic_main 4 x + x^4 / 17293822569102704640 \<le> 8.667769"
  unfolding dyadic_main_def dterm_def
  by (approximation 32 splitting: x=1 taylor: x=3)

lemma main4_lower: "1 \<le> x \<Longrightarrow> x \<le> 2 \<Longrightarrow> 8.644571 \<le> dyadic_main 4 x + x^4 / 17293822569102704640"
  by (rule pieces8[where P = "\<lambda>x. 8.644571 \<le> dyadic_main 4 x + x^4 / 17293822569102704640",
        OF main4_lo_0 main4_lo_1 main4_lo_2 main4_lo_3 main4_lo_4 main4_lo_5 main4_lo_6 main4_lo_7])

lemma main4_upper: "1 \<le> x \<Longrightarrow> x \<le> 2 \<Longrightarrow> dyadic_main 4 x + x^4 / 17293822569102704640 \<le> 8.667769"
  by (rule pieces8[where P = "\<lambda>x. dyadic_main 4 x + x^4 / 17293822569102704640 \<le> 8.667769",
        OF main4_hi_0 main4_hi_1 main4_hi_2 main4_hi_3 main4_hi_4 main4_hi_5 main4_hi_6 main4_hi_7])

end
