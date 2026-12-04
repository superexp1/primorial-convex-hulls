import Mathlib

/-!
# Arithmetic-Derivative Primorial Lower Convex Hull

Using separated convexity on `[0, 1)` for `g(t) = -log (1 - t) - t`, this module proves that
primorials are the exact lower convex-hull vertices of `(n'/n, φ(n)/n)`:
```
  1 + P'/P ≤ n'/n + (φ(n)/n) / (φ(P)/P)
```
with concrete sharp facets `n ≤ n' + φ(n)`, `3n ≤ 2n' + 4φ(n)`, and `11n ≤ 6n' + 18φ(n)`.
-/

namespace PrimorialConvexHulls

/-! ### Part 1: Separated Convexity on `[0, 1)` for `g(t) = -log (1 - t) - t` -/

private noncomputable def negLogSub (t : ℝ) : ℝ := -Real.log (1 - t) - t

private lemma negLogSub_zero : negLogSub 0 = 0 := by simp [negLogSub]

private lemma hasDerivAt_negLogSub {t : ℝ} (ht : t < 1) :
    HasDerivAt negLogSub (t / (1 - t)) t := by
  have h1 : 1 - t ≠ 0 := by linarith
  have hsub := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
  have hfull := ((hsub.log h1).neg).sub (hasDerivAt_id t)
  have heq : -((0 - 1) / (1 - t)) - 1 = t / (1 - t) := by
    field_simp
    ring
  change HasDerivAt negLogSub (-((0 - 1) / (1 - t)) - 1) t at hfull
  rw [heq] at hfull
  exact hfull

private lemma slope_negLogSub_mono {a b : ℝ} (hab : a ≤ b) (hb : b < 1) :
    a / (1 - a) ≤ b / (1 - b) := by
  have ha1 : 0 < 1 - a := by linarith
  have hb1 : 0 < 1 - b := by linarith
  rw [div_le_div_iff₀ ha1 hb1]
  nlinarith

private lemma negLogSub_nonneg {t : ℝ} (ht1 : t < 1) : 0 ≤ negLogSub t := by
  have hpos : 0 < 1 - t := by linarith
  have hlog : Real.log (1 - t) ≤ (1 - t) - 1 := Real.log_le_sub_one_of_pos hpos
  unfold negLogSub
  linarith

private lemma negLogSub_mono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b < 1) :
    negLogSub a ≤ negLogSub b := by
  have hmono : MonotoneOn negLogSub (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro x hx
      exact (hasDerivAt_negLogSub (Set.mem_Ico.mp hx).2).continuousAt.continuousWithinAt
    · intro x hx
      exact (hasDerivAt_negLogSub (Set.mem_Ico.mp (interior_subset hx)).2).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := Set.mem_Ico.mp (interior_subset hx)
      rw [(hasDerivAt_negLogSub hx'.2).deriv]
      exact div_nonneg hx'.1 (by linarith [hx'.2])
  exact hmono ⟨ha0, lt_of_le_of_lt hab hb1⟩ ⟨le_trans ha0 hab, hb1⟩ hab

private lemma negLogSub_inc_mono {a b d : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hd : 0 ≤ d) (hbd : b + d < 1) :
    negLogSub (a + d) - negLogSub a ≤ negLogSub (b + d) - negLogSub b := by
  let f : ℝ → ℝ := (negLogSub ∘ fun y => y + d) - negLogSub
  have hderiv : ∀ x : ℝ, x + d < 1 →
      HasDerivAt f ((x + d) / (1 - (x + d)) - x / (1 - x)) x := by
    intro x hxd
    have hd1 : HasDerivAt (negLogSub ∘ fun y => y + d) ((x + d) / (1 - (x + d)) * 1) x :=
      (hasDerivAt_negLogSub hxd).comp x ((hasDerivAt_id x).add_const d)
    rw [mul_one] at hd1
    exact hd1.sub (hasDerivAt_negLogSub (by linarith))
  have hf_mono : MonotoneOn f (Set.Iio (1 - d)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iio (1 - d))
    · intro x hx
      have hxd : x + d < 1 := by linarith [Set.mem_Iio.mp hx]
      exact (hderiv x hxd).continuousAt.continuousWithinAt
    · intro x hx
      have hxd : x + d < 1 := by linarith [Set.mem_Iio.mp (interior_subset hx)]
      exact (hderiv x hxd).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxd : x + d < 1 := by linarith [Set.mem_Iio.mp (interior_subset hx)]
      rw [(hderiv x hxd).deriv]
      linarith [slope_negLogSub_mono (show x ≤ x + d by linarith) hxd]
  have _ := ha0
  exact hf_mono (Set.mem_Iio.mpr (by linarith)) (Set.mem_Iio.mpr (by linarith)) hab

private lemma negLogSub_superadd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1) :
    negLogSub a + negLogSub b ≤ negLogSub (a + b) := by
  have h := negLogSub_inc_mono le_rfl ha hb hab
  rw [zero_add, negLogSub_zero, sub_zero] at h
  linarith

private lemma negLogSub_peel {a b m : ℝ} (ha : a ≤ m) (hb : b ≤ m) (hsum : m ≤ a + b) (hm1 : m < 1) :
    negLogSub a + negLogSub b ≤ negLogSub m + negLogSub (a + b - m) := by
  have h := negLogSub_inc_mono (show 0 ≤ a + b - m by linarith) (show a + b - m ≤ a by linarith)
    (show 0 ≤ m - a by linarith) (by linarith)
  have h1 : a + b - m + (m - a) = b := by ring
  have h2 : a + (m - a) = m := by ring
  rw [h1, h2] at h
  linarith

private lemma negLogSub_le_tangent_left {a b m : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbm : b ≤ m) (hm1 : m < 1) :
    negLogSub b - negLogSub a ≤ (m / (1 - m)) * (b - a) := by
  let c := m / (1 - m)
  let h : ℝ → ℝ := (fun y => c * y) - negLogSub
  have hderiv : ∀ x : ℝ, x < 1 → HasDerivAt h (c - x / (1 - x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => c * y) (c * 1) x := (hasDerivAt_id x).const_mul c
    rw [mul_one] at h1
    exact h1.sub (hasDerivAt_negLogSub hx)
  have hmono : MonotoneOn h (Set.Iic m) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic m)
    · intro x hx
      exact (hderiv x (lt_of_le_of_lt (Set.mem_Iic.mp hx) hm1)).continuousAt.continuousWithinAt
    · intro x hx
      exact (hderiv x (lt_of_le_of_lt (Set.mem_Iic.mp (interior_subset hx)) hm1)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxm : x ≤ m := Set.mem_Iic.mp (interior_subset hx)
      rw [(hderiv x (lt_of_le_of_lt hxm hm1)).deriv]
      linarith [slope_negLogSub_mono hxm hm1]
  have _ := ha0
  have := hmono (Set.mem_Iic.mpr (le_trans hab hbm)) (Set.mem_Iic.mpr hbm) hab
  change c * a - negLogSub a ≤ c * b - negLogSub b at this
  linarith

private lemma negLogSub_ge_tangent_right {x m : ℝ} (hm0 : 0 ≤ m) (hmx : m ≤ x) (hx1 : x < 1) :
    (m / (1 - m)) * (x - m) ≤ negLogSub x - negLogSub m := by
  let c := m / (1 - m)
  let h : ℝ → ℝ := negLogSub - (fun y => c * y)
  have hderiv : ∀ t : ℝ, t < 1 → HasDerivAt h (t / (1 - t) - c) t := by
    intro t ht
    have h1 : HasDerivAt (fun y : ℝ => c * y) (c * 1) t := (hasDerivAt_id t).const_mul c
    rw [mul_one] at h1
    exact (hasDerivAt_negLogSub ht).sub h1
  have hmono : MonotoneOn h (Set.Ico m 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico m 1)
    · intro t ht
      exact (hderiv t (Set.mem_Ico.mp ht).2).continuousAt.continuousWithinAt
    · intro t ht
      exact (hderiv t (Set.mem_Ico.mp (interior_subset ht)).2).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := Set.mem_Ico.mp (interior_subset ht)
      rw [(hderiv t ht'.2).deriv]
      linarith [slope_negLogSub_mono ht'.1 ht'.2]
  have _ := hm0
  have := hmono ⟨le_rfl, lt_of_le_of_lt hmx hx1⟩ ⟨hmx, hx1⟩ hmx
  change negLogSub m - c * m ≤ negLogSub x - c * x at this
  linarith

private lemma negLogSub_div_mono : MonotoneOn (negLogSub / id) (Set.Ioo 0 1) := by
  have haux : ∀ x : ℝ, 0 ≤ x → x < 1 → negLogSub x ≤ x * (x / (1 - x)) := by
    intro x hx0 hx1
    have h := negLogSub_le_tangent_left le_rfl hx0 le_rfl hx1
    rw [negLogSub_zero, sub_zero, sub_zero] at h
    linarith
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · intro x hx
    have hx' := Set.mem_Ioo.mp hx
    exact ((hasDerivAt_negLogSub hx'.2).div (hasDerivAt_id x) (ne_of_gt hx'.1)).continuousAt.continuousWithinAt
  · intro x hx
    have hx' := Set.mem_Ioo.mp (interior_subset hx)
    exact ((hasDerivAt_negLogSub hx'.2).div (hasDerivAt_id x) (ne_of_gt hx'.1)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' := Set.mem_Ioo.mp (interior_subset hx)
    have hd := (hasDerivAt_negLogSub hx'.2).div (hasDerivAt_id x) (ne_of_gt hx'.1)
    rw [hd.deriv]
    have hnum : 0 ≤ x / (1 - x) * x - negLogSub x * 1 := by
      linarith [haux x (le_of_lt hx'.1) hx'.2]
    exact div_nonneg hnum (sq_nonneg x)

private lemma negLogSub_le_secant {t m : ℝ} (ht0 : 0 ≤ t) (htm : t ≤ m) (hm0 : 0 < m) (hm1 : m < 1) :
    negLogSub t ≤ (negLogSub m / m) * t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [negLogSub_zero]
  have hle : negLogSub t / t ≤ negLogSub m / m :=
    negLogSub_div_mono ⟨ht_pos, lt_of_le_of_lt htm hm1⟩ ⟨hm0, hm1⟩ htm
  have : negLogSub t / t * t ≤ negLogSub m / m * t := mul_le_mul_of_nonneg_right hle (le_of_lt ht_pos)
  rwa [div_mul_cancel₀ _ (ne_of_gt ht_pos)] at this

private lemma negLogSub_ge_secant {t m : ℝ} (hmt : m ≤ t) (hm0 : 0 < m) (ht1 : t < 1) :
    (negLogSub m / m) * t ≤ negLogSub t := by
  have ht_pos : 0 < t := lt_of_lt_of_le hm0 hmt
  have hle : negLogSub m / m ≤ negLogSub t / t :=
    negLogSub_div_mono ⟨hm0, lt_of_le_of_lt hmt ht1⟩ ⟨ht_pos, ht1⟩ hmt
  have : negLogSub m / m * t ≤ negLogSub t / t * t := mul_le_mul_of_nonneg_right hle (le_of_lt ht_pos)
  rwa [div_mul_cancel₀ _ (ne_of_gt ht_pos)] at this

private lemma negLogSub_finset_peel {κ : Type*} [DecidableEq κ] (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m < 1)
    (B : Finset κ) (v : κ → ℝ) (hB : ∀ j ∈ B, 0 ≤ v j ∧ v j ≤ m) :
    ∃ (N : ℕ) (r' : ℝ), 0 ≤ r' ∧ r' ≤ m ∧ ∑ j ∈ B, v j = (N : ℝ) * m + r' ∧
      ∑ j ∈ B, negLogSub (v j) ≤ (N : ℝ) * negLogSub m + negLogSub r' := by
  induction B using Finset.induction_on with
  | empty =>
    exact ⟨0, 0, le_rfl, hm0, by simp, by simp [negLogSub_zero]⟩
  | @insert j s hjs ih =>
    have ⟨hj0, hjm⟩ := hB j (Finset.mem_insert_self j s)
    have ⟨N, r', hr0, hrm, hsum, hle⟩ := ih fun z hz => hB z (Finset.mem_insert_of_mem hz)
    by_cases hcase : v j + r' ≤ m
    · refine ⟨N, v j + r', by linarith, hcase, ?_, ?_⟩
      · rw [Finset.sum_insert hjs]; linarith
      · rw [Finset.sum_insert hjs]
        linarith [negLogSub_superadd hj0 hr0 (lt_of_le_of_lt hcase hm1)]
    · refine ⟨N + 1, v j + r' - m, by linarith, by linarith, ?_, ?_⟩
      · rw [Finset.sum_insert hjs]; push_cast; linarith
      · rw [Finset.sum_insert hjs]; push_cast
        linarith [negLogSub_peel hjm hrm (le_of_not_ge hcase) hm1]

/-- **Core Separated-Convexity Inequality on `[0, 1)` for `g(t) = -log(1 - t) - t`:**
For any finite sets `A` with `u i ∈ [m, 1)` and `B` with `v j ∈ [0, m]`, if `SB - SA < 1` then:
- when `SB ≤ SA`: `∑ B, g(v) ≤ ∑ A, g(u)`,
- when `0 < SB - SA < 1`: `∑ B, g(v) ≤ ∑ A, g(u) + g(SB - SA)`. -/
private lemma negLogSub_separated_sum_le {ι κ : Type*} (A : Finset ι) (B : Finset κ)
    (u : ι → ℝ) (v : κ → ℝ) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1)
    (hA : ∀ i ∈ A, m ≤ u i ∧ u i < 1) (hB : ∀ j ∈ B, 0 ≤ v j ∧ v j ≤ m)
    (hdiff_lt1 : ∑ j ∈ B, v j - ∑ i ∈ A, u i < 1) :
    ∑ j ∈ B, negLogSub (v j) ≤
      ∑ i ∈ A, negLogSub (u i) +
      if ∑ j ∈ B, v j ≤ ∑ i ∈ A, u i then 0 else negLogSub (∑ j ∈ B, v j - ∑ i ∈ A, u i) := by
  classical
  set SA := ∑ i ∈ A, u i
  set SB := ∑ j ∈ B, v j
  have hB_sec : ∑ j ∈ B, negLogSub (v j) ≤ (negLogSub m / m) * SB := by
    calc ∑ j ∈ B, negLogSub (v j)
        ≤ ∑ j ∈ B, (negLogSub m / m) * v j :=
          Finset.sum_le_sum fun j hj => negLogSub_le_secant (hB j hj).1 (hB j hj).2 hm0 hm1
      _ = (negLogSub m / m) * SB := by rw [← Finset.mul_sum]
  have hA_sec : (negLogSub m / m) * SA ≤ ∑ i ∈ A, negLogSub (u i) := by
    calc (negLogSub m / m) * SA
        = ∑ i ∈ A, (negLogSub m / m) * u i := by rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ A, negLogSub (u i) :=
          Finset.sum_le_sum fun i hi => negLogSub_ge_secant (hA i hi).1 hm0 (hA i hi).2
  by_cases h1 : SB ≤ SA
  · simp only [h1, ↓reduceIte, add_zero]
    have hsec_nn : 0 ≤ negLogSub m / m := div_nonneg (negLogSub_nonneg hm1) (le_of_lt hm0)
    have hSB_SA : (negLogSub m / m) * SB ≤ (negLogSub m / m) * SA := mul_le_mul_of_nonneg_left h1 hsec_nn
    linarith
  simp only [h1, ↓reduceIte]
  have h1lt : SA < SB := lt_of_not_ge h1
  by_cases h2 : m ≤ SB - SA
  · have hr_ge : (negLogSub m / m) * (SB - SA) ≤ negLogSub (SB - SA) :=
      negLogSub_ge_secant h2 hm0 hdiff_lt1
    linarith
  have h2lt : SB - SA < m := lt_of_not_ge h2
  set r := SB - SA
  have hr0 : 0 ≤ r := le_of_lt (sub_pos.mpr h1lt)
  have hrm : r ≤ m := le_of_lt h2lt
  obtain ⟨N, r', hr'0, hr'm, hsum_l, hle_l⟩ := negLogSub_finset_peel m (le_of_lt hm0) hm1 B v hB
  by_cases hN_lt : N < A.card
  · have hN1 : (N : ℝ) + 1 ≤ (A.card : ℝ) := by exact_mod_cast hN_lt
    have hlog_r' : negLogSub r' ≤ negLogSub m := negLogSub_mono hr'0 hr'm hm1
    have hA_card : (A.card : ℝ) * negLogSub m ≤ ∑ i ∈ A, negLogSub (u i) := by
      have : ∑ _i ∈ A, negLogSub m ≤ ∑ i ∈ A, negLogSub (u i) :=
        Finset.sum_le_sum fun i hi => negLogSub_mono (le_of_lt hm0) (hA i hi).1 (hA i hi).2
      simpa using this
    have hN_le : (N : ℝ) * negLogSub m + negLogSub r' ≤ (A.card : ℝ) * negLogSub m := by
      nlinarith [negLogSub_nonneg hm1]
    linarith [negLogSub_nonneg (lt_of_le_of_lt hrm hm1)]
  · have hN_ge : A.card ≤ N := not_lt.mp hN_lt
    let c := m / (1 - m)
    have hA_tan : (A.card : ℝ) * negLogSub m + c * (SA - (A.card : ℝ) * m) ≤ ∑ i ∈ A, negLogSub (u i) := by
      have hsum_tan : ∑ i ∈ A, (negLogSub m + c * (u i - m)) ≤ ∑ i ∈ A, negLogSub (u i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        linarith [negLogSub_ge_tangent_right (le_of_lt hm0) (hA i hi).1 (hA i hi).2]
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
                 Finset.sum_sub_distrib] at hsum_tan
      linarith
    have hgm_le : negLogSub m ≤ c * m := by
      have := negLogSub_le_tangent_left le_rfl (le_of_lt hm0) le_rfl hm1
      rw [negLogSub_zero, sub_zero, sub_zero] at this
      exact this
    have hdiff_eq : SA - (A.card : ℝ) * m = ((N : ℝ) - (A.card : ℝ)) * m + r' - r := by linarith
    by_cases hrr' : r ≤ r'
    · have h1' : negLogSub r' - negLogSub r ≤ c * (r' - r) :=
        negLogSub_le_tangent_left hr0 hrr' hr'm hm1
      have hNA : (0 : ℝ) ≤ (N : ℝ) - (A.card : ℝ) := by
        have : (A.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
        linarith
      have h2' : ((N : ℝ) - (A.card : ℝ)) * negLogSub m ≤ ((N : ℝ) - (A.card : ℝ)) * (c * m) :=
        mul_le_mul_of_nonneg_left hgm_le hNA
      have hmul_eq : c * (SA - (A.card : ℝ) * m) = ((N : ℝ) - (A.card : ℝ)) * (c * m) + c * (r' - r) := by
        rw [hdiff_eq]; ring
      have hN_split : (N : ℝ) * negLogSub m =
          (A.card : ℝ) * negLogSub m + ((N : ℝ) - (A.card : ℝ)) * negLogSub m := by ring
      linarith
    · have hrr'lt : r' < r := lt_of_not_ge hrr'
      have hSA_ge : (A.card : ℝ) * m ≤ SA := by
        have : ∑ _i ∈ A, m ≤ ∑ i ∈ A, u i := Finset.sum_le_sum fun i hi => (hA i hi).1
        simpa using this
      have hN_gt : A.card < N := by
        by_contra hleN
        have hEq : N = A.card := by omega
        rw [hEq] at hdiff_eq
        linarith
      have hNA1 : (0 : ℝ) ≤ (N : ℝ) - (A.card : ℝ) - 1 := by
        have : (A.card : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN_gt
        linarith
      have h1' : ((N : ℝ) - (A.card : ℝ) - 1) * negLogSub m ≤ ((N : ℝ) - (A.card : ℝ) - 1) * (c * m) :=
        mul_le_mul_of_nonneg_left hgm_le hNA1
      have h2' : negLogSub m - negLogSub r ≤ c * (m - r) := negLogSub_le_tangent_left hr0 hrm le_rfl hm1
      have h3' : negLogSub r' ≤ c * r' := by
        have := negLogSub_le_tangent_left le_rfl hr'0 hr'm hm1
        rw [negLogSub_zero, sub_zero, sub_zero] at this
        exact this
      have hmul_eq : c * (SA - (A.card : ℝ) * m) =
          ((N : ℝ) - (A.card : ℝ) - 1) * (c * m) + c * (m - r) + c * r' := by
        rw [hdiff_eq]; ring
      have hN_split : (N : ℝ) * negLogSub m =
          (A.card : ℝ) * negLogSub m + ((N : ℝ) - (A.card : ℝ) - 1) * negLogSub m + negLogSub m := by ring
      linarith

/-! ### Part 2: The Arithmetic Derivative Primorial Lower Convex Hull Theorem -/

/-- The arithmetic derivative `n' = n * ∑_{p^e || n} e / p` (with `0' = 0, 1' = 0`). -/
def arithDeriv (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

lemma arithDeriv_zero : arithDeriv 0 = 0 := by simp [arithDeriv]
lemma arithDeriv_one : arithDeriv 1 = 0 := by simp [arithDeriv]

lemma arithDeriv_cast_div (n : ℕ) (hn : n ≠ 0) :
    (arithDeriv n : ℝ) / (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) / (p : ℝ) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold arithDeriv
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hmul : ((n / p : ℕ) : ℝ) * (p : ℝ) = (n : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdvd
  push_cast
  field_simp
  rw [mul_assoc, hmul]

private lemma totient_div_eq_prod (n : ℕ) (hn : n ≠ 0) :
    (Nat.totient n : ℝ) / (n : ℝ) = ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h := Nat.totient_eq_mul_prod_factors n
  have hR : (Nat.totient n : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - ((p : ℝ))⁻¹) := by
    have hQ := congr_arg (fun q : ℚ => (q : ℝ)) h
    simpa [Rat.cast_prod] using hQ
  rw [hR, mul_div_cancel_left₀ _ hnR]
  refine Finset.prod_congr rfl fun p _ => by simp [one_div]

/-- **Main Theorem (Exact Primorial Lower Convex Hull for `(n'/n, φ(n)/n)`):**
Whenever `P ≠ 0` is squarefree and every prime factor of `P` absent from `n` is `≤`
every prime factor of `n` absent from `P` (automatic for every primorial `P = P_r`
and every `n ≥ 1`):
```
  1 + P'/P ≤ n'/n + (φ(n)/n) / (φ(P)/P).
``` -/
theorem arithDeriv_primorial_convex_hull_ratio (P n : ℕ) (hP : P ≠ 0) (hn : n ≠ 0)
    (hP_sf : ∀ p ∈ P.primeFactors, P.factorization p = 1)
    (hsep : ∀ p ∈ P.primeFactors, ∀ q ∈ n.primeFactors, p ∉ n.primeFactors → q ∉ P.primeFactors → p ≤ q) :
    1 + (arithDeriv P : ℝ) / P ≤
      (arithDeriv n : ℝ) / n + ((Nat.totient n : ℝ) / n) / ((Nat.totient P : ℝ) / P) := by
  classical
  rw [arithDeriv_cast_div P hP, arithDeriv_cast_div n hn,
      totient_div_eq_prod n hn, totient_div_eq_prod P hP]
  -- Bound `n'/n ≥ ∑_{p|n} 1/p` and evaluate `P'/P = ∑_{p|P} 1/p`
  have hP_der : ∑ p ∈ P.primeFactors, (P.factorization p : ℝ) / (p : ℝ) =
      ∑ p ∈ P.primeFactors, (1 : ℝ) / (p : ℝ) := by
    refine Finset.sum_congr rfl fun p hp => by rw [hP_sf p hp]; simp
  have hn_der : ∑ q ∈ n.primeFactors, (1 : ℝ) / (q : ℝ) ≤
      ∑ q ∈ n.primeFactors, (n.factorization q : ℝ) / (q : ℝ) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_pr := Nat.prime_of_mem_primeFactors hq
    have hexp : 1 ≤ n.factorization q :=
      Nat.Prime.factorization_pos_of_dvd hq_pr hn (Nat.dvd_of_mem_primeFactors hq)
    have h1 : (1 : ℝ) ≤ (n.factorization q : ℝ) := by exact_mod_cast hexp
    exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg q)
  rw [hP_der]
  suffices hsf :
      1 + ∑ p ∈ P.primeFactors, (1 : ℝ) / (p : ℝ) ≤
        ∑ q ∈ n.primeFactors, (1 : ℝ) / (q : ℝ) +
        (∏ q ∈ n.primeFactors, (1 - (1 : ℝ) / (q : ℝ))) /
        (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) by
    linarith
  set A := P.primeFactors \ n.primeFactors
  set B := n.primeFactors \ P.primeFactors
  set C := P.primeFactors ∩ n.primeFactors
  have hP_split : P.primeFactors = C ∪ A := by
    ext p; simp only [C, A, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hn_split : n.primeFactors = C ∪ B := by
    ext p; simp only [C, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisjA : Disjoint C A := by
    rw [Finset.disjoint_left]; intro p hpC hpA
    exact (Finset.mem_sdiff.mp hpA).2 (Finset.mem_inter.mp hpC).2
  have hdisjB : Disjoint C B := by
    rw [Finset.disjoint_left]; intro p hpC hpB
    exact (Finset.mem_sdiff.mp hpB).2 (Finset.mem_inter.mp hpC).1
  have hC_ne : (∏ p ∈ C, (1 - (1 : ℝ) / (p : ℝ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).two_le
    have : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hratio_eq :
      (∏ q ∈ n.primeFactors, (1 - (1 : ℝ) / (q : ℝ))) /
      (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) =
        (∏ q ∈ B, (1 - (1 : ℝ) / (q : ℝ))) / (∏ p ∈ A, (1 - (1 : ℝ) / (p : ℝ))) := by
    rw [hn_split, hP_split, Finset.prod_union hdisjB, Finset.prod_union hdisjA]
    exact mul_div_mul_left _ _ hC_ne
  rw [hratio_eq, hn_split, hP_split, Finset.sum_union hdisjB, Finset.sum_union hdisjA]
  set inv : ℕ → ℝ := fun p => (1 : ℝ) / (p : ℝ)
  set SA := ∑ p ∈ A, inv p
  set SB := ∑ q ∈ B, inv q
  set PA := ∏ p ∈ A, (1 - inv p)
  set PB := ∏ q ∈ B, (1 - inv q)
  have hA_in : ∀ p ∈ A, 0 < inv p ∧ inv p < 1 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le
    exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  have hB_in : ∀ q ∈ B, 0 < inv q ∧ inv q < 1 := by
    intro q hq
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).two_le
    exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  have hPA_pos : 0 < PA := Finset.prod_pos fun p hp => by linarith [(hA_in p hp).2]
  have hPB_pos : 0 < PB := Finset.prod_pos fun q hq => by linarith [(hB_in q hq).2]
  -- Reduce to `1 + SA - SB ≤ PB / PA`
  suffices hgoal : 1 + SA - SB ≤ PB / PA by linarith
  by_cases htriv : 1 + SA - SB ≤ 0
  · exact le_trans htriv (div_nonneg (le_of_lt hPB_pos) (le_of_lt hPA_pos))
  have hpos_lhs : 0 < 1 + SA - SB := lt_of_not_ge htriv
  have hdiff_lt1 : SB - SA < 1 := by linarith
  -- Take logarithms: `log (1 + SA - SB) ≤ log PB - log PA`
  rw [← Real.log_le_log_iff hpos_lhs (div_pos hPB_pos hPA_pos),
      Real.log_div (ne_of_gt hPB_pos) (ne_of_gt hPA_pos)]
  have hlogA : Real.log PA = ∑ p ∈ A, Real.log (1 - inv p) :=
    Real.log_prod fun p hp => ne_of_gt (by linarith [(hA_in p hp).2])
  have hlogB : Real.log PB = ∑ q ∈ B, Real.log (1 - inv q) :=
    Real.log_prod fun q hq => ne_of_gt (by linarith [(hB_in q hq).2])
  rw [hlogA, hlogB]
  -- Rewrite using `negLogSub x = -log(1 - x) - x`
  have hsumA : ∑ p ∈ A, negLogSub (inv p) = -(∑ p ∈ A, Real.log (1 - inv p)) - SA := by
    simp only [negLogSub, Finset.sum_sub_distrib, Finset.sum_neg_distrib, SA]
  have hsumB : ∑ q ∈ B, negLogSub (inv q) = -(∑ q ∈ B, Real.log (1 - inv q)) - SB := by
    simp only [negLogSub, Finset.sum_sub_distrib, Finset.sum_neg_distrib, SB]
  -- Apply `negLogSub_separated_sum_le`
  have hsep_g : ∑ q ∈ B, negLogSub (inv q) ≤
      ∑ p ∈ A, negLogSub (inv p) + if SB ≤ SA then 0 else negLogSub (SB - SA) := by
    by_cases hBne : B.Nonempty
    · set m := B.sup' hBne inv
      have hm0 : 0 < m := by
        rcases hBne with ⟨q0, hq0⟩
        exact lt_of_lt_of_le (hB_in q0 hq0).1 (Finset.le_sup' inv hq0)
      have hm1 : m < 1 := by
        rw [Finset.sup'_lt_iff]
        exact fun q hq => (hB_in q hq).2
      have hB_bd : ∀ q ∈ B, 0 ≤ inv q ∧ inv q ≤ m := fun q hq =>
        ⟨le_of_lt (hB_in q hq).1, Finset.le_sup' inv hq⟩
      have hA_bd : ∀ p ∈ A, m ≤ inv p ∧ inv p < 1 := by
        intro p hp
        refine ⟨?_, (hA_in p hp).2⟩
        rw [Finset.sup'_le_iff]
        intro q hq
        have hp_le_q : p ≤ q := hsep p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1
          (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hq).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos
        exact one_div_le_one_div_of_le hp_pos (by exact_mod_cast hp_le_q)
      exact negLogSub_separated_sum_le A B inv inv m hm0 hm1 hA_bd hB_bd hdiff_lt1
    · rw [Finset.not_nonempty_iff_eq_empty] at hBne
      have hSB0 : SB = 0 := by simp [SB, hBne]
      have hSA0 : 0 ≤ SA := Finset.sum_nonneg fun p hp => le_of_lt (hA_in p hp).1
      rw [hBne]
      simp only [Finset.sum_empty, hSB0, hSA0, ↓reduceIte, add_zero]
      exact Finset.sum_nonneg fun p hp => negLogSub_nonneg (hA_in p hp).2
  by_cases hSA_ge : SB ≤ SA
  · simp only [hSA_ge, ↓reduceIte, add_zero] at hsep_g
    have hlog_le : Real.log (1 + SA - SB) ≤ SA - SB := by
      have := Real.log_le_sub_one_of_pos hpos_lhs
      linarith
    linarith
  · simp only [hSA_ge, ↓reduceIte] at hsep_g
    have hEq_lhs : negLogSub (SB - SA) = -Real.log (1 + SA - SB) - (SB - SA) := by
      unfold negLogSub
      have : 1 - (SB - SA) = 1 + SA - SB := by ring
      rw [this]
    linarith

/-- Facet 1 (`P₀ = 1`): `n ≤ n' + φ(n)` for all `n : ℕ` (exact equality at `0, 1` and all primes `p`). -/
theorem self_le_arithDeriv_add_totient (n : ℕ) : n ≤ arithDeriv n + Nat.totient n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have h := arithDeriv_primorial_convex_hull_ratio 1 n (by omega) hn (by simp) (by simp)
  simp only [arithDeriv_one, Nat.totient_one, Nat.cast_zero, Nat.cast_one, add_zero, div_one] at h
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hnpos)
  have hR : (n : ℝ) ≤ (arithDeriv n : ℝ) + (Nat.totient n : ℝ) := by
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    field_simp at hmul
    linarith
  exact_mod_cast hR

/-- Facet 2 (`P₁ = 2`): `3 * n ≤ 2 * n' + 4 * φ(n)` (exact equality at `2` and all `2p`, `p ≥ 3`). -/
theorem three_mul_self_le_two_mul_arithDeriv_add_four_mul_totient (n : ℕ) :
    3 * n ≤ 2 * arithDeriv n + 4 * Nat.totient n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hpf2 : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
  have hsf2 : ∀ p ∈ (2 : ℕ).primeFactors, (2 : ℕ).factorization p = 1 := by
    intro p hp; rw [hpf2, Finset.mem_singleton] at hp; subst hp
    exact Nat.Prime.factorization_self Nat.prime_two
  have hsep : ∀ p ∈ (2 : ℕ).primeFactors, ∀ q ∈ n.primeFactors,
      p ∉ n.primeFactors → q ∉ (2 : ℕ).primeFactors → p ≤ q := by
    intro p hp q hq _ _
    rw [hpf2, Finset.mem_singleton] at hp; rw [hp]
    exact (Nat.prime_of_mem_primeFactors hq).two_le
  have h := arithDeriv_primorial_convex_hull_ratio 2 n (by omega) hn hsf2 hsep
  have hd2 : arithDeriv 2 = 1 := by
    simp only [arithDeriv, hpf2, Finset.sum_singleton, Nat.Prime.factorization_self Nat.prime_two]
  have hphi2 : Nat.totient 2 = 1 := by decide
  rw [hd2, hphi2] at h
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hR : 3 * (n : ℝ) ≤ 2 * (arithDeriv n : ℝ) + 4 * (Nat.totient n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hnpos)
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    field_simp at hmul
    norm_num at hmul
    linarith
  exact_mod_cast hR

/-- Facet 3 (`P₂ = 6`): `11 * n ≤ 6 * n' + 18 * φ(n)` (exact equality at `6` and all `6p`, `p ≥ 5`). -/
theorem eleven_mul_self_le_six_mul_arithDeriv_add_eighteen_mul_totient (n : ℕ) :
    11 * n ≤ 6 * arithDeriv n + 18 * Nat.totient n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hpf6 : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
    rfl
  have hsf6 : ∀ p ∈ (6 : ℕ).primeFactors, (6 : ℕ).factorization p = 1 := by
    intro p hp; rw [hpf6] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
      simp [Nat.Prime.factorization_self Nat.prime_two,
            Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 : ℕ) ∣ 3 by decide)]
    · rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
      simp [Nat.Prime.factorization_self Nat.prime_three,
            Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 : ℕ) ∣ 2 by decide)]
  have hsep : ∀ p ∈ (6 : ℕ).primeFactors, ∀ q ∈ n.primeFactors,
      p ∉ n.primeFactors → q ∉ (6 : ℕ).primeFactors → p ≤ q := by
    intro p hp q hq _ hq6
    rw [hpf6] at hp hq6
    have hp_le3 : p ≤ 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> omega
    have hq_ge5 : 5 ≤ q := by
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      by_contra hlt
      have hq2 := hq_pr.two_le
      have hlt5 : q < 5 := by omega
      interval_cases q
      · exact hq6 (by decide)
      · exact hq6 (by decide)
      · norm_num at hq_pr
    omega
  have h := arithDeriv_primorial_convex_hull_ratio 6 n (by omega) hn hsf6 hsep
  have hd6 : arithDeriv 6 = 5 := by
    unfold arithDeriv
    rw [hpf6, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
        hsf6 2 (by rw [hpf6]; decide), hsf6 3 (by rw [hpf6]; decide)]
  have hphi6 : Nat.totient 6 = 2 := by decide
  rw [hd6, hphi6] at h
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hR : 11 * (n : ℝ) ≤ 6 * (arithDeriv n : ℝ) + 18 * (Nat.totient n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hnpos)
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    field_simp at hmul
    norm_num at hmul
    linarith
  exact_mod_cast hR


end PrimorialConvexHulls
