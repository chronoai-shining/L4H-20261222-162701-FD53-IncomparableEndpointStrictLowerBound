/-
Based on Benoît Vignali, First and last elements of linear extensions,
https://doi.org/10.5281/zenodo.25254162. CC BY 4.0.
Adapted for the Lean4Human topic toolchain and proof file rules.
-/
import Mathlib
import CP.KeyLemma

/-!
# Strict forms of the key lemma (for the equality case of Chan–Pak 8.1)

* `chebyshev_gain`: Chebyshev's inequality with an explicit gain when the two antitone
  functions drop by at least `δ₁`, `δ₂` between a set `A` and a set `B` of positive measure.
* `key_lemma_gain`: the key lemma with a Chebyshev gain and a per-level triangle gain.
* three strict versions: `key_strict_cheb` (both edge profiles vary), `key_strict_b`
  (`V` depends on `b` only), `key_strict_a` (`V` depends on `a` only).
-/

open MeasureTheory Set
open scoped ENNReal

namespace CP

/-- Rearrangement inequality with a gain, without subtraction. -/
lemma rearr_gain {f g : ℝ → ℝ≥0∞} {s t : ℝ} {δ₁ δ₂ : ℝ≥0∞}
    (hf : f t + δ₁ ≤ f s) (hg : g t + δ₂ ≤ g s) :
    f s * g t + f t * g s + δ₁ * δ₂ ≤ f s * g s + f t * g t := by
  obtain ⟨α, hα⟩ := le_iff_exists_add.1 hf
  obtain ⟨β, hβ⟩ := le_iff_exists_add.1 hg
  rw [hα, hβ]
  calc (f t + δ₁ + α) * g t + f t * (g t + δ₂ + β) + δ₁ * δ₂
      ≤ (f t + δ₁ + α) * g t + f t * (g t + δ₂ + β) + δ₁ * δ₂
          + (δ₁ * β + α * δ₂ + α * β) := le_self_add
    _ = (f t + δ₁ + α) * (g t + δ₂ + β) + f t * g t := by ring

/-- Chebyshev's inequality with a gain. -/
theorem chebyshev_gain (μ : Measure ℝ) [IsProbabilityMeasure μ] {f g : ℝ → ℝ≥0∞}
    (hf : Antitone f) (hg : Antitone g) {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {δ₁ δ₂ : ℝ≥0∞}
    (hfAB : ∀ s ∈ A, ∀ t ∈ B, f t + δ₁ ≤ f s) (hgAB : ∀ s ∈ A, ∀ t ∈ B, g t + δ₂ ≤ g s) :
    (∫⁻ s, f s ∂μ) * (∫⁻ s, g s ∂μ) + 2⁻¹ * (δ₁ * δ₂ * μ A * μ B)
      ≤ ∫⁻ s, f s * g s ∂μ := by
  have mf : Measurable f := hf.measurable
  have mg : Measurable g := hg.measurable
  have mfg : Measurable fun s => f s * g s := mf.mul mg
  set G : ℝ → ℝ → ℝ≥0∞ := fun s t => A.indicator (fun _ => δ₁ * δ₂) s * B.indicator 1 t
    with hGdef
  have hpt : ∀ s t, f s * g t + f t * g s + G s t ≤ f s * g s + f t * g t := by
    intro s t
    by_cases hs : s ∈ A
    · by_cases ht : t ∈ B
      · simp only [hGdef, indicator_of_mem hs, indicator_of_mem ht, Pi.one_apply, mul_one]
        exact rearr_gain (hfAB s hs t ht) (hgAB s hs t ht)
      · simp only [hGdef, indicator_of_notMem ht, mul_zero, add_zero]
        exact rearr hf hg s t
    · simp only [hGdef, indicator_of_notMem hs, zero_mul, add_zero]
      exact rearr hf hg s t
  have mA : Measurable (A.indicator fun _ : ℝ => δ₁ * δ₂) := measurable_const.indicator hA
  have mB : Measurable (B.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hB
  have h2 : ∫⁻ s, ∫⁻ t, (f s * g t + f t * g s + G s t) ∂μ ∂μ
      ≤ ∫⁻ s, ∫⁻ t, (f s * g s + f t * g t) ∂μ ∂μ :=
    lintegral_mono fun s => lintegral_mono fun t => hpt s t
  have eL : ∫⁻ s, ∫⁻ t, (f s * g t + f t * g s + G s t) ∂μ ∂μ
      = 2 * ((∫⁻ s, f s ∂μ) * (∫⁻ s, g s ∂μ)) + δ₁ * δ₂ * μ A * μ B := by
    have : ∀ s, ∫⁻ t, (f s * g t + f t * g s + G s t) ∂μ
        = f s * ∫⁻ t, g t ∂μ + (∫⁻ t, f t ∂μ) * g s
          + A.indicator (fun _ => δ₁ * δ₂) s * μ B := by
      intro s
      rw [lintegral_add_right _ (mB.const_mul _), lintegral_add_left (mg.const_mul _),
        lintegral_const_mul _ mg, lintegral_mul_const _ mf, lintegral_const_mul _ mB,
        lintegral_indicator_one hB]
    simp_rw [this]
    rw [lintegral_add_right _ (mA.mul_const _), lintegral_add_left (mf.mul_const _),
      lintegral_mul_const _ mf, lintegral_const_mul _ mg, lintegral_mul_const _ mA,
      lintegral_indicator_const hA]
    ring
  have eR : ∫⁻ s, ∫⁻ t, (f s * g s + f t * g t) ∂μ ∂μ = 2 * ∫⁻ s, f s * g s ∂μ := by
    have : ∀ s, ∫⁻ t, (f s * g s + f t * g t) ∂μ = f s * g s + ∫⁻ t, f t * g t ∂μ := by
      intro s
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    simp_rw [this]
    rw [lintegral_add_left mfg, lintegral_const, measure_univ, mul_one]
    ring
  rw [eL, eR] at h2
  have h2' : (2:ℝ≥0∞) ≠ 0 := two_ne_zero
  have h3' : (2:ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  calc (∫⁻ s, f s ∂μ) * (∫⁻ s, g s ∂μ) + 2⁻¹ * (δ₁ * δ₂ * μ A * μ B)
      = 2⁻¹ * (2 * ((∫⁻ s, f s ∂μ) * (∫⁻ s, g s ∂μ)) + δ₁ * δ₂ * μ A * μ B) := by
        rw [mul_add, ← mul_assoc (2⁻¹ : ℝ≥0∞) 2 _, ENNReal.inv_mul_cancel h2' h3', one_mul]
    _ ≤ 2⁻¹ * (2 * ∫⁻ s, f s * g s ∂μ) := by gcongr
    _ = ∫⁻ s, f s * g s ∂μ := by rw [← mul_assoc, ENNReal.inv_mul_cancel h2' h3', one_mul]

variable {V : ℝ × ℝ → ℝ}

lemma LX_eq (h : KeyHyp V) :
    ∫⁻ a in Icc (0:ℝ) 1, ENNReal.ofReal (V (a, 1)) = ∫⁻ t in Ioi 0, X V t := by
  have m1 : Measurable fun a : ℝ => V (a, 1) := h.meas.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall fun a => h.nonneg _)
    m1.aemeasurable]
  congr 1; funext t
  rw [Measure.restrict_apply (measurableSet_lt measurable_const m1)]
  congr 1; ext a; simp [Xs, and_comm]

lemma LY_eq (h : KeyHyp V) :
    ∫⁻ b in Icc (0:ℝ) 1, ENNReal.ofReal (V (0, b)) = ∫⁻ t in Ioi 0, Y V t := by
  have m2 : Measurable fun b : ℝ => V (0, b) := h.meas.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall fun a => h.nonneg _)
    m2.aemeasurable]
  congr 1; funext t
  rw [Measure.restrict_apply (measurableSet_lt measurable_const m2)]
  congr 1; ext a; simp [Ys, and_comm]

lemma LT_eq (h : KeyHyp V) :
    ∫⁻ p in T, ENNReal.ofReal (V p) = ∫⁻ t in Ioi 0, volume ({p | t < V p} ∩ T) := by
  rw [lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall fun p => h.nonneg p)
    h.meas.aemeasurable]
  congr 1; funext t
  rw [Measure.restrict_apply (measurableSet_lt measurable_const h.meas)]

/-- **Key lemma with gains.** -/
theorem key_lemma_gain (h : KeyHyp V) {gC : ℝ≥0∞}
    (hC : (∫⁻ t in Ioo 0 1, X V t) * (∫⁻ t in Ioo 0 1, Y V t) + gC
      ≤ ∫⁻ t in Ioo 0 1, X V t * Y V t)
    {Δ : ℝ → ℝ≥0∞} (hΔm : Measurable Δ)
    (hΔ : ∀ t ∈ Ioo (0:ℝ) 1, 2⁻¹ * (X V t * Y V t) + Δ t ≤ volume ({p | t < V p} ∩ T)) :
    2⁻¹ * ((∫⁻ a in Icc (0:ℝ) 1, ENNReal.ofReal (V (a, 1))) *
        (∫⁻ b in Icc (0:ℝ) 1, ENNReal.ofReal (V (0, b))))
      + (2⁻¹ * gC + ∫⁻ t in Ioo 0 1, Δ t)
      ≤ ∫⁻ p in T, ENNReal.ofReal (V p) := by
  have mXY : Measurable fun t => X V t * Y V t := X_antitone.measurable.mul Y_antitone.measurable
  calc 2⁻¹ * ((∫⁻ a in Icc (0:ℝ) 1, ENNReal.ofReal (V (a, 1))) *
        (∫⁻ b in Icc (0:ℝ) 1, ENNReal.ofReal (V (0, b))))
        + (2⁻¹ * gC + ∫⁻ t in Ioo 0 1, Δ t)
      = 2⁻¹ * ((∫⁻ t in Ioi 0, X V t) * (∫⁻ t in Ioi 0, Y V t))
        + (2⁻¹ * gC + ∫⁻ t in Ioo 0 1, Δ t) := by rw [LX_eq h, LY_eq h]
    _ ≤ 2⁻¹ * ((∫⁻ t in Ioo 0 1, X V t) * (∫⁻ t in Ioo 0 1, Y V t))
        + (2⁻¹ * gC + ∫⁻ t in Ioo 0 1, Δ t) := by
        gcongr 2⁻¹ * (?_ * ?_) + _
        · exact cut_to_unit _ fun t ht => X_eq_zero h ht
        · exact cut_to_unit _ fun t ht => Y_eq_zero h ht
    _ = 2⁻¹ * ((∫⁻ t in Ioo 0 1, X V t) * (∫⁻ t in Ioo 0 1, Y V t) + gC)
        + ∫⁻ t in Ioo 0 1, Δ t := by rw [mul_add, add_assoc]
    _ ≤ 2⁻¹ * (∫⁻ t in Ioo 0 1, X V t * Y V t) + ∫⁻ t in Ioo 0 1, Δ t := by gcongr
    _ = ∫⁻ t in Ioo 0 1, (2⁻¹ * (X V t * Y V t) + Δ t) := by
        rw [lintegral_add_left (mXY.const_mul _), lintegral_const_mul _ mXY]
    _ ≤ ∫⁻ t in Ioo 0 1, volume ({p | t < V p} ∩ T) :=
        setLIntegral_mono' measurableSet_Ioo fun t ht => hΔ t ht
    _ ≤ ∫⁻ t in Ioi 0, volume ({p | t < V p} ∩ T) := lintegral_mono_set Ioo_subset_Ioi_self
    _ = ∫⁻ p in T, ENNReal.ofReal (V p) := (LT_eq h).symm

/-- The left side of the key lemma is finite. -/
lemma key_lhs_ne_top (h : KeyHyp V) :
    2⁻¹ * ((∫⁻ a in Icc (0:ℝ) 1, ENNReal.ofReal (V (a, 1))) *
        (∫⁻ b in Icc (0:ℝ) 1, ENNReal.ofReal (V (0, b)))) ≠ ⊤ := by
  have hb : ∀ s : Set ℝ, volume s ≠ ⊤ → ∀ F : ℝ → ℝ, (∀ x, F x ≤ 1) →
      ∫⁻ x in s, ENNReal.ofReal (F x) ≠ ⊤ := by
    intro s hs F hF
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in s, (1 : ℝ≥0∞)) ?_ (lintegral_mono fun x => ?_)
    · rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul]
      exact hs
    · exact ENNReal.ofReal_le_one.2 (hF x)
  have hI : volume (Icc (0:ℝ) 1) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 two_ne_zero)
    (ENNReal.mul_ne_top (hb _ hI _ fun a => h.le_one _) (hb _ hI _ fun b => h.le_one _))

/-- From a positive gain to a strict inequality. -/
theorem key_lemma_strict_of_gain (h : KeyHyp V) {gC : ℝ≥0∞}
    (hC : (∫⁻ t in Ioo 0 1, X V t) * (∫⁻ t in Ioo 0 1, Y V t) + gC
      ≤ ∫⁻ t in Ioo 0 1, X V t * Y V t)
    {Δ : ℝ → ℝ≥0∞} (hΔm : Measurable Δ)
    (hΔ : ∀ t ∈ Ioo (0:ℝ) 1, 2⁻¹ * (X V t * Y V t) + Δ t ≤ volume ({p | t < V p} ∩ T))
    (hpos : 2⁻¹ * gC + ∫⁻ t in Ioo 0 1, Δ t ≠ 0) :
    2⁻¹ * ((∫⁻ a in Icc (0:ℝ) 1, ENNReal.ofReal (V (a, 1))) *
        (∫⁻ b in Icc (0:ℝ) 1, ENNReal.ofReal (V (0, b))))
      < ∫⁻ p in T, ENNReal.ofReal (V p) :=
  lt_of_lt_of_le (ENNReal.lt_add_right (key_lhs_ne_top h) hpos) (key_lemma_gain h hC hΔm hΔ)

/-! ### Lengths of the edge superlevel sets -/

lemma X_ge (h : KeyHyp V) {τ a : ℝ} (hτ : τ < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hτa : τ < V (a, 1)) : ENNReal.ofReal a ≤ X V τ := by
  have hsub : Icc 0 a ⊆ Xs V τ :=
    (Xs_convex h τ).ordConnected.out (zero_mem_Xs h hτ) ⟨⟨ha0, ha1⟩, hτa⟩
  have := measure_mono (μ := volume) hsub
  rwa [Real.volume_Icc, sub_zero] at this

lemma X_le (h : KeyHyp V) {τ a : ℝ} (hτ : τ < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hτa : V (a, 1) ≤ τ) : X V τ ≤ ENNReal.ofReal a := by
  have hsub : Xs V τ ⊆ Ico 0 a := by
    intro x hx
    refine ⟨hx.1.1, ?_⟩
    by_contra hxa
    push Not at hxa
    have := (Xs_convex h τ).ordConnected.out (zero_mem_Xs h hτ) hx ⟨ha0, hxa⟩
    exact absurd this.2 (not_lt.2 hτa)
  have := measure_mono (μ := volume) hsub
  rwa [Real.volume_Ico, sub_zero] at this

lemma Y_ge (h : KeyHyp V) {τ b : ℝ} (hτ : τ < 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hτb : τ < V (0, b)) : ENNReal.ofReal (1 - b) ≤ Y V τ := by
  have hsub : Icc b 1 ⊆ Ys V τ :=
    (Ys_convex h τ).ordConnected.out ⟨⟨hb0, hb1⟩, hτb⟩ (one_mem_Ys h hτ)
  have := measure_mono (μ := volume) hsub
  rwa [Real.volume_Icc] at this

lemma Y_le (h : KeyHyp V) {τ b : ℝ} (hτ : τ < 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hτb : V (0, b) ≤ τ) : Y V τ ≤ ENNReal.ofReal (1 - b) := by
  have hsub : Ys V τ ⊆ Ioc b 1 := by
    intro x hx
    refine ⟨?_, hx.1.2⟩
    by_contra hxb
    push Not at hxb
    have := (Ys_convex h τ).ordConnected.out hx (one_mem_Ys h hτ) ⟨hxb, hb1⟩
    exact absurd this.2 (not_lt.2 hτb)
  have := measure_mono (μ := volume) hsub
  rwa [Real.volume_Ioc] at this


/-! ### Case 1: both edge profiles vary (strict Chebyshev) -/

theorem key_strict_cheb (h : KeyHyp V) {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ < a₂)
    (ha₂ : a₂ ≤ 1) (hb₁ : 0 ≤ b₁) (hb : b₁ < b₂) (hb₂ : b₂ ≤ 1)
    (hVa₁ : V (a₁, 1) < 1) (hVa₂ : 0 < V (a₂, 1)) (hVb₁ : 0 < V (0, b₁)) (hVb₂ : V (0, b₂) < 1) :
    2⁻¹ * ((∫⁻ a in Icc (0:ℝ) 1, ENNReal.ofReal (V (a, 1))) *
        (∫⁻ b in Icc (0:ℝ) 1, ENNReal.ofReal (V (0, b))))
      < ∫⁻ p in T, ENNReal.ofReal (V p) := by
  set σ₀ := min (V (a₂, 1)) (V (0, b₁)) with hσ₀
  set σ₁ := max (V (a₁, 1)) (V (0, b₂)) with hσ₁
  have hσ₀pos : 0 < σ₀ := lt_min hVa₂ hVb₁
  have hσ₀le : σ₀ ≤ 1 := (min_le_left _ _).trans (h.le_one _)
  have hσ₁lt : σ₁ < 1 := max_lt hVa₁ hVb₂
  have hσ₁nn : 0 ≤ σ₁ := (h.nonneg _).trans (le_max_left _ _)
  set A : Set ℝ := Ioo 0 σ₀
  set B : Set ℝ := Ioo σ₁ 1
  have hXAB : ∀ s ∈ A, ∀ t ∈ B, X V t + ENNReal.ofReal (a₂ - a₁) ≤ X V s := by
    intro s hs t ht
    have hs1 : s < 1 := hs.2.trans_le hσ₀le
    have h1 : ENNReal.ofReal a₂ ≤ X V s :=
      X_ge h hs1 (ha₁.trans ha.le) ha₂ (hs.2.trans_le (min_le_left _ _))
    have h2 : X V t ≤ ENNReal.ofReal a₁ :=
      X_le h ht.2 ha₁ (ha.le.trans ha₂) ((le_max_left _ _).trans ht.1.le)
    calc X V t + ENNReal.ofReal (a₂ - a₁) ≤ ENNReal.ofReal a₁ + ENNReal.ofReal (a₂ - a₁) := by
          gcongr
      _ = ENNReal.ofReal a₂ := by rw [← ENNReal.ofReal_add ha₁ (by linarith)]; ring_nf
      _ ≤ X V s := h1
  have hYAB : ∀ s ∈ A, ∀ t ∈ B, Y V t + ENNReal.ofReal (b₂ - b₁) ≤ Y V s := by
    intro s hs t ht
    have hs1 : s < 1 := hs.2.trans_le hσ₀le
    have h1 : ENNReal.ofReal (1 - b₁) ≤ Y V s :=
      Y_ge h hs1 hb₁ (hb.le.trans hb₂) (hs.2.trans_le (min_le_right _ _))
    have h2 : Y V t ≤ ENNReal.ofReal (1 - b₂) :=
      Y_le h ht.2 (hb₁.trans hb.le) hb₂ ((le_max_right _ _).trans ht.1.le)
    calc Y V t + ENNReal.ofReal (b₂ - b₁) ≤ ENNReal.ofReal (1 - b₂) + ENNReal.ofReal (b₂ - b₁) := by
          gcongr
      _ = ENNReal.ofReal (1 - b₁) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
      _ ≤ Y V s := h1
  have hC := chebyshev_gain (volume.restrict (Ioo (0:ℝ) 1)) X_antitone Y_antitone
    measurableSet_Ioo measurableSet_Ioo hXAB hYAB
  have hμA : (volume.restrict (Ioo (0:ℝ) 1)) A = ENNReal.ofReal σ₀ := by
    rw [Measure.restrict_apply measurableSet_Ioo]
    have : A ∩ Ioo 0 1 = Ioo 0 σ₀ := by
      ext t; simp only [A, mem_inter_iff, mem_Ioo]
      constructor
      · rintro ⟨h1, _⟩; exact h1
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, h1, h2.trans_le hσ₀le⟩
    rw [this, Real.volume_Ioo, sub_zero]
  have hμB : (volume.restrict (Ioo (0:ℝ) 1)) B = ENNReal.ofReal (1 - σ₁) := by
    rw [Measure.restrict_apply measurableSet_Ioo]
    have : B ∩ Ioo 0 1 = Ioo σ₁ 1 := by
      ext t; simp only [B, mem_inter_iff, mem_Ioo]
      constructor
      · rintro ⟨h1, _⟩; exact h1
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, hσ₁nn.trans_lt h1, h2⟩
    rw [this, Real.volume_Ioo]
  refine key_lemma_strict_of_gain h hC (Δ := fun _ => 0) measurable_const ?_ ?_
  · intro t ht
    rw [add_zero]
    exact (tri_bound h ht.2).trans (measure_mono (inter_subset_inter_left _ fun p hp => hp.2))
  · rw [hμA, hμB, lintegral_zero, add_zero]
    refine mul_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top) ?_
    refine mul_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top) ?_
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;>
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, sub_pos] <;> assumption

/-! ### Case 2: `V` depends on `b` only (strict triangle) -/

/-- The fixed rectangle used in case 2. -/
noncomputable def Fb : Set (ℝ × ℝ) := Ioo (2/3 : ℝ) (7/10) ×ˢ Ioo (7/10 : ℝ) (3/4)

lemma measurableSet_Fb : MeasurableSet Fb := measurableSet_Ioo.prod measurableSet_Ioo

lemma volume_Fb_ne_zero : volume Fb ≠ 0 := by
  rw [Fb, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  refine mul_ne_zero ?_ ?_ <;> simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le] <;> norm_num

/-- The fixed rectangle used in case 3. -/
noncomputable def Fa : Set (ℝ × ℝ) := Ioo (1/4 : ℝ) (3/10) ×ˢ Ioo (3/10 : ℝ) (1/3)

lemma measurableSet_Fa : MeasurableSet Fa := measurableSet_Ioo.prod measurableSet_Ioo

lemma volume_Fa_ne_zero : volume Fa ≠ 0 := by
  rw [Fa, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  refine mul_ne_zero ?_ ?_ <;> simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le] <;> norm_num

lemma vol_G_ne_zero {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    ∫⁻ t in Ioo (0:ℝ) 1, (Ico l r).indicator (fun _ => (1 : ℝ≥0∞)) t ≠ 0 := by
  rw [lintegral_indicator_const measurableSet_Ico, one_mul,
    Measure.restrict_apply measurableSet_Ico]
  refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (s := Ioo l r) ?_))
  · rw [Real.volume_Ioo]; simp [hlr]
  · intro t ht; exact ⟨⟨ht.1.le, ht.2⟩, hl.trans_lt ht.1, ht.2.trans_le hr⟩

lemma lintegral_G (c : ℝ≥0∞) {l r : ℝ} :
    ∫⁻ t in Ioo (0:ℝ) 1, (Ico l r).indicator (fun _ => c) t
      = c * ∫⁻ t in Ioo (0:ℝ) 1, (Ico l r).indicator (fun _ => (1 : ℝ≥0∞)) t := by
  rw [← lintegral_const_mul _ (measurable_const.indicator measurableSet_Ico)]
  congr 1; funext t
  by_cases htG : t ∈ Ico l r
  · simp [indicator_of_mem htG]
  · simp [indicator_of_notMem htG]

theorem key_strict_b (h : KeyHyp V)
    (hdep : ∀ a b : ℝ, a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 → V (a, b) = V (0, b))
    (hlt : V (0, 1/3) < V (0, 2/3)) :
    2⁻¹ * ((∫⁻ a in Icc (0:ℝ) 1, ENNReal.ofReal (V (a, 1))) *
        (∫⁻ b in Icc (0:ℝ) 1, ENNReal.ofReal (V (0, b))))
      < ∫⁻ p in T, ENNReal.ofReal (V p) := by
  set G : Set ℝ := Ico (V (0, 1/3)) (V (0, 2/3)) with hG
  have hC : (∫⁻ t in Ioo 0 1, X V t) * (∫⁻ t in Ioo 0 1, Y V t) + 0
      ≤ ∫⁻ t in Ioo 0 1, X V t * Y V t := by
    rw [add_zero]; exact chebyshev_antitone _ X_antitone Y_antitone
  refine key_lemma_strict_of_gain h hC (Δ := G.indicator fun _ => volume Fb)
    (measurable_const.indicator measurableSet_Ico) ?_ ?_
  · intro t ht
    by_cases htG : t ∈ G
    · rw [indicator_of_mem htG]
      have hXs : Xs V t = Icc 0 1 := by
        ext a
        refine ⟨fun ha => ha.1, fun ha => ⟨ha, ?_⟩⟩
        rw [hdep a 1 ha one_mem_Icc, h.top]; exact ht.2
      have hX1 : X V t = ENNReal.ofReal 1 := by
        rw [X, hXs, Real.volume_Icc, sub_zero]
      have hYge : ENNReal.ofReal (1 - 2/3) ≤ Y V t :=
        Y_ge h ht.2 (by norm_num) (by norm_num) htG.2
      have hYle : Y V t ≤ ENNReal.ofReal (1 - 1/3) :=
        Y_le h ht.2 (by norm_num) (by norm_num) htG.1
      have hYf : Y V t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hYle
      set y := (Y V t).toReal with hy
      have hYy : ENNReal.ofReal y = Y V t := ENNReal.ofReal_toReal hYf
      have hy13 : 1 - 2/3 ≤ y := (ENNReal.ofReal_le_iff_le_toReal hYf).1 hYge
      have hy23 : y ≤ 1 - 1/3 := ENNReal.toReal_le_of_le_ofReal (by norm_num) hYle
      have htri := tri_subset h ht.2 one_pos (by linarith) hX1.symm hYy le_rfl (by linarith)
      have hIcc : Icc (2/3 : ℝ) 1 ⊆ Ys V t :=
        (Ys_convex h t).ordConnected.out ⟨⟨by norm_num, by norm_num⟩, htG.2⟩ (one_mem_Ys h ht.2)
      have hF : Fb ⊆ R V t ∩ T := by
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        simp only [mem_Ioo] at ha hb
        have hbY : b ∈ Ys V t := hIcc ⟨by linarith, by linarith⟩
        refine ⟨⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩, ?_⟩
        · rw [hdep a b ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]; exact hbY.2
        · exact ⟨by linarith, by linarith, by linarith⟩
      have hdisj : Disjoint (tri 1 y) Fb := by
        rw [Set.disjoint_left]
        rintro ⟨a, b⟩ ⟨_, hb⟩ ⟨ha', hb'⟩
        simp only [mem_Ioo] at hb ha' hb'
        have : 1 - y + y * a / 1 ≥ 7/9 := by rw [div_one]; nlinarith
        linarith [hb.1]
      calc 2⁻¹ * (X V t * Y V t) + volume Fb
          = volume (tri 1 y) + volume Fb := by
            rw [volume_tri one_pos (by linarith), hX1, ← hYy, ← ENNReal.ofReal_mul zero_le_one,
              one_mul, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, div_eq_mul_inv,
              mul_comm]
        _ = volume (tri 1 y ∪ Fb) := (measure_union hdisj measurableSet_Fb).symm
        _ ≤ volume (R V t ∩ T) := measure_mono (union_subset htri hF)
        _ ≤ volume ({p | t < V p} ∩ T) := measure_mono (inter_subset_inter_left _ fun p hp => hp.2)
    · rw [indicator_of_notMem htG, add_zero]
      exact (tri_bound h ht.2).trans (measure_mono (inter_subset_inter_left _ fun p hp => hp.2))
  · rw [hG, lintegral_G, mul_zero, zero_add]
    exact mul_ne_zero volume_Fb_ne_zero (vol_G_ne_zero (h.nonneg _) hlt (h.le_one _))

/-! ### Case 3: `V` depends on `a` only (strict triangle) -/

theorem key_strict_a (h : KeyHyp V)
    (hdep : ∀ a b : ℝ, a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 → V (a, b) = V (a, 1))
    (hlt : V (2/3, 1) < V (1/3, 1)) :
    2⁻¹ * ((∫⁻ a in Icc (0:ℝ) 1, ENNReal.ofReal (V (a, 1))) *
        (∫⁻ b in Icc (0:ℝ) 1, ENNReal.ofReal (V (0, b))))
      < ∫⁻ p in T, ENNReal.ofReal (V p) := by
  set G : Set ℝ := Ico (V (2/3, 1)) (V (1/3, 1)) with hG
  have hC : (∫⁻ t in Ioo 0 1, X V t) * (∫⁻ t in Ioo 0 1, Y V t) + 0
      ≤ ∫⁻ t in Ioo 0 1, X V t * Y V t := by
    rw [add_zero]; exact chebyshev_antitone _ X_antitone Y_antitone
  refine key_lemma_strict_of_gain h hC (Δ := G.indicator fun _ => volume Fa)
    (measurable_const.indicator measurableSet_Ico) ?_ ?_
  · intro t ht
    by_cases htG : t ∈ G
    · rw [indicator_of_mem htG]
      have hYs : Ys V t = Icc 0 1 := by
        ext b
        refine ⟨fun hb => hb.1, fun hb => ⟨hb, ?_⟩⟩
        rw [hdep 0 b zero_mem_Icc hb, h.top]; exact ht.2
      have hY1 : Y V t = ENNReal.ofReal 1 := by
        rw [Y, hYs, Real.volume_Icc, sub_zero]
      have hXge : ENNReal.ofReal (1/3) ≤ X V t :=
        X_ge h ht.2 (by norm_num) (by norm_num) htG.2
      have hXle : X V t ≤ ENNReal.ofReal (2/3) :=
        X_le h ht.2 (by norm_num) (by norm_num) htG.1
      have hXf : X V t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hXle
      set x := (X V t).toReal with hx
      have hXx : ENNReal.ofReal x = X V t := ENNReal.ofReal_toReal hXf
      have hx13 : 1/3 ≤ x := (ENNReal.ofReal_le_iff_le_toReal hXf).1 hXge
      have hx23 : x ≤ 2/3 := ENNReal.toReal_le_of_le_ofReal (by norm_num) hXle
      have hxpos : 0 < x := by linarith
      have htri := tri_subset h ht.2 hxpos one_pos hXx hY1.symm (by linarith) le_rfl
      have hIcc : Icc (0 : ℝ) (1/3) ⊆ Xs V t :=
        (Xs_convex h t).ordConnected.out (zero_mem_Xs h ht.2) ⟨⟨by norm_num, by norm_num⟩, htG.2⟩
      have hF : Fa ⊆ R V t ∩ T := by
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        simp only [mem_Ioo] at ha hb
        have haX : a ∈ Xs V t := hIcc ⟨by linarith, by linarith⟩
        refine ⟨⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩, ?_⟩
        · rw [hdep a b ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]; exact haX.2
        · exact ⟨by linarith, by linarith, by linarith⟩
      have hdisj : Disjoint (tri x 1) Fa := by
        rw [Set.disjoint_left]
        rintro ⟨a, b⟩ ⟨_, hb⟩ ⟨ha', hb'⟩
        simp only [mem_Ioo] at hb ha' hb'
        have h1 : 1 - 1 + 1 * a / x = a / x := by ring
        have h2 : 3/8 ≤ a / x := by rw [le_div_iff₀ hxpos]; nlinarith
        linarith [hb.1]
      calc 2⁻¹ * (X V t * Y V t) + volume Fa
          = volume (tri x 1) + volume Fa := by
            rw [volume_tri hxpos zero_le_one, hY1, ← hXx, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              mul_one, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, div_eq_mul_inv,
              mul_comm]
        _ = volume (tri x 1 ∪ Fa) := (measure_union hdisj measurableSet_Fa).symm
        _ ≤ volume (R V t ∩ T) := measure_mono (union_subset htri hF)
        _ ≤ volume ({p | t < V p} ∩ T) := measure_mono (inter_subset_inter_left _ fun p hp => hp.2)
    · rw [indicator_of_notMem htG, add_zero]
      exact (tri_bound h ht.2).trans (measure_mono (inter_subset_inter_left _ fun p hp => hp.2))
  · rw [hG, lintegral_G, mul_zero, zero_add]
    exact mul_ne_zero volume_Fa_ne_zero (vol_G_ne_zero (h.nonneg _) hlt (h.le_one _))

end CP
