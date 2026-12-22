/-
Based on Benoît Vignali, First and last elements of linear extensions,
https://doi.org/10.5281/zenodo.25254162. CC BY 4.0.
Adapted for the Lean4Human topic toolchain and proof file rules.
-/
import Mathlib
import CP.StrictKey
import CP.Box
import CP.BMDerive

/-!
# The equality case of Chan–Pak 8.1

For `x` minimal, `y` maximal, `x ≠ y`, equality holds in
`n/(2(n-1)) · e(P-x) e(P-y) ≤ e(P) e(P-x-y)` iff `x < y`, the only element above `x` is `y`,
and the only element below `y` is `x` (theorem `CP.chan_pak_8_1_eq_iff`).

Proof outline.
* Extremal ⇒ equality: the fibre `K(p)` is all of `O(Q)`, the fibre formulas are exact
  (`fibre_x_eq`, `fibre_y_eq`, `fibre_xy_eq`), and `vol T ≤ ½`.
* Not extremal ⇒ strict inequality, in four cases according to whether
  `U = {u ∈ Q : x < u}` and `D = {d ∈ Q : d < y}` are empty. Three cases use the strict key
  lemmas of `CP/StrictKey.lean`, with witness boxes from `CP/Box.lean`. In the last case
  (`U = D = ∅`, `x`, `y` incomparable) all volumes are explicit.
-/

open MeasureTheory Set Function
open scoped ENNReal


universe u

namespace CP

variable {α : Type u} [Fintype α] [DecidableEq α] [PartialOrder α]

/-! ### Elementary facts on the fibres `Kp` -/

lemma Kp_anti_fst (xm ym : α) {a a' b : ℝ} (h : a ≤ a') : Kp xm ym (a', b) ⊆ Kp xm ym (a, b) :=
  fun _ hg => ⟨hg.1, fun u hu => h.trans (hg.2.1 u hu), hg.2.2⟩

lemma Kp_mono_snd (xm ym : α) {a b b' : ℝ} (h : b ≤ b') : Kp xm ym (a, b) ⊆ Kp xm ym (a, b') :=
  fun _ hg => ⟨hg.1, hg.2.1, fun d hd => (hg.2.2 d hd).trans h⟩

lemma Kp_of_noU (xm ym : α) (hU : ∀ u : sQ xm ym, ¬ xm < u) (a b : ℝ) :
    Kp xm ym (a, b) = Kp xm ym (0, b) := by
  ext g
  exact ⟨fun hg => ⟨hg.1, fun u hu => absurd hu (hU u), hg.2.2⟩,
    fun hg => ⟨hg.1, fun u hu => absurd hu (hU u), hg.2.2⟩⟩

lemma Kp_of_noD (xm ym : α) (hD : ∀ d : sQ xm ym, ¬ (d : α) < ym) (a b : ℝ) :
    Kp xm ym (a, b) = Kp xm ym (a, 1) := by
  ext g
  exact ⟨fun hg => ⟨hg.1, hg.2.1, fun d hd => absurd hd (hD d)⟩,
    fun hg => ⟨hg.1, hg.2.1, fun d hd => absurd hd (hD d)⟩⟩

lemma Kp_of_noUD (xm ym : α) (hU : ∀ u : sQ xm ym, ¬ xm < u)
    (hD : ∀ d : sQ xm ym, ¬ (d : α) < ym) (p : ℝ × ℝ) : Kp xm ym p = OPs (sQ xm ym) := by
  ext g
  exact ⟨fun hg => hg.1, fun hg => ⟨hg, fun u hu => absurd hu (hU u), fun d hd => absurd hd (hD d)⟩⟩

lemma Vt_zero_one (xm ym : α) : Vt xm ym (0, 1) = volume (OPs (sQ xm ym)) := by
  rw [Vt, Kp_zero_one]

/-! ### Witness boxes -/

lemma box_sub_Kp (xm ym : α) {α₀ β₀ a b : ℝ} (h0 : 0 ≤ α₀) (hαβ : α₀ ≤ β₀) (h1 : β₀ ≤ 1)
    (ha : a ≤ α₀) (hb : β₀ ≤ b) : boxC (sQ xm ym) α₀ β₀ ⊆ Kp xm ym (a, b) := by
  intro f hf
  exact ⟨boxC_subset _ h0 hαβ h1 hf, fun u _ => ha.trans (boxC_bounds _ hαβ hf u).1,
    fun d _ => (boxC_bounds _ hαβ hf d).2.trans hb⟩

lemma box_disj_U {xm ym : α} {α₀ β₀ a b : ℝ} (hαβ : α₀ ≤ β₀) (u : sQ xm ym) (hu : xm < u)
    (h : β₀ < a) : Disjoint (boxC (sQ xm ym) α₀ β₀) (Kp xm ym (a, b)) :=
  Set.disjoint_left.2 fun f hf hK =>
    absurd ((hK.2.1 u hu).trans (boxC_bounds _ hαβ hf u).2) (not_le.2 h)

lemma box_disj_D {xm ym : α} {α₀ β₀ a b : ℝ} (hαβ : α₀ ≤ β₀) (d : sQ xm ym) (hd : (d : α) < ym)
    (h : b < α₀) : Disjoint (boxC (sQ xm ym) α₀ β₀) (Kp xm ym (a, b)) :=
  Set.disjoint_left.2 fun f hf hK =>
    absurd ((boxC_bounds _ hαβ hf d).1.trans (hK.2.2 d hd)) (not_le.2 h)

lemma Vt_ne_zero_of_box {xm ym : α} {p : ℝ × ℝ} {α₀ β₀ : ℝ} (hαβ : α₀ < β₀)
    (h : boxC (sQ xm ym) α₀ β₀ ⊆ Kp xm ym p) : Vt xm ym p ≠ 0 :=
  fun h0 => volume_boxC_ne_zero _ hαβ (measure_mono_null h h0)

lemma Vt_lt_of_box {xm ym : α} {p p' : ℝ × ℝ} {α₀ β₀ : ℝ} (hαβ : α₀ < β₀)
    (hsub : Kp xm ym p ⊆ Kp xm ym p') (hbox : boxC (sQ xm ym) α₀ β₀ ⊆ Kp xm ym p')
    (hdisj : Disjoint (boxC (sQ xm ym) α₀ β₀) (Kp xm ym p)) : Vt xm ym p < Vt xm ym p' := by
  have h1 : Vt xm ym p + volume (boxC (sQ xm ym) α₀ β₀) ≤ Vt xm ym p' := by
    unfold Vt
    rw [← measure_union hdisj.symm (measurableSet_boxC _ _ _)]
    exact measure_mono (union_subset hsub hbox)
  exact (ENNReal.lt_add_right (Vt_ne_top _ _ _) (volume_boxC_ne_zero _ hαβ)).trans_le h1

/-! ### The normalised profile -/

/-- `V(p) = Ṽ(p) / vol O(Q)`. -/
noncomputable def Vn (xm ym : α) (p : ℝ × ℝ) : ℝ :=
  (Vt xm ym p / volume (OPs (sQ xm ym))).toReal

lemma volume_OPs_ne_top (s : Finset α) : volume (OPs s) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (volume_OPs_le_one _)

lemma keyHyp_Vn (xm ym : α) : KeyHyp (Vn xm ym) := by
  set m := volume (OPs (sQ xm ym)) with hmdef
  have hm0 : m ≠ 0 := volume_OPs_ne_zero _
  have hmt : m ≠ ⊤ := volume_OPs_ne_top _
  refine ⟨fun p => ENNReal.toReal_nonneg, fun p => ?_, ?_, fun τ => ?_, ?_⟩
  · have : Vt xm ym p / m ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact Vt_le _ _ _)
    exact (ENNReal.toReal_mono ENNReal.one_ne_top this).trans_eq ENNReal.toReal_one
  · show (Vt xm ym (0, 1) / m).toReal = 1
    rw [Vt_zero_one, ← hmdef, ENNReal.div_self hm0 hmt, ENNReal.toReal_one]
  · exact conv_superlevel brunnMinkowskiMul_holds xm ym m hm0 τ
  · exact ((measurable_Vt xm ym).div_const m).ennreal_toReal

lemma Vn_lt {xm ym : α} {p p' : ℝ × ℝ} (h : Vt xm ym p < Vt xm ym p') : Vn xm ym p < Vn xm ym p' :=
  ENNReal.toReal_strict_mono (ENNReal.div_ne_top (Vt_ne_top _ _ _) (volume_OPs_ne_zero _))
    (ENNReal.div_lt_div_right (volume_OPs_ne_zero _) (volume_OPs_ne_top _) h)

lemma Vn_pos {xm ym : α} {p : ℝ × ℝ} (h : Vt xm ym p ≠ 0) : 0 < Vn xm ym p := by
  unfold Vn
  exact ENNReal.toReal_pos (ENNReal.div_pos_iff.2 ⟨h, volume_OPs_ne_top _⟩).ne'
    (ENNReal.div_ne_top (Vt_ne_top _ _ _) (volume_OPs_ne_zero _))

lemma Vn_lt_one {xm ym : α} {p : ℝ × ℝ} (h : Vt xm ym p < Vt xm ym (0, 1)) : Vn xm ym p < 1 :=
  (Vn_lt h).trans_eq (keyHyp_Vn xm ym).top

/-- From the normalised strict key lemma to the unnormalised one. -/
lemma transfer {xm ym : α}
    (h : 2⁻¹ * ((∫⁻ a in Icc (0:ℝ) 1, ENNReal.ofReal (Vn xm ym (a, 1))) *
        (∫⁻ b in Icc (0:ℝ) 1, ENNReal.ofReal (Vn xm ym (0, b))))
      < ∫⁻ p in T, ENNReal.ofReal (Vn xm ym p)) :
    2⁻¹ * ((∫⁻ a in Icc (0:ℝ) 1, Vt xm ym (a, 1)) * (∫⁻ b in Icc (0:ℝ) 1, Vt xm ym (0, b)))
      < (∫⁻ p in T, Vt xm ym p) * volume (OPs (sQ xm ym)) := by
  set m := volume (OPs (sQ xm ym)) with hmdef
  have hm0 : m ≠ 0 := volume_OPs_ne_zero _
  have hmt : m ≠ ⊤ := volume_OPs_ne_top _
  have hofR : ∀ q, ENNReal.ofReal (Vn xm ym q) = Vt xm ym q * m⁻¹ := fun q => by
    rw [Vn, ENNReal.ofReal_toReal (ENNReal.div_ne_top (Vt_ne_top _ _ _) hm0), div_eq_mul_inv]
  simp_rw [hofR] at h
  have mV := measurable_Vt xm ym
  have m1 : Measurable fun a : ℝ => Vt xm ym (a, 1) := mV.comp (measurable_id.prodMk measurable_const)
  have m2 : Measurable fun b : ℝ => Vt xm ym (0, b) := mV.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_mul_const _ m1, lintegral_mul_const _ m2, lintegral_mul_const _ mV] at h
  set I1 := ∫⁻ a in Icc (0:ℝ) 1, Vt xm ym (a, 1)
  set I2 := ∫⁻ b in Icc (0:ℝ) 1, Vt xm ym (0, b)
  set I3 := ∫⁻ p in T, Vt xm ym p
  have hmm : m⁻¹ * m = 1 := ENNReal.inv_mul_cancel hm0 hmt
  have hmm0 : m * m ≠ 0 := mul_ne_zero hm0 hm0
  have hmmt : m * m ≠ ⊤ := ENNReal.mul_ne_top hmt hmt
  have h' := ENNReal.mul_lt_mul_left hmm0 hmmt h
  calc 2⁻¹ * (I1 * I2) = 2⁻¹ * (I1 * I2) * ((m⁻¹ * m) * (m⁻¹ * m)) := by rw [hmm]; ring
    _ = 2⁻¹ * (I1 * m⁻¹ * (I2 * m⁻¹)) * (m * m) := by ring
    _ < I3 * m⁻¹ * (m * m) := h'
    _ = I3 * m * (m⁻¹ * m) := by ring
    _ = I3 * m := by rw [hmm, mul_one]

/-! ### Exact fibre formulas -/

/-- Fibre over `x` (minimal), exact: `vol O(α − y) = ∫₀¹ Ṽ(a,1) da`. -/
lemma fibre_x_eq {xm ym : α} (hxy : xm ≠ ym) (hmin : ∀ p : α, ¬ p < xm) :
    volume (OPs (Finset.univ.erase ym)) = ∫⁻ a in Icc (0:ℝ) 1, Vt xm ym (a, 1) := by
  rw [erase_ym_eq hxy]
  have hmeas : Measurable ((Cs (insert xm (sQ xm ym))).indicator (1 : (α → ℝ) → ℝ≥0∞)) :=
    measurable_one.indicator (isClosed_Cs _).measurableSet
  rw [vol_eq_lmarginal _ (0 : α → ℝ), lmarginal_insert' _ hmeas xm_notMem, lmarginal]
  set S1 : Set ((sQ xm ym → ℝ) × ℝ) := {q | q.2 ∈ Icc (0:ℝ) 1 ∧ ((q.2, (1:ℝ)), q.1) ∈ KK xm ym}
    with hS1def
  have hS1 : MeasurableSet S1 := by
    have h1 : IsClosed {q : (sQ xm ym → ℝ) × ℝ | q.2 ∈ Icc (0:ℝ) 1} :=
      isClosed_Icc.preimage continuous_snd
    have h2 : IsClosed {q : (sQ xm ym → ℝ) × ℝ | ((q.2, (1:ℝ)), q.1) ∈ KK xm ym} :=
      (isClosed_KK xm ym).preimage ((continuous_snd.prodMk continuous_const).prodMk continuous_fst)
    exact (h1.inter h2).measurableSet
  have hpt : ∀ (y : sQ xm ym → ℝ) (a : ℝ),
      (Cs (insert xm (sQ xm ym))).indicator 1
          (update (updateFinset (0 : α → ℝ) (sQ xm ym) y) xm a)
        = S1.indicator (1 : (sQ xm ym → ℝ) × ℝ → ℝ≥0∞) (y, a) := by
    intro y a
    set f := update (updateFinset (0 : α → ℝ) (sQ xm ym) y) xm a with hf
    have vx : f xm = a := update_self _ _ _
    have vi : ∀ (i : α) (hi : i ∈ sQ xm ym), f i = y ⟨i, hi⟩ := by
      intro i hi
      rw [hf, update_of_ne (mem_sQ.1 hi).1]
      exact updF _ y ⟨i, hi⟩
    have vi' : ∀ i : sQ xm ym, f i = y i := fun i => vi i i.2
    have hxin : xm ∈ insert xm (sQ xm ym) := Finset.mem_insert_self _ _
    have hiin : ∀ i : sQ xm ym, (i : α) ∈ insert xm (sQ xm ym) :=
      fun i => Finset.mem_insert_of_mem i.2
    have hiff : f ∈ Cs (insert xm (sQ xm ym)) ↔ (y, a) ∈ S1 := by
      constructor
      · rintro ⟨hb, ho⟩
        have ha := hb xm hxin
        rw [vx] at ha
        refine ⟨ha, ⟨fun i => ?_, fun i j hij => ?_⟩, fun u hu => ?_, fun d _ => ?_⟩
        · have := hb i (hiin i); rwa [vi'] at this
        · have := ho i (hiin i) j (hiin j) hij; rwa [vi', vi'] at this
        · have := ho xm hxin u (hiin u) hu.le; rwa [vx, vi'] at this
        · have := (hb d (hiin d)).2; rwa [vi'] at this
      · rintro ⟨ha, ⟨hb, ho⟩, hU, -⟩
        refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
        · rcases Finset.mem_insert.1 hi with rfl | hi
          · rw [vx]; exact ha
          · rw [vi i hi]; exact hb ⟨i, hi⟩
        · rcases Finset.mem_insert.1 hi with rfl | hi <;>
          rcases Finset.mem_insert.1 hj with rfl | hj
          · exact le_rfl
          · rw [vx, vi j hj]
            exact hU ⟨j, hj⟩ (lt_of_le_of_ne hij (fun h => (mem_sQ.1 hj).1 h.symm))
          · exact absurd (lt_of_le_of_ne hij (mem_sQ.1 hi).1) (hmin _)
          · rw [vi i hi, vi j hj]; exact ho ⟨i, hi⟩ ⟨j, hj⟩ hij
    by_cases hm : f ∈ Cs (insert xm (sQ xm ym))
    · rw [indicator_of_mem hm, indicator_of_mem (hiff.1 hm)]; rfl
    · rw [indicator_of_notMem hm, indicator_of_notMem (mt hiff.2 hm)]
  have hsw : uncurry (fun (y : sQ xm ym → ℝ) (a : ℝ) =>
      S1.indicator (1 : (sQ xm ym → ℝ) × ℝ → ℝ≥0∞) (y, a)) = S1.indicator 1 := by funext q; rfl
  refine (lintegral_congr fun y => lintegral_congr fun a => hpt y a).trans ?_
  rw [lintegral_lintegral_swap (f := fun (y : sQ xm ym → ℝ) (a : ℝ) =>
      S1.indicator (1 : (sQ xm ym → ℝ) × ℝ → ℝ≥0∞) (y, a))
    (by rw [hsw]; exact (measurable_one.indicator hS1).aemeasurable),
    ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun a => ?_
  by_cases ha : a ∈ Icc (0:ℝ) 1
  · rw [indicator_of_mem ha, Vt_eq_lintegral]
    refine lintegral_congr fun y => ?_
    by_cases hy : ((a, (1:ℝ)), y) ∈ KK xm ym
    · rw [indicator_of_mem (show (y, a) ∈ S1 from ⟨ha, hy⟩), indicator_of_mem hy]; rfl
    · rw [indicator_of_notMem (show (y, a) ∉ S1 from fun h => hy h.2), indicator_of_notMem hy]
  · rw [indicator_of_notMem ha]
    refine lintegral_eq_zero_of_ae_eq_zero ?_ |>.trans rfl
    exact Filter.Eventually.of_forall fun y =>
      indicator_of_notMem (show (y, a) ∉ S1 from fun h => ha h.1) _

/-- Fibre over `y` (maximal), exact: `vol O(α − x) = ∫₀¹ Ṽ(0,b) db`. -/
lemma fibre_y_eq {xm ym : α} (hxy : xm ≠ ym) (hmax : ∀ p : α, ¬ ym < p) :
    volume (OPs (Finset.univ.erase xm)) = ∫⁻ b in Icc (0:ℝ) 1, Vt xm ym (0, b) := by
  rw [erase_xm_eq hxy]
  have hmeas : Measurable ((Cs (insert ym (sQ xm ym))).indicator (1 : (α → ℝ) → ℝ≥0∞)) :=
    measurable_one.indicator (isClosed_Cs _).measurableSet
  rw [vol_eq_lmarginal _ (0 : α → ℝ), lmarginal_insert' _ hmeas ym_notMem, lmarginal]
  set S2 : Set ((sQ xm ym → ℝ) × ℝ) := {q | q.2 ∈ Icc (0:ℝ) 1 ∧ (((0:ℝ), q.2), q.1) ∈ KK xm ym}
    with hS2def
  have hS2 : MeasurableSet S2 := by
    have h1 : IsClosed {q : (sQ xm ym → ℝ) × ℝ | q.2 ∈ Icc (0:ℝ) 1} :=
      isClosed_Icc.preimage continuous_snd
    have h2 : IsClosed {q : (sQ xm ym → ℝ) × ℝ | (((0:ℝ), q.2), q.1) ∈ KK xm ym} :=
      (isClosed_KK xm ym).preimage ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
    exact (h1.inter h2).measurableSet
  have hpt : ∀ (y : sQ xm ym → ℝ) (b : ℝ),
      (Cs (insert ym (sQ xm ym))).indicator 1
          (update (updateFinset (0 : α → ℝ) (sQ xm ym) y) ym b)
        = S2.indicator (1 : (sQ xm ym → ℝ) × ℝ → ℝ≥0∞) (y, b) := by
    intro y b
    set f := update (updateFinset (0 : α → ℝ) (sQ xm ym) y) ym b with hf
    have vy : f ym = b := update_self _ _ _
    have vi : ∀ (i : α) (hi : i ∈ sQ xm ym), f i = y ⟨i, hi⟩ := by
      intro i hi
      rw [hf, update_of_ne (mem_sQ.1 hi).2]
      exact updF _ y ⟨i, hi⟩
    have vi' : ∀ i : sQ xm ym, f i = y i := fun i => vi i i.2
    have hyin : ym ∈ insert ym (sQ xm ym) := Finset.mem_insert_self _ _
    have hiin : ∀ i : sQ xm ym, (i : α) ∈ insert ym (sQ xm ym) :=
      fun i => Finset.mem_insert_of_mem i.2
    have hiff : f ∈ Cs (insert ym (sQ xm ym)) ↔ (y, b) ∈ S2 := by
      constructor
      · rintro ⟨hb, ho⟩
        have hb' := hb ym hyin
        rw [vy] at hb'
        refine ⟨hb', ⟨fun i => ?_, fun i j hij => ?_⟩, fun u _ => ?_, fun d hd => ?_⟩
        · have := hb i (hiin i); rwa [vi'] at this
        · have := ho i (hiin i) j (hiin j) hij; rwa [vi', vi'] at this
        · have := (hb u (hiin u)).1; rwa [vi'] at this
        · have := ho d (hiin d) ym hyin hd.le; rwa [vy, vi'] at this
      · rintro ⟨hb', ⟨hb, ho⟩, -, hD⟩
        refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
        · rcases Finset.mem_insert.1 hi with rfl | hi
          · rw [vy]; exact hb'
          · rw [vi i hi]; exact hb ⟨i, hi⟩
        · rcases Finset.mem_insert.1 hi with rfl | hi <;>
          rcases Finset.mem_insert.1 hj with rfl | hj
          · exact le_rfl
          · exact absurd (lt_of_le_of_ne hij (fun h => (mem_sQ.1 hj).2 h.symm)) (hmax _)
          · rw [vy, vi i hi]
            exact hD ⟨i, hi⟩ (lt_of_le_of_ne hij (mem_sQ.1 hi).2)
          · rw [vi i hi, vi j hj]; exact ho ⟨i, hi⟩ ⟨j, hj⟩ hij
    by_cases hm : f ∈ Cs (insert ym (sQ xm ym))
    · rw [indicator_of_mem hm, indicator_of_mem (hiff.1 hm)]; rfl
    · rw [indicator_of_notMem hm, indicator_of_notMem (mt hiff.2 hm)]
  have hsw : uncurry (fun (y : sQ xm ym → ℝ) (b : ℝ) =>
      S2.indicator (1 : (sQ xm ym → ℝ) × ℝ → ℝ≥0∞) (y, b)) = S2.indicator 1 := by funext q; rfl
  refine (lintegral_congr fun y => lintegral_congr fun b => hpt y b).trans ?_
  rw [lintegral_lintegral_swap (f := fun (y : sQ xm ym → ℝ) (b : ℝ) =>
      S2.indicator (1 : (sQ xm ym → ℝ) × ℝ → ℝ≥0∞) (y, b))
    (by rw [hsw]; exact (measurable_one.indicator hS2).aemeasurable),
    ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun b => ?_
  by_cases hb : b ∈ Icc (0:ℝ) 1
  · rw [indicator_of_mem hb, Vt_eq_lintegral]
    refine lintegral_congr fun y => ?_
    by_cases hy : (((0:ℝ), b), y) ∈ KK xm ym
    · rw [indicator_of_mem (show (y, b) ∈ S2 from ⟨hb, hy⟩), indicator_of_mem hy]; rfl
    · rw [indicator_of_notMem (show (y, b) ∉ S2 from fun h => hy h.2), indicator_of_notMem hy]
  · rw [indicator_of_notMem hb]
    refine lintegral_eq_zero_of_ae_eq_zero ?_ |>.trans rfl
    exact Filter.Eventually.of_forall fun y =>
      indicator_of_notMem (show (y, b) ∉ S2 from fun h => hb h.1) _

lemma isClosed_T : IsClosed T := by
  have : T = {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p | p.1 ≤ p.2} ∩ {p | p.2 ≤ 1} := by
    ext p; simp [T, and_assoc]
  rw [this]
  exact ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_fst continuous_snd)).inter (isClosed_le continuous_snd continuous_const)

lemma isClosed_sq : IsClosed sq := isClosed_Icc.prod isClosed_Icc

/-- Both fibres, exact: `vol O(α) = ∬_S Ṽ`, where `S = {(a,b) ∈ [0,1]² : x ≤ y → a ≤ b}`. -/
lemma fibre_xy_eq {xm ym : α} (hxy : xm ≠ ym) (hmin : ∀ p : α, ¬ p < xm)
    (hmax : ∀ p : α, ¬ ym < p) (S : Set (ℝ × ℝ)) (hSc : IsClosed S)
    (hS : ∀ a b : ℝ, (a, b) ∈ S ↔ ((a, b) ∈ sq ∧ (xm ≤ ym → a ≤ b))) :
    ∫⁻ p in S, Vt xm ym p = volume (OPs (Finset.univ : Finset α)) := by
  rw [univ_eq hxy]
  set F := (Cs (insert xm (insert ym (sQ xm ym)))).indicator (1 : (α → ℝ) → ℝ≥0∞) with hFdef
  have hmeas : Measurable F := measurable_one.indicator (isClosed_Cs _).measurableSet
  have hxn : xm ∉ insert ym (sQ xm ym) := by
    rw [Finset.mem_insert]; rintro (h | h)
    · exact hxy h
    · exact xm_notMem h
  have hmeas2 : Measurable fun g : α → ℝ => ∫⁻ a, F (update g xm a) :=
    (hmeas.comp measurable_update').lintegral_prod_right'
  rw [vol_eq_lmarginal _ (0 : α → ℝ), lmarginal_insert' _ hmeas hxn,
    lmarginal_insert' _ hmeas2 ym_notMem, lmarginal]
  set S3 : Set ((ℝ × ℝ) × (sQ xm ym → ℝ)) := {q | q.1 ∈ S ∧ q ∈ KK xm ym} with hS3def
  have hS3 : MeasurableSet S3 :=
    ((hSc.preimage continuous_fst).inter (isClosed_KK xm ym)).measurableSet
  have hpt : ∀ (y : sQ xm ym → ℝ) (a b : ℝ),
      S3.indicator (1 : (ℝ × ℝ) × (sQ xm ym → ℝ) → ℝ≥0∞) ((a, b), y)
        = F (update (update (updateFinset (0 : α → ℝ) (sQ xm ym) y) ym b) xm a) := by
    intro y a b
    set f := update (update (updateFinset (0 : α → ℝ) (sQ xm ym) y) ym b) xm a with hf
    have vx : f xm = a := update_self _ _ _
    have vy : f ym = b := by rw [hf, update_of_ne (Ne.symm hxy), update_self]
    have vi : ∀ (i : α) (hi : i ∈ sQ xm ym), f i = y ⟨i, hi⟩ := by
      intro i hi
      rw [hf, update_of_ne (mem_sQ.1 hi).1, update_of_ne (mem_sQ.1 hi).2]
      exact updF _ y ⟨i, hi⟩
    have hxin : xm ∈ insert xm (insert ym (sQ xm ym)) := Finset.mem_insert_self _ _
    have hyin : ym ∈ insert xm (insert ym (sQ xm ym)) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hiin : ∀ i ∈ sQ xm ym, i ∈ insert xm (insert ym (sQ xm ym)) :=
      fun i hi => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi)
    have hiff : ((a, b), y) ∈ S3 ↔ f ∈ Cs (insert xm (insert ym (sQ xm ym))) := by
      constructor
      · rintro ⟨hab, ⟨hb, ho⟩, hU, hD⟩
        obtain ⟨⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩, hle⟩ := (hS a b).1 hab
        refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
        · rcases Finset.mem_insert.1 hi with rfl | hi
          · rw [vx]; exact ⟨ha0, ha1⟩
          rcases Finset.mem_insert.1 hi with rfl | hi
          · rw [vy]; exact ⟨hb0, hb1⟩
          · rw [vi i hi]; exact hb ⟨i, hi⟩
        · rcases Finset.mem_insert.1 hi with rfl | hi <;>
          rcases Finset.mem_insert.1 hj with rfl | hj
          · exact le_rfl
          · rcases Finset.mem_insert.1 hj with rfl | hj
            · rw [vx, vy]; exact hle hij
            · rw [vx, vi j hj]
              exact hU ⟨j, hj⟩ (lt_of_le_of_ne hij (fun h => (mem_sQ.1 hj).1 h.symm))
          · rcases Finset.mem_insert.1 hi with rfl | hi
            · exact absurd (lt_of_le_of_ne hij (Ne.symm hxy)) (hmin _)
            · exact absurd (lt_of_le_of_ne hij (mem_sQ.1 hi).1) (hmin _)
          · rcases Finset.mem_insert.1 hi with rfl | hi <;>
            rcases Finset.mem_insert.1 hj with rfl | hj
            · exact le_rfl
            · exact absurd (lt_of_le_of_ne hij (fun h => (mem_sQ.1 hj).2 h.symm)) (hmax _)
            · rw [vi i hi, vy]
              exact hD ⟨i, hi⟩ (lt_of_le_of_ne hij (mem_sQ.1 hi).2)
            · rw [vi i hi, vi j hj]; exact ho ⟨i, hi⟩ ⟨j, hj⟩ hij
      · rintro ⟨hbd, ho⟩
        have ha := hbd xm hxin
        rw [vx] at ha
        have hb' := hbd ym hyin
        rw [vy] at hb'
        refine ⟨(hS a b).2 ⟨⟨ha, hb'⟩, fun hle => ?_⟩, ⟨fun i => ?_, fun i j hij => ?_⟩,
          fun u hu => ?_, fun d hd => ?_⟩
        · have := ho xm hxin ym hyin hle; rwa [vx, vy] at this
        · have := hbd i (hiin i i.2); rwa [vi i i.2] at this
        · have := ho i (hiin i i.2) j (hiin j j.2) hij; rwa [vi i i.2, vi j j.2] at this
        · have := ho xm hxin u (hiin u u.2) hu.le; rwa [vx, vi u u.2] at this
        · have := ho d (hiin d d.2) ym hyin hd.le; rwa [vy, vi d d.2] at this
    rw [hFdef]
    by_cases hq : ((a, b), y) ∈ S3
    · rw [indicator_of_mem hq, indicator_of_mem (hiff.1 hq)]; rfl
    · rw [indicator_of_notMem hq, indicator_of_notMem (mt hiff.2 hq)]
  have hS3m : Measurable (S3.indicator (1 : (ℝ × ℝ) × (sQ xm ym → ℝ) → ℝ≥0∞)) :=
    measurable_one.indicator hS3
  have step1 : ∫⁻ p in S, Vt xm ym p = ∫⁻ y, ∫⁻ p : ℝ × ℝ,
      S3.indicator (1 : (ℝ × ℝ) × (sQ xm ym → ℝ) → ℝ≥0∞) (p, y) ∂volume
        ∂Measure.pi (fun _ => volume) := by
    rw [← lintegral_indicator hSc.measurableSet]
    have e : ∀ p : ℝ × ℝ, S.indicator (Vt xm ym) p = ∫⁻ y,
        S3.indicator (1 : (ℝ × ℝ) × (sQ xm ym → ℝ) → ℝ≥0∞) (p, y) ∂Measure.pi (fun _ => volume) := by
      intro p
      by_cases hp : p ∈ S
      · rw [indicator_of_mem hp, Vt_eq_lintegral]
        refine lintegral_congr fun y => ?_
        by_cases hy : (p, y) ∈ KK xm ym
        · rw [indicator_of_mem hy, indicator_of_mem (show (p, y) ∈ S3 from ⟨hp, hy⟩)]
        · rw [indicator_of_notMem hy, indicator_of_notMem (show (p, y) ∉ S3 from fun h => hy h.2)]
      · rw [indicator_of_notMem hp]
        symm
        refine lintegral_eq_zero_of_ae_eq_zero ?_ |>.trans rfl
        exact Filter.Eventually.of_forall fun y =>
          indicator_of_notMem (show (p, y) ∉ S3 from fun h => hp h.1) _
    simp_rw [e]
    refine lintegral_lintegral_swap ?_
    have : uncurry (fun (p : ℝ × ℝ) (y : sQ xm ym → ℝ) =>
        S3.indicator (1 : (ℝ × ℝ) × (sQ xm ym → ℝ) → ℝ≥0∞) (p, y)) = S3.indicator 1 := by
      funext q; rfl
    rw [this]; exact hS3m.aemeasurable
  rw [step1]
  refine lintegral_congr fun y => ?_
  have hmy : Measurable fun p : ℝ × ℝ =>
      S3.indicator (1 : (ℝ × ℝ) × (sQ xm ym → ℝ) → ℝ≥0∞) (p, y) :=
    hS3m.comp (measurable_id.prodMk measurable_const)
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hmy.aemeasurable]
  exact lintegral_congr fun b => lintegral_congr fun a => hpt y a b

/-! ### Two plane volumes -/

lemma volume_sq : volume sq = 1 := by
  rw [sq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; simp

lemma volume_T_le : volume T ≤ 2⁻¹ := by
  have hD : volume {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    have : ∀ a : ℝ, Prod.mk a ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {a} := fun a => by
      ext b; simp [eq_comm]
    simp [this]
  have hE : volume {p : ℝ × ℝ | p.2 = 1} = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_eq_fun measurable_snd measurable_const)]
    have : ∀ a : ℝ, Prod.mk a ⁻¹' {p : ℝ × ℝ | p.2 = 1} = {1} := fun a => by
      ext b; simp
    simp [this]
  have hsub : T ⊆ (tri 1 1 ∪ {p : ℝ × ℝ | p.1 = p.2}) ∪ {p | p.2 = 1} := by
    rintro ⟨a, b⟩ ⟨ha0, hab, hb1⟩
    by_cases h1 : a = b
    · exact Or.inl (Or.inr h1)
    by_cases h2 : b = 1
    · exact Or.inr h2
    have hab' : a < b := lt_of_le_of_ne hab h1
    have hb' : b < 1 := lt_of_le_of_ne hb1 h2
    refine Or.inl (Or.inl ⟨⟨ha0, hab'.trans hb'⟩, ?_, hb'⟩)
    show 1 - 1 + 1 * a / 1 < b
    linarith
  calc volume T ≤ volume ((tri 1 1 ∪ {p : ℝ × ℝ | p.1 = p.2}) ∪ {p | p.2 = 1}) := measure_mono hsub
    _ ≤ volume (tri 1 1) + volume {p : ℝ × ℝ | p.1 = p.2} + volume {p : ℝ × ℝ | p.2 = 1} :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ = 2⁻¹ := by
        rw [hD, hE, volume_tri one_pos zero_le_one, add_zero, add_zero,
          show (1:ℝ) * 1 / 2 = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos]
        simp

/-! ### Equality in the volume form -/

lemma T_iff_of_le {xm ym : α} (hle : xm ≤ ym) (a b : ℝ) :
    (a, b) ∈ T ↔ ((a, b) ∈ sq ∧ (xm ≤ ym → a ≤ b)) := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨⟨h0, h1.trans h2⟩, ⟨h0.trans h1, h2⟩⟩, fun _ => h1⟩
  · rintro ⟨⟨⟨h0, _⟩, ⟨_, h2⟩⟩, h⟩
    exact ⟨h0, h hle, h2⟩

lemma sq_iff_of_not_le {xm ym : α} (hle : ¬ xm ≤ ym) (a b : ℝ) :
    (a, b) ∈ sq ↔ ((a, b) ∈ sq ∧ (xm ≤ ym → a ≤ b)) :=
  ⟨fun h => ⟨h, fun h' => absurd h' hle⟩, fun h => h.1⟩

/-- **Extremal case of the volume form**: if `x < y` and `x`, `y` are comparable to no element
of `Q`, then `½ · vol O(α−y) · vol O(α−x) = vol O(Q) · vol O(α)`. -/
theorem volume_form_eq {xm ym : α} (hxy : xm ≠ ym) (hmin : ∀ p : α, ¬ p < xm)
    (hmax : ∀ p : α, ¬ ym < p) (hlt : xm < ym) (hU : ∀ u : sQ xm ym, ¬ xm < u)
    (hD : ∀ d : sQ xm ym, ¬ (d : α) < ym) :
    2⁻¹ * (volume (OPs (Finset.univ.erase ym)) * volume (OPs (Finset.univ.erase xm)))
      = volume (OPs (sQ xm ym)) * volume (OPs (Finset.univ : Finset α)) := by
  set m := volume (OPs (sQ xm ym)) with hmdef
  have hVt : ∀ p, Vt xm ym p = m := fun p => by rw [Vt, Kp_of_noUD xm ym hU hD]
  have hy : volume (OPs (Finset.univ.erase ym)) = m := by
    rw [fibre_x_eq hxy hmin]; simp_rw [hVt]
    rw [setLIntegral_const, Real.volume_Icc]; simp
  have hx : volume (OPs (Finset.univ.erase xm)) = m := by
    rw [fibre_y_eq hxy hmax]; simp_rw [hVt]
    rw [setLIntegral_const, Real.volume_Icc]; simp
  have hU' : volume (OPs (Finset.univ : Finset α)) ≤ m * 2⁻¹ := by
    rw [← fibre_xy_eq hxy hmin hmax T isClosed_T (T_iff_of_le hlt.le)]
    simp_rw [hVt]
    rw [setLIntegral_const]
    gcongr
    exact volume_T_le
  refine le_antisymm (volume_form brunnMinkowskiMul_holds hxy hmin hmax) ?_
  rw [hy, hx]
  calc m * volume (OPs (Finset.univ : Finset α)) ≤ m * (m * 2⁻¹) := by gcongr
    _ = 2⁻¹ * (m * m) := by ring

/-- **Strict volume form** outside the extremal case. -/
theorem volume_form_strict {xm ym : α} (hxy : xm ≠ ym) (hmin : ∀ p : α, ¬ p < xm)
    (hmax : ∀ p : α, ¬ ym < p)
    (hne : ¬ (xm < ym ∧ (∀ u : sQ xm ym, ¬ xm < u) ∧ (∀ d : sQ xm ym, ¬ (d : α) < ym))) :
    2⁻¹ * (volume (OPs (Finset.univ.erase ym)) * volume (OPs (Finset.univ.erase xm)))
      < volume (OPs (sQ xm ym)) * volume (OPs (Finset.univ : Finset α)) := by
  set m := volume (OPs (sQ xm ym)) with hmdef
  have hm0 : m ≠ 0 := volume_OPs_ne_zero _
  have hmt : m ≠ ⊤ := volume_OPs_ne_top _
  have hFx := fibre_x hxy
  have hFy := fibre_y hxy
  have hFxy := fibre_xy hxy hmin hmax
  have hK := keyHyp_Vn xm ym
  have hm1 : Vt xm ym (0, 1) = m := Vt_zero_one xm ym
  have hI : Icc (0:ℝ) 1 = Icc 0 1 := rfl
  -- the chain through the strict key lemma
  have chain : 2⁻¹ * ((∫⁻ a in Icc (0:ℝ) 1, Vt xm ym (a, 1)) * (∫⁻ b in Icc (0:ℝ) 1, Vt xm ym (0, b)))
      < (∫⁻ p in T, Vt xm ym p) * m →
      2⁻¹ * (volume (OPs (Finset.univ.erase ym)) * volume (OPs (Finset.univ.erase xm)))
        < m * volume (OPs (Finset.univ : Finset α)) := by
    intro h
    calc 2⁻¹ * (volume (OPs (Finset.univ.erase ym)) * volume (OPs (Finset.univ.erase xm)))
        ≤ 2⁻¹ * ((∫⁻ a in Icc (0:ℝ) 1, Vt xm ym (a, 1)) *
            (∫⁻ b in Icc (0:ℝ) 1, Vt xm ym (0, b))) := by gcongr
      _ < (∫⁻ p in T, Vt xm ym p) * m := h
      _ ≤ volume (OPs (Finset.univ : Finset α)) * m := by gcongr
      _ = m * volume (OPs (Finset.univ : Finset α)) := mul_comm _ _
  by_cases hU : ∃ u : sQ xm ym, xm < u <;> by_cases hD : ∃ d : sQ xm ym, (d : α) < ym
  · -- (b) `U ≠ ∅`, `D ≠ ∅`: strict Chebyshev
    obtain ⟨u, hu⟩ := hU
    obtain ⟨d, hd⟩ := hD
    refine chain (transfer (key_strict_cheb hK (a₁ := 1/3) (a₂ := 2/3) (b₁ := 1/3) (b₂ := 2/3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_))
    · exact Vn_lt_one (Vt_lt_of_box (α₀ := 0) (β₀ := 1/4) (by norm_num)
        (Kp_anti_fst xm ym (by norm_num))
        (box_sub_Kp xm ym (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num))
        (box_disj_U (by norm_num) u hu (by norm_num)))
    · exact Vn_pos (Vt_ne_zero_of_box (α₀ := 3/4) (β₀ := 1) (by norm_num)
        (box_sub_Kp xm ym (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl))
    · exact Vn_pos (Vt_ne_zero_of_box (α₀ := 0) (β₀ := 1/4) (by norm_num)
        (box_sub_Kp xm ym le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num)))
    · exact Vn_lt_one (Vt_lt_of_box (α₀ := 3/4) (β₀ := 1) (by norm_num)
        (Kp_mono_snd xm ym (by norm_num))
        (box_sub_Kp xm ym (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl)
        (box_disj_D (by norm_num) d hd (by norm_num)))
  · -- (d) `U ≠ ∅`, `D = ∅`: `V` depends on `a` only
    obtain ⟨u, hu⟩ := hU
    have hD' : ∀ d : sQ xm ym, ¬ (d : α) < ym := fun d hd => hD ⟨d, hd⟩
    refine chain (transfer (key_strict_a hK (fun a b _ _ => ?_) ?_))
    · unfold Vn; rw [Vt, Vt, Kp_of_noD xm ym hD' a b]
    · exact Vn_lt (Vt_lt_of_box (α₀ := 1/3) (β₀ := 1/2) (by norm_num)
        (Kp_anti_fst xm ym (by norm_num))
        (box_sub_Kp xm ym (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num))
        (box_disj_U (by norm_num) u hu (by norm_num)))
  · -- (c) `U = ∅`, `D ≠ ∅`: `V` depends on `b` only
    obtain ⟨d, hd⟩ := hD
    have hU' : ∀ u : sQ xm ym, ¬ xm < u := fun u hu => hU ⟨u, hu⟩
    refine chain (transfer (key_strict_b hK (fun a b _ _ => ?_) ?_))
    · unfold Vn; rw [Vt, Vt, Kp_of_noU xm ym hU' a b]
    · exact Vn_lt (Vt_lt_of_box (α₀ := 1/2) (β₀ := 2/3) (by norm_num)
        (Kp_mono_snd xm ym (by norm_num))
        (box_sub_Kp xm ym (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl)
        (box_disj_D (by norm_num) d hd (by norm_num)))
  · -- (a) `U = D = ∅`, so `x` and `y` are incomparable: everything is explicit
    have hU' : ∀ u : sQ xm ym, ¬ xm < u := fun u hu => hU ⟨u, hu⟩
    have hD' : ∀ d : sQ xm ym, ¬ (d : α) < ym := fun d hd => hD ⟨d, hd⟩
    have hnlt : ¬ xm < ym := fun h => hne ⟨h, hU', hD'⟩
    have hnle : ¬ xm ≤ ym := fun h => hnlt (lt_of_le_of_ne h hxy)
    have hVt : ∀ p, Vt xm ym p = m := fun p => by rw [Vt, Kp_of_noUD xm ym hU' hD']
    have hy : volume (OPs (Finset.univ.erase ym)) ≤ m := by
      refine hFx.trans_eq ?_; simp_rw [hVt]
      rw [setLIntegral_const, Real.volume_Icc]; simp
    have hx : volume (OPs (Finset.univ.erase xm)) ≤ m := by
      refine hFy.trans_eq ?_; simp_rw [hVt]
      rw [setLIntegral_const, Real.volume_Icc]; simp
    have hvU : volume (OPs (Finset.univ : Finset α)) = m := by
      rw [← fibre_xy_eq hxy hmin hmax sq isClosed_sq (sq_iff_of_not_le hnle)]
      simp_rw [hVt]
      rw [setLIntegral_const, volume_sq, mul_one]
    rw [hvU]
    calc 2⁻¹ * (volume (OPs (Finset.univ.erase ym)) * volume (OPs (Finset.univ.erase xm)))
        ≤ 2⁻¹ * (m * m) := by gcongr
      _ = (m * m) / 2 := by rw [ENNReal.div_eq_inv_mul]
      _ < m * m := ENNReal.half_lt_self (mul_ne_zero hm0 hm0) (ENNReal.mul_ne_top hmt hmt)

/-! ### The equality case, in numbers of linear extensions -/

/-- **Equality case of Chan–Pak 8.1.** For `x` minimal and `y` maximal, `x ≠ y`,
`n/(2(n-1)) · e(P-x) e(P-y) = e(P) e(P-x-y)` iff `x < y`, the only element above `x` is `y`
and the only element below `y` is `x`. No hypothesis beyond the statement. -/
theorem chan_pak_8_1_eq_iff {xm ym : α} (hxy : xm ≠ ym) (hmin : ∀ p : α, ¬ p < xm)
    (hmax : ∀ p : α, ¬ ym < p) :
    (Fintype.card α : ℝ) / (2 * ((Fintype.card α : ℝ) - 1)) *
        ((numLE (Finset.univ.erase xm) : ℝ) * numLE (Finset.univ.erase ym))
      = (numLE (Finset.univ : Finset α) : ℝ) * numLE (sQ xm ym) ↔
      (xm < ym ∧ (∀ z : α, xm < z → z = ym) ∧ (∀ z : α, z < ym → z = xm)) := by
  have hSt : StanleyVolume α := stanleyVolume_holds
  have hcx : (Finset.univ.erase xm).card = Fintype.card α - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hcy : (Finset.univ.erase ym).card = Fintype.card α - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hcQ : (sQ xm ym).card = Fintype.card α - 2 := by
    unfold sQ
    rw [Finset.card_erase_of_mem (by simp [Ne.symm hxy]), hcx]
    omega
  have hn : 2 ≤ Fintype.card α := by
    have h2 : ({xm, ym} : Finset α).card = 2 := Finset.card_pair hxy
    rw [← h2]; exact Finset.card_le_univ _
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card α = N + 2 := ⟨Fintype.card α - 2, by omega⟩
  have hfin : ∀ s : Finset α, volume (OPs s) ≠ ⊤ := fun s => volume_OPs_ne_top s
  have hreal : ∀ s : Finset α,
      (numLE s : ℝ) = (s.card.factorial : ℝ) * (volume (OPs s)).toReal := by
    intro s
    have := congrArg ENNReal.toReal (hSt s)
    rw [ENNReal.toReal_mul] at this
    simpa using this
  -- the volume statement, in reals
  set vx := (volume (OPs (Finset.univ.erase xm))).toReal with hvx
  set vy := (volume (OPs (Finset.univ.erase ym))).toReal with hvy
  set vQ := (volume (OPs (sQ xm ym))).toReal with hvQ
  set vU := (volume (OPs (Finset.univ : Finset α))).toReal with hvU
  have hvol : vy * vx = 2 * (vQ * vU) ↔
      (xm < ym ∧ (∀ z : α, xm < z → z = ym) ∧ (∀ z : α, z < ym → z = xm)) := by
    constructor
    · intro h
      by_contra hne
      have hne' : ¬ (xm < ym ∧ (∀ u : sQ xm ym, ¬ xm < u) ∧ (∀ d : sQ xm ym, ¬ (d : α) < ym)) := by
        rintro ⟨hlt, hU, hD⟩
        refine hne ⟨hlt, fun z hz => ?_, fun z hz => ?_⟩
        · by_contra hzy
          exact hU ⟨z, mem_sQ.2 ⟨(ne_of_lt hz).symm, hzy⟩⟩ hz
        · by_contra hzx
          exact hD ⟨z, mem_sQ.2 ⟨hzx, ne_of_lt hz⟩⟩ hz
      have hs := ENNReal.toReal_strict_mono (ENNReal.mul_ne_top (hfin _) (hfin _))
        (volume_form_strict hxy hmin hmax hne')
      simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hs
      rw [← hvx, ← hvy, ← hvQ, ← hvU] at hs
      linarith
    · rintro ⟨hlt, hU, hD⟩
      have hU' : ∀ u : sQ xm ym, ¬ xm < u := fun u hu => (mem_sQ.1 u.2).2 (hU u hu)
      have hD' : ∀ d : sQ xm ym, ¬ (d : α) < ym := fun d hd => (mem_sQ.1 d.2).1 (hD d hd)
      have he := congrArg ENNReal.toReal (volume_form_eq hxy hmin hmax hlt hU' hD')
      simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at he
      rw [← hvx, ← hvy, ← hvQ, ← hvU] at he
      linarith
  rw [← hvol, hreal, hreal, hreal, hreal, hcx, hcy, hcQ, Finset.card_univ, hN]
  rw [← hvx, ← hvy, ← hvQ, ← hvU]
  have e1 : N + 2 - 1 = N + 1 := by omega
  have e2 : N + 2 - 2 = N := by omega
  rw [e1, e2, Nat.factorial_succ (N + 1), Nat.factorial_succ N]
  push_cast
  set F : ℝ := (N.factorial : ℝ)
  have hF : 0 < F := by positivity
  have hpos : (0:ℝ) < 2 * ((N:ℝ) + 2 - 1) := by
    have : (0:ℝ) ≤ N := N.cast_nonneg
    linarith
  have hC : (0:ℝ) < ((N:ℝ) + 2) * ((N:ℝ) + 1) * ((N:ℝ) + 1) * F * F := by positivity
  rw [div_mul_eq_mul_div, div_eq_iff hpos.ne']
  constructor
  · intro h
    have h' : (((N:ℝ) + 2) * ((N:ℝ) + 1) * ((N:ℝ) + 1) * F * F) * (vy * vx)
        = (((N:ℝ) + 2) * ((N:ℝ) + 1) * ((N:ℝ) + 1) * F * F) * (2 * (vQ * vU)) := by
      linear_combination h
    exact mul_left_cancel₀ hC.ne' h'
  · intro h
    linear_combination (((N:ℝ) + 2) * ((N:ℝ) + 1) * ((N:ℝ) + 1) * F * F) * h

end CP
