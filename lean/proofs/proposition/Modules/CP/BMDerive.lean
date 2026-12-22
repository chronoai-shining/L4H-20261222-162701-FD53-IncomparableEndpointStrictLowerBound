/-
Based on Benoît Vignali, First and last elements of linear extensions,
https://doi.org/10.5281/zenodo.25254162. CC BY 4.0.
Adapted for the Lean4Human topic toolchain and proof file rules.
-/
import CP.Main
import Ext.BrunnMinkowski

/-!
# Removing the Brunn–Minkowski hypothesis

`CP.BrunnMinkowskiMul` (multiplicative Brunn–Minkowski for nonempty compact sets, any finite
index type) is derived here from J. Ho's Prékopa–Leindler inequality for indicator functions,
`prekopa_leindler_indicator` (file `Ext/BrunnMinkowski.lean`, Apache-2.0, see `Ext/LICENSE`).
The final theorem `CP.chan_pak_8_1_unconditional` has no hypothesis beyond the statement.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace CP

universe u

/-- Multiplicative Brunn–Minkowski on `Fin (d + 1) → ℝ` for compact sets and `0 < θ < 1`. -/
lemma bm_mul_fin {d : ℕ} {A B : Set (Fin (d + 1) → ℝ)} (hA : IsCompact A) (hB : IsCompact B)
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    volume A ^ (1 - θ) * volume B ^ θ ≤ volume ((1 - θ) • A + θ • B) := by
  have hcA : IsCompact ((1 - θ) • A) := hA.smul (1 - θ)
  have hcB : IsCompact (θ • B) := hB.smul θ
  have hPL := prekopa_leindler_indicator (d := d) h0 h1 hcA.isClosed.measurableSet
    hcB.isClosed.measurableSet (hcA.add hcB).isClosed.measurableSet
  rw [Measure.addHaar_smul, Measure.addHaar_smul] at hPL
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hPL
  have h1θ : 0 < 1 - θ := by linarith
  set a' : ℝ := (1 - θ) ^ (((d : ℝ) + 1) * (1 - θ)) with ha'
  set b' : ℝ := θ ^ (((d : ℝ) + 1) * θ) with hb'
  have ha'pos : 0 < a' := Real.rpow_pos_of_pos h1θ _
  have hb'pos : 0 < b' := Real.rpow_pos_of_pos h0 _
  have hpa : ENNReal.ofReal |(1 - θ) ^ (d + 1)| ^ (1 - θ) = ENNReal.ofReal a' := by
    rw [abs_of_pos (pow_pos h1θ _), ENNReal.ofReal_rpow_of_nonneg (by positivity) h1θ.le, ha',
      ← Real.rpow_natCast_mul h1θ.le]
    push_cast; rfl
  have hpb : ENNReal.ofReal |θ ^ (d + 1)| ^ θ = ENNReal.ofReal b' := by
    rw [abs_of_pos (pow_pos h0 _), ENNReal.ofReal_rpow_of_nonneg (by positivity) h0.le, hb',
      ← Real.rpow_natCast_mul h0.le]
    push_cast; rfl
  rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ.le, ENNReal.mul_rpow_of_nonneg _ _ h0.le, hpa, hpb]
    at hPL
  have hK : ENNReal.ofReal (a' * b')⁻¹ * ENNReal.ofReal a' * ENNReal.ofReal b' = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    rw [mul_assoc, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  calc volume A ^ (1 - θ) * volume B ^ θ
      = (ENNReal.ofReal (a' * b')⁻¹ * ENNReal.ofReal a' * ENNReal.ofReal b')
          * (volume A ^ (1 - θ) * volume B ^ θ) := by rw [hK, one_mul]
    _ = ENNReal.ofReal (a' * b')⁻¹ * (ENNReal.ofReal a' * volume A ^ (1 - θ))
          * (ENNReal.ofReal b' * volume B ^ θ) := by ring
    _ ≤ volume ((1 - θ) • A + θ • B) := hPL

/-- The multiplicative Brunn–Minkowski inequality, for every finite index type. -/
theorem brunnMinkowskiMul_holds : BrunnMinkowskiMul.{u} := by
  intro ι _ A B hA hB hAne hBne θ h0 h1
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- dimension 0: the volume is a Dirac mass, every nonempty set has volume 1
    have hvol : ∀ S : Set (ι → ℝ), S.Nonempty → volume S = 1 := by
      rintro S ⟨x, hx⟩
      rw [MeasureTheory.volume_pi, Measure.pi_of_empty _ x, Measure.dirac_apply_of_mem hx]
    have hC : ((1 - θ) • A + θ • B).Nonempty := hAne.smul_set.add hBne.smul_set
    rw [hvol A hAne, hvol B hBne, hvol _ hC]
    simp
  rcases h0.lt_or_eq with h0' | h0'
  swap
  · subst h0'
    simp [zero_smul_set hBne]
  rcases h1.lt_or_eq with h1' | h1'
  swap
  · subst h1'
    simp [zero_smul_set hAne]
  -- transport to `Fin (d + 1) → ℝ`
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  let e : ι ≃ Fin (d + 1) := (Fintype.equivFin ι).trans (finCongr hd)
  let L : (ι → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e.symm
  let Φ : (ι → ℝ) ≃ᵐ (Fin (d + 1) → ℝ) := MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl ℝ)
  have hΦ : MeasurePreserving Φ volume volume :=
    volume_preserving_arrowCongr' e (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  have hLΦ : (⇑L : (ι → ℝ) → (Fin (d + 1) → ℝ)) = ⇑Φ := by
    funext x i; rfl
  have hvolL : ∀ S : Set (ι → ℝ), volume (L '' S) = volume S := by
    intro S
    rw [hLΦ, MeasurableEquiv.image_eq_preimage_symm]
    exact (MeasurePreserving.symm Φ hΦ).measure_preimage_equiv S
  have hLc : Continuous L := LinearMap.continuous_of_finiteDimensional L.toLinearMap
  have hcomb : L '' ((1 - θ) • A + θ • B) = (1 - θ) • (L '' A) + θ • (L '' B) := by
    rw [Set.image_add, image_smul_set, image_smul_set]
  calc volume A ^ (1 - θ) * volume B ^ θ
      = volume (L '' A) ^ (1 - θ) * volume (L '' B) ^ θ := by rw [hvolL, hvolL]
    _ ≤ volume ((1 - θ) • (L '' A) + θ • (L '' B)) :=
        bm_mul_fin (hA.image hLc) (hB.image hLc) h0' h1'
    _ = volume ((1 - θ) • A + θ • B) := by rw [← hcomb, hvolL]

variable {α : Type u} [Fintype α] [DecidableEq α] [PartialOrder α]

/-- **Chan–Pak, Conjecture 8.1, sharp form, unconditional.** For a finite poset with `n`
elements, a minimal element `xm` and a maximal element `ym ≠ xm`,
`n / (2 (n - 1)) · e(P - xm) e(P - ym) ≤ e(P) e(P - xm - ym)`. -/
theorem chan_pak_8_1_unconditional {xm ym : α}
    (hxy : xm ≠ ym) (hmin : ∀ p : α, ¬ p < xm) (hmax : ∀ p : α, ¬ ym < p) :
    (Fintype.card α : ℝ) / (2 * ((Fintype.card α : ℝ) - 1)) *
        ((numLE (Finset.univ.erase xm) : ℝ) * numLE (Finset.univ.erase ym))
      ≤ (numLE (Finset.univ : Finset α) : ℝ) * numLE (sQ xm ym) :=
  chan_pak_8_1' brunnMinkowskiMul_holds hxy hmin hmax

end CP
