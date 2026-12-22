import CP.Equality
import Target

variable {α : Type} [DecidableEq α] [PartialOrder α]

omit [DecidableEq α] in
theorem cp_numLE_transport {β : Type} [PartialOrder β]
    (u : Finset α) (v : Finset β) (e : u ≃o v) :
    CP.numLE v = numLE u := by
  classical
  have hc : u.card = v.card := by simpa using Fintype.card_congr e.toEquiv
  let f : Fin u.card ≃o Fin v.card := Fin.castOrderIso hc
  let forward : LinExt u → CP.LinExt v := fun g =>
    ⟨e.symm.toEquiv.trans (g.1.trans f.toEquiv), fun i j hij => by
      change f (g.1 (e.symm i)) < f (g.1 (e.symm j))
      exact f.strictMono (g.2 _ _ (e.symm.strictMono hij))⟩
  let backward : CP.LinExt v → LinExt u := fun g =>
    ⟨e.toEquiv.trans (g.1.trans f.symm.toEquiv), fun i j hij => by
      change f.symm (g.1 (e i)) < f.symm (g.1 (e j))
      exact f.symm.strictMono (g.2 _ _ (e.strictMono hij))⟩
  let eqv : LinExt u ≃ CP.LinExt v :=
    { toFun := forward, invFun := backward, left_inv := by
        intro g
        apply Subtype.ext
        apply Equiv.ext
        intro i
        simp [forward, backward]
      right_inv := by
        intro g
        apply Subtype.ext
        apply Equiv.ext
        intro i
        simp [forward, backward] }
  exact (Nat.card_congr eqv).symm

abbrev VignaliCarrier (s : Finset α) := {a // a ∈ s}

def subFinsetIso (s u : Finset α) (hs : u ⊆ s)
    (v : Finset (VignaliCarrier s))
    (hv : ∀ a : VignaliCarrier s, a ∈ v ↔ (a : α) ∈ u) : u ≃o v where
  toFun a := ⟨⟨a, hs a.2⟩, (hv _).mpr a.2⟩
  invFun b := ⟨b.1, (hv b.1).mp b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

omit [DecidableEq α] in
theorem count_univ (s : Finset α) :
    CP.numLE (Finset.univ : Finset (VignaliCarrier s)) = numLE s :=
  cp_numLE_transport s _ (subFinsetIso s s (Finset.Subset.refl s) _ (by intro a; simp [a.2]))

theorem count_erase (s : Finset α) (x : α) (hx : x ∈ s) :
    CP.numLE ((Finset.univ : Finset (VignaliCarrier s)).erase ⟨x,hx⟩) = numLE (s.erase x) := by
  apply cp_numLE_transport _ _ (subFinsetIso s _ (Finset.erase_subset _ _) _ _)
  intro a
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro h
    exact ⟨fun he => h (Subtype.ext he),a.2⟩
  · intro h he
    exact h.1 (congrArg Subtype.val he)

theorem count_double (s : Finset α) (x y : α) (hx : x ∈ s) (hy : y ∈ s) :
    CP.numLE (CP.sQ (⟨x,hx⟩ : VignaliCarrier s) ⟨y,hy⟩) = numLE (sQ s x y) := by
  apply cp_numLE_transport _ _ (subFinsetIso s _ (by
    unfold sQ
    exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) _ _)
  intro a
  simp only [CP.sQ, sQ, Finset.mem_erase, Finset.mem_univ, and_true]
  simp only [a.2, and_true]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨fun h => h1 (Subtype.ext h),fun h => h2 (Subtype.ext h)⟩
  · rintro ⟨h1,h2⟩
    exact ⟨fun h => h1 (congrArg Subtype.val h), fun h => h2 (congrArg Subtype.val h)⟩

theorem cp_numLE_pos {γ : Type} [DecidableEq γ] [PartialOrder γ] [Fintype γ] (s : Finset γ) :
    0 < CP.numLE s := by
  have he := CP.stanleyVolume_holds (α := γ) s
  have hv := CP.volume_OPs_ne_zero s
  by_contra! hn
  have hz : CP.numLE s = 0 := by omega
  rw [hz] at he
  simp at he
  exact he.elim (by positivity) hv

theorem wishpool_solution : wishpool_target_prop := by
  intro α _ _ s x y hends hinc
  classical
  obtain ⟨hx,hy,hne,hmin,hmax⟩ := hends
  let xm : VignaliCarrier s := ⟨x,hx⟩
  let ym : VignaliCarrier s := ⟨y,hy⟩
  have hxy : xm ≠ ym := by
    intro h
    exact hne (congrArg Subtype.val h)
  have hmin' : ∀ p : VignaliCarrier s, ¬ p < xm := fun p => hmin p p.2
  have hmax' : ∀ p : VignaliCarrier s, ¬ ym < p := fun p => hmax p p.2
  have hge := CP.chan_pak_8_1_unconditional hxy hmin' hmax'
  have heq := CP.chan_pak_8_1_eq_iff hxy hmin' hmax'
  have hstrict := lt_of_le_of_ne hge (fun h => hinc.1 ((heq.mp h).1.le))
  change (_ : ℝ) < _ at hstrict
  rw [count_erase s x hx, count_erase s y hy, count_univ s, count_double s x y] at hstrict
  rw [Fintype.card_coe] at hstrict
  have hxpos := cp_numLE_pos ((Finset.univ : Finset (VignaliCarrier s)).erase xm)
  have hypos := cp_numLE_pos ((Finset.univ : Finset (VignaliCarrier s)).erase ym)
  rw [count_erase s x hx] at hxpos
  rw [count_erase s y hy] at hypos
  have hden : 0 < (numLE (s.erase x) : ℝ) * numLE (s.erase y) := by positivity
  have hR : (s.card : ℝ) / (2 * ((s.card : ℝ) - 1)) < R s x y := by
    unfold R
    exact (lt_div_iff₀ hden).mpr hstrict
  refine ⟨hR,?_⟩
  have hn : 2 ≤ s.card := by
    have hs : ({x,y} : Finset α) ⊆ s := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    simpa [Finset.card_pair hne] using Finset.card_le_card hs
  have hn' : (2 : ℝ) ≤ s.card := by exact_mod_cast hn
  have hpos : 0 < ((s.card : ℝ)-1) / (s.card : ℝ) :=
    div_pos (by linarith) (by linarith)
  have hm := mul_lt_mul_of_pos_left hR hpos
  have hcalc : ((s.card : ℝ)-1) / (s.card : ℝ) *
        ((s.card : ℝ) / (2 * ((s.card : ℝ)-1))) = 1/2 := by
    field_simp [show (s.card : ℝ)-1 ≠ 0 by linarith]
  unfold r
  rwa [hcalc] at hm
