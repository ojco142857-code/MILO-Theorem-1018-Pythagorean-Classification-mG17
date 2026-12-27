import Mathlib.Tactic

namespace CuadradosMagicos3x3.Nivel3.Seccion8_59

private lemma cota_primitiva_41761 (gN uN zN : Nat)
    (_hg_odd : gN % 2 = 1) (_hg17 : ¬ 17 ∣ gN)
    (hz_pos : 0 < zN) (hu_pos : 0 < uN)
    (hcop_gu : Nat.Coprime gN uN)
    (hpit : gN * gN = 83521 * (zN * zN) + uN * uN) :
    41761 ≤ gN := by
  have hu_lt : uN < gN := by nlinarith
  have hprod : (gN - uN) * (gN + uN) = 83521 * (zN * zN) := by
    have h1 : (gN - uN) * (gN + uN) + uN * uN = gN * gN := by
      zify [Nat.le_of_lt hu_lt]; ring
    omega
  have hcop17_sub_add : Nat.Coprime (gN - uN) (gN + uN) ∨
      Nat.gcd (gN - uN) (gN + uN) = 2 := by
    set d := Nat.gcd (gN - uN) (gN + uN)
    have hd1 : d ∣ gN - uN := Nat.gcd_dvd_left _ _
    have hd2 : d ∣ gN + uN := Nat.gcd_dvd_right _ _
    have hd2g : d ∣ 2 * gN := by
      have hsum : (gN - uN) + (gN + uN) = 2 * gN := by omega
      rw [← hsum]; exact dvd_add hd1 hd2
    have hd2u : d ∣ 2 * uN := by
      have hdif : (gN + uN) - (gN - uN) = 2 * uN := by omega
      rw [← hdif]; exact Nat.dvd_sub hd2 hd1
    have hd2_gcd : d ∣ Nat.gcd (2 * gN) (2 * uN) := Nat.dvd_gcd hd2g hd2u
    rw [Nat.gcd_mul_left, hcop_gu.gcd_eq_one, mul_one] at hd2_gcd
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
    have hd_le : d ≤ 2 := Nat.le_of_dvd (by norm_num) hd2_gcd
    have hcases : d = 1 ∨ d = 2 := by omega
    rcases hcases with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  have h17_not_both : ¬ (17 ∣ gN - uN ∧ 17 ∣ gN + uN) := by
    rintro ⟨h1, h2⟩
    have h17d : 17 ∣ Nat.gcd (gN - uN) (gN + uN) := Nat.dvd_gcd h1 h2
    rcases hcop17_sub_add with hc | h2g
    · rw [hc.gcd_eq_one] at h17d; omega
    · rw [h2g] at h17d; omega
  have h83521 : 83521 ∣ gN - uN ∨ 83521 ∣ gN + uN := by
    have hpow : (17 : Nat) ^ 4 ∣ (gN - uN) * (gN + uN) := by
      refine ⟨zN * zN, ?_⟩
      simpa [show (17 : Nat) ^ 4 = 83521 by norm_num] using hprod
    by_cases h1 : 17 ∣ gN - uN
    · left
      have hnot2 : ¬ 17 ∣ gN + uN := fun h2 => h17_not_both ⟨h1, h2⟩
      have hcop17 : Nat.Coprime ((17 : Nat) ^ 4) (gN + uN) :=
        ((by norm_num : Nat.Prime 17).coprime_iff_not_dvd.mpr hnot2).pow_left 4
      simpa [show (17 : Nat) ^ 4 = 83521 by norm_num] using hcop17.dvd_of_dvd_mul_right hpow
    · right
      have hcop17 : Nat.Coprime ((17 : Nat) ^ 4) (gN - uN) :=
        ((by norm_num : Nat.Prime 17).coprime_iff_not_dvd.mpr h1).pow_left 4
      simpa [show (17 : Nat) ^ 4 = 83521 by norm_num] using hcop17.dvd_of_dvd_mul_left hpow
  rcases h83521 with hsub | hadd
  · have hle : 83521 ≤ gN - uN := Nat.le_of_dvd (by omega) hsub
    omega
  · have hle : 83521 ≤ gN + uN := Nat.le_of_dvd (by omega) hadd
    omega

private lemma clasificacion_primitiva_hasta_125287 (gN uN zN : Nat)
    (hg_le : gN ≤ 125287) (hg_odd : gN % 2 = 1) (hg17 : ¬ 17 ∣ gN)
    (hz_pos : 0 < zN) (hu_pos : 0 < uN)
    (_hcop_gu : Nat.Coprime gN uN)
    (hpit : gN * gN = 83521 * (zN * zN) + uN * uN) :
    gN = 125283 ∨
    (∃ j : ℕ, j < 204 ∧ gN = (83521 + (2 * j + 1) * (2 * j + 1)) / 2) ∨
    (∃ j : ℕ, 1 ≤ j ∧ j ≤ 102 ∧ gN = 83521 + 4 * j * j) := by
  have hu_lt : uN < gN := by nlinarith
  have hprod : (gN - uN) * (gN + uN) = 83521 * (zN * zN) := by
    have h1 : (gN - uN) * (gN + uN) + uN * uN = gN * gN := by
      zify [Nat.le_of_lt hu_lt]; ring
    omega
  have h17_not_both : ¬ (17 ∣ gN - uN ∧ 17 ∣ gN + uN) := by
    rintro ⟨h1, h2⟩
    have hsum : 17 ∣ 2 * gN := by
      have hs : (gN - uN) + (gN + uN) = 2 * gN := by omega
      rw [← hs]; exact dvd_add h1 h2
    exact hg17 ((by norm_num : Nat.Coprime 17 2).dvd_of_dvd_mul_left hsum)
  have h83521 : 83521 ∣ gN + uN ∨ 83521 ∣ gN - uN := by
    have hpow : (17 : Nat) ^ 4 ∣ (gN - uN) * (gN + uN) := by
      refine ⟨zN * zN, ?_⟩
      simpa [show (17 : Nat) ^ 4 = 83521 by norm_num] using hprod
    by_cases h1 : 17 ∣ gN - uN
    · right
      have hnot2 : ¬ 17 ∣ gN + uN := fun h2 => h17_not_both ⟨h1, h2⟩
      have hcop17 : Nat.Coprime ((17 : Nat) ^ 4) (gN + uN) :=
        ((by norm_num : Nat.Prime 17).coprime_iff_not_dvd.mpr hnot2).pow_left 4
      simpa [show (17 : Nat) ^ 4 = 83521 by norm_num] using hcop17.dvd_of_dvd_mul_right hpow
    · left
      have hcop17 : Nat.Coprime ((17 : Nat) ^ 4) (gN - uN) :=
        ((by norm_num : Nat.Prime 17).coprime_iff_not_dvd.mpr h1).pow_left 4
      simpa [show (17 : Nat) ^ 4 = 83521 by norm_num] using hcop17.dvd_of_dvd_mul_left hpow
  clear hpit
  by_cases hu_even : uN % 2 = 0
  · rcases h83521 with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hq_pos : 0 < q := by
        cases q with
        | zero => simp at hq; omega
        | succ q => exact Nat.succ_pos q
      have hq_odd : q % 2 = 1 := by
        have h1 : (gN + uN) % 2 = 1 := by rw [Nat.add_mod, hg_odd, hu_even]
        rw [hq, Nat.mul_mod] at h1
        have h83 : 83521 % 2 = 1 := by norm_num
        rw [h83] at h1
        have hq2 : q % 2 = 0 ∨ q % 2 = 1 := Nat.mod_two_eq_zero_or_one q
        rcases hq2 with h0 | h0 <;> simp [h0] at h1 ⊢
      have hq_lt : q < 4 := by
        by_contra hge
        have h4 : 4 ≤ q := Nat.le_of_not_lt hge
        have hle : 83521 * 4 ≤ gN + uN := by rw [hq]; exact Nat.mul_le_mul_left 83521 h4
        clear hprod hq; omega
      have hq_cases : q = 1 ∨ q = 3 := by clear hprod hq; omega
      rcases hq_cases with rfl | rfl
      · right; left
        rw [mul_one] at hq
        rw [hq] at hprod
        have hsub : gN - uN = zN * zN :=
          Nat.eq_of_mul_eq_mul_left (show 0 < 83521 by norm_num) (by rw [mul_comm, hprod])
        have h2g : 2 * gN = 83521 + zN * zN := by omega
        have hz_odd : zN % 2 = 1 := by
          by_contra hze
          have hz0 : zN % 2 = 0 := by omega
          have hz2 : (zN * zN) % 2 = 0 := by rw [Nat.mul_mod, hz0]
          omega
        have hz_le : zN ≤ 407 := by
          by_contra hgt
          have hge : 409 ≤ zN := by omega
          have hsq : 167281 ≤ zN * zN := by
            calc (167281 : ℕ) = 409 * 409 := by norm_num
              _ ≤ zN * zN := Nat.mul_le_mul hge hge
          omega
        refine ⟨zN / 2, by omega, ?_⟩
        have h2j : 2 * (zN / 2) + 1 = zN := by omega
        rw [h2j, ← h2g]; omega
      · left
        have hprod3 : 3 * (gN - uN) = zN * zN := by
          have h1 : 83521 * (3 * (gN - uN)) = 83521 * (zN * zN) := by
            rw [← hprod, hq]; ring
          exact Nat.eq_of_mul_eq_mul_left (by norm_num) h1
        have h3z2 : 3 ∣ zN * zN := ⟨gN - uN, hprod3.symm⟩
        have h3z : 3 ∣ zN := (Nat.prime_three.dvd_mul.mp h3z2).elim id id
        rcases h3z with ⟨k, rfl⟩
        have hk_pos : 0 < k := by nlinarith
        have hsub3 : gN - uN = 3 * (k * k) := by
          have : 3 * (gN - uN) = 3 * (3 * (k * k)) := by linarith
          exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
        have hk_le : k ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ k := by omega
          have hsq : 4 ≤ k * k := Nat.mul_le_mul h2 h2
          omega
        have hk1 : k = 1 := by omega
        subst hk1; omega
    · right; left
      have hq_pos : 0 < q := by
        cases q with
        | zero => simp at hq; omega
        | succ q => exact Nat.succ_pos q
      have hq1 : q = 1 := by
        by_contra hne
        have h2 : 2 ≤ q := by clear hprod hq; omega
        have hle : 83521 * 2 ≤ gN - uN := by rw [hq]; exact Nat.mul_le_mul_left 83521 h2
        clear hprod hq; omega
      subst hq1; rw [mul_one] at hq
      rw [hq] at hprod
      have hadd : gN + uN = zN * zN := Nat.eq_of_mul_eq_mul_left (by norm_num) hprod
      have h2g : 2 * gN = 83521 + zN * zN := by omega
      have hz_odd : zN % 2 = 1 := by
        by_contra hze
        have hz0 : zN % 2 = 0 := by omega
        have hz2 : (zN * zN) % 2 = 0 := by rw [Nat.mul_mod, hz0]
        omega
      have hz_le : zN ≤ 407 := by
        by_contra hgt
        have hge : 409 ≤ zN := by omega
        have hsq : 167281 ≤ zN * zN := by
          calc (167281 : ℕ) = 409 * 409 := by norm_num
            _ ≤ zN * zN := Nat.mul_le_mul hge hge
        omega
      refine ⟨zN / 2, by omega, ?_⟩
      have h2j : 2 * (zN / 2) + 1 = zN := by omega
      rw [h2j, ← h2g]; omega
  · right; right
    set a := (gN - uN) / 2
    set b := (gN + uN) / 2
    have hga : gN - uN = 2 * a := by clear hprod h83521; omega
    have hgb : gN + uN = 2 * b := by clear hprod h83521; omega
    have hgab : gN = a + b := by clear hprod h83521; omega
    have ha_pos : 0 < a := by clear hprod h83521; omega
    have hb_pos : 0 < b := by clear hprod h83521; omega
    have h4ab : 4 * (a * b) = 83521 * (zN * zN) := by
      calc 4 * (a * b) = (2 * a) * (2 * b) := by ring
        _ = (gN - uN) * (gN + uN) := by rw [← hga, ← hgb]
        _ = 83521 * (zN * zN) := hprod
    have hz_even : zN % 2 = 0 := by
      by_contra hzo
      have hz1 : zN % 2 = 1 := by clear hprod h83521 h4ab; omega
      have hz2 : (zN * zN) % 2 = 1 := by rw [Nat.mul_mod, hz1]
      have h83 : 83521 % 2 = 1 := by norm_num
      have hrhs : (83521 * (zN * zN)) % 2 = 1 := by rw [Nat.mul_mod, h83, hz2]
      have hlhs : (4 * (a * b)) % 2 = 0 := by clear hprod h83521 h4ab; omega
      rw [← h4ab, hlhs] at hrhs
      exact absurd hrhs (by decide)
    set z0 := zN / 2
    have hz2 : zN = 2 * z0 := by clear hprod h83521 h4ab; omega
    have hz0_pos : 0 < z0 := by clear hprod h83521 h4ab; omega
    have hab : a * b = 83521 * (z0 * z0) := by
      have : 4 * (a * b) = 4 * (83521 * (z0 * z0)) := by rw [h4ab, hz2]; ring
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
    have hb_eq : b = 83521 := by
      rcases h83521 with hadd | hsub
      · rw [hgb] at hadd
        obtain ⟨q, hq⟩ := (by norm_num : Nat.Coprime 83521 2).dvd_of_dvd_mul_left hadd
        have hq_pos : 0 < q := by
          cases q with
          | zero => simp at hq; exact absurd hq (Nat.ne_of_gt hb_pos)
          | succ q => exact Nat.succ_pos q
        have hq1 : q = 1 := by
          by_contra hne
          have h2 : 2 ≤ q := by clear hprod h4ab hab hadd hq; omega
          have hle : 83521 * 2 ≤ b := by rw [hq]; exact Nat.mul_le_mul_left 83521 h2
          clear hprod h4ab hab hadd hq; omega
        rw [hq1, mul_one] at hq; exact hq
      · rw [hga] at hsub
        have ha_ge : 83521 ≤ a := Nat.le_of_dvd ha_pos
          ((by norm_num : Nat.Coprime 83521 2).dvd_of_dvd_mul_left hsub)
        clear hprod h4ab hab hsub; omega
    have ha_eq : a = z0 * z0 := by
      rw [hb_eq] at hab
      exact Nat.eq_of_mul_eq_mul_left (show 0 < 83521 by norm_num) (by rw [mul_comm, hab])
    clear hprod h83521 h4ab hab
    have hg_eq : gN = 83521 + z0 * z0 := by omega
    have hz0_even : z0 % 2 = 0 := by
      by_contra hzo
      have hz01 : z0 % 2 = 1 := by omega
      have hz02 : (z0 * z0) % 2 = 1 := by rw [Nat.mul_mod, hz01]
      omega
    set j := z0 / 2
    have hj2 : z0 = 2 * j := by omega
    have hz0_sq : z0 * z0 = 4 * j * j := by rw [hj2]; ring
    have hj_le : j ≤ 102 := by
      by_contra hgt
      have hge : 103 ≤ j := by omega
      have hsq : 10609 ≤ j * j := by
        calc (10609 : ℕ) = 103 * 103 := by norm_num
          _ ≤ j * j := Nat.mul_le_mul hge hge
      have h4 : 4 * (j * j) = 4 * j * j := by ring
      omega
    exact ⟨j, by omega, hj_le, by rw [hg_eq, hz0_sq]⟩

/-- 1. Clasificación completa de `|g| ≤ 125287` en `g^2 = 289^2 * z^2 + u_tilde^2`
    (incluyendo el caso no coprimo `d = 3 ⇒ |g| = 125283`). -/
theorem clasificacion_g_hasta_125287
    (g z u_tilde : ℤ)
    (hg_le : g.natAbs ≤ 125287)
    (hg_odd : g.natAbs % 2 = 1)
    (hg17 : ¬ (17 : ℤ) ∣ g)
    (hz_ne : z ≠ 0) (hu_ne : u_tilde ≠ 0)
    (hg_pit : g ^ 2 = (289 : ℤ) ^ 2 * z ^ 2 + u_tilde ^ 2) :
    g.natAbs = 125283 ∨
    (∃ j : ℕ, j < 204 ∧ g.natAbs = (83521 + (2 * j + 1) * (2 * j + 1)) / 2) ∨
    (∃ j : ℕ, 1 ≤ j ∧ j ≤ 102 ∧ g.natAbs = 83521 + 4 * j * j) := by
  set gN := g.natAbs
  set uN := u_tilde.natAbs
  set zN := z.natAbs
  have hz_pos : 0 < zN := Int.natAbs_pos.mpr hz_ne
  have hu_pos : 0 < uN := Int.natAbs_pos.mpr hu_ne
  have hg17N : ¬ 17 ∣ gN := fun h => hg17 (Int.natCast_dvd.mpr h)
  have hpitN : gN * gN = 83521 * (zN * zN) + uN * uN := by
    have hZ : (gN : ℤ) * gN = 83521 * ((zN : ℤ) * zN) + (uN : ℤ) * uN := by
      have h1 : (gN : ℤ) * gN = g ^ 2 := by simp [gN, sq]
      have h2 : (zN : ℤ) * zN = z ^ 2 := by simp [zN, sq]
      have h3 : (uN : ℤ) * uN = u_tilde ^ 2 := by simp [uN, sq]
      rw [h1, h2, h3]; linarith [hg_pit, show (289 : ℤ) ^ 2 = 83521 by norm_num]
    exact_mod_cast hZ
  set d := Nat.gcd gN uN
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right gN hu_pos
  by_cases hd1 : d = 1
  · exact clasificacion_primitiva_hasta_125287 gN uN zN hg_le hg_odd hg17N hz_pos hu_pos hd1 hpitN
  · left
    have hdg : d ∣ gN := Nat.gcd_dvd_left gN uN
    have hdu : d ∣ uN := Nat.gcd_dvd_right gN uN
    have hd_odd : d % 2 = 1 := by
      rcases hdg with ⟨q, hq⟩
      have h1 := hg_odd; rw [hq, Nat.mul_mod] at h1
      have hd2 : d % 2 = 0 ∨ d % 2 = 1 := by omega
      rcases hd2 with h0 | h0 <;> simp [h0] at h1 ⊢
    have hd_ge3 : 3 ≤ d := by omega
    have hd17 : ¬ 17 ∣ d := fun h => hg17N (dvd_trans h hdg)
    have hcop_d83 : Nat.Coprime (d * d) 83521 := by
      have hc1 : Nat.Coprime d 17 :=
        ((by norm_num : Nat.Prime 17).coprime_iff_not_dvd.mpr hd17).symm
      simpa [show (17 : Nat) ^ 4 = 83521 by norm_num, sq] using (hc1.pow_left 2).pow_right 4
    have hd2_z2 : d * d ∣ zN * zN := by
      have hd2_prod : d * d ∣ 83521 * (zN * zN) := by
        have hdg2 : d * d ∣ gN * gN := mul_dvd_mul hdg hdg
        have hdu2 : d * d ∣ uN * uN := mul_dvd_mul hdu hdu
        have hsub : gN * gN - uN * uN = 83521 * (zN * zN) := by omega
        rw [← hsub]; exact Nat.dvd_sub hdg2 hdu2
      exact hcop_d83.dvd_of_dvd_mul_left hd2_prod
    have hdz : d ∣ zN := by
      rw [← sq, ← sq] at hd2_z2
      exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hd2_z2
    rcases hdg with ⟨g0, hg0⟩
    rcases hdu with ⟨u0, hu0⟩
    rcases hdz with ⟨z0, hz0⟩
    have hg0_odd : g0 % 2 = 1 := by
      have h1 := hg_odd; rw [hg0, Nat.mul_mod] at h1
      have hg2 : g0 % 2 = 0 ∨ g0 % 2 = 1 := by omega
      rcases hg2 with h0 | h0 <;> simp [h0] at h1 ⊢
    have hg0_17 : ¬ 17 ∣ g0 := fun h => hg17N (by rw [hg0]; exact dvd_mul_of_dvd_right h d)
    have hz0_pos : 0 < z0 := by nlinarith
    have hu0_pos : 0 < u0 := by nlinarith
    have hcop0 : Nat.Coprime g0 u0 := by
      have h1 : d = Nat.gcd (d * g0) (d * u0) := by rw [← hg0, ← hu0]
      rw [Nat.gcd_mul_left] at h1
      have : d * 1 = d * Nat.gcd g0 u0 := by simpa using h1
      exact (Nat.eq_of_mul_eq_mul_left hd_pos this).symm
    have hpit0 : g0 * g0 = 83521 * (z0 * z0) + u0 * u0 := by
      have hmul : (d * d) * (g0 * g0) = (d * d) * (83521 * (z0 * z0) + u0 * u0) := by
        calc (d * d) * (g0 * g0) = (d * g0) * (d * g0) := by ring
          _ = gN * gN := by rw [← hg0]
          _ = 83521 * (zN * zN) + uN * uN := hpitN
          _ = 83521 * ((d * z0) * (d * z0)) + (d * u0) * (d * u0) := by rw [hz0, hu0]
          _ = (d * d) * (83521 * (z0 * z0) + u0 * u0) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by nlinarith) hmul
    have hg0_ge : 41761 ≤ g0 :=
      cota_primitiva_41761 g0 u0 z0 hg0_odd hg0_17 hz0_pos hu0_pos hcop0 hpit0
    have hd_eq3 : d = 3 := by
      by_contra hne
      have h5 : 5 ≤ d := by omega
      nlinarith
    have hg0_le : g0 ≤ 41762 := by nlinarith
    have hg0_eq : g0 = 41761 := by omega
    rw [hg0, hd_eq3, hg0_eq]

#print axioms clasificacion_g_hasta_125287

end CuadradosMagicos3x3.Nivel3.Seccion8_59
