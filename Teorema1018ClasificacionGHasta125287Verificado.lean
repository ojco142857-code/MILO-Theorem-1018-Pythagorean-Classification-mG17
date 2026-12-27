import Teorema1018ClasificacionGHasta125287

namespace MILO.Teorema1018Verificado

open CuadradosMagicos3x3.Nivel3.Seccion8_59

/-- **Motor 1:** Identidades pitagóricas exactas (recíproco constructivo de `#1018`):
    - Fórmula 1 (`j : ℕ`): `g1(j) = 41761 + 2*j*(j+1) = (83521 + (2*j+1)^2) / 2` satisface
      `g1(j)^2 = 289^2 * (2*j+1)^2 + (41760 - 2*j*(j+1))^2`.
    - Fórmula 2 (`j : ℕ`): `g2(j) = 83521 + 4*j^2` satisface
      `g2(j)^2 = 289^2 * (4*j)^2 + (83521 - 4*j^2)^2`.
    - Caso excepcional `d = 3`: `125283^2 = 289^2 * 3^2 + 125280^2` con `gcd(125283, 125280) = 3`. -/
theorem identidades_parametricas_y_realizacion_1018 (j : ℕ) :
    ((83521 + (2 * j + 1) * (2 * j + 1)) / 2 = 41761 + 2 * j * (j + 1)) ∧
    (((41761 + 2 * (j : ℤ) * ((j : ℤ) + 1)) ^ 2) =
      (289 : ℤ) ^ 2 * (2 * (j : ℤ) + 1) ^ 2 + (41760 - 2 * (j : ℤ) * ((j : ℤ) + 1)) ^ 2) ∧
    (((83521 + 4 * (j : ℤ) ^ 2) ^ 2) =
      (289 : ℤ) ^ 2 * (4 * (j : ℤ)) ^ 2 + (83521 - 4 * (j : ℤ) ^ 2) ^ 2) ∧
    ((125283 : ℤ) ^ 2 = (289 : ℤ) ^ 2 * 3 ^ 2 + 125280 ^ 2 ∧ Nat.gcd 125283 125280 = 3) := by
  refine ⟨?_, by ring, by ring, ⟨by norm_num, by decide⟩⟩
  have h : 83521 + (2 * j + 1) * (2 * j + 1) = 2 * (41761 + 2 * j * (j + 1)) := by ring
  rw [h, Nat.mul_div_right _ (by decide : 0 < 2)]

/-- **Motor 2:** Cota inferior universal `41761 ≤ |g|` para toda solución de `#1018`
    y cotas exactas de recorrido de Fórmula 1 (`[41761, 124585]`) y Fórmula 2 (`[83525, 125137]`). -/
theorem cota_inferior_universal_y_cotas_ramas_1018 :
    (∀ g z u_tilde : ℤ, g.natAbs ≤ 125287 → g.natAbs % 2 = 1 → ¬ (17 : ℤ) ∣ g →
      z ≠ 0 → u_tilde ≠ 0 → g ^ 2 = (289 : ℤ) ^ 2 * z ^ 2 + u_tilde ^ 2 →
      41761 ≤ g.natAbs) ∧
    (∀ j : ℕ, j < 204 →
      41761 ≤ (83521 + (2 * j + 1) * (2 * j + 1)) / 2 ∧
      (83521 + (2 * j + 1) * (2 * j + 1)) / 2 ≤ 124585) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 102 →
      83525 ≤ 83521 + 4 * j * j ∧ 83521 + 4 * j * j ≤ 125137) := by
  have hF1 : ∀ j : ℕ, j < 204 →
      41761 ≤ (83521 + (2 * j + 1) * (2 * j + 1)) / 2 ∧
      (83521 + (2 * j + 1) * (2 * j + 1)) / 2 ≤ 124585 := by
    intro j hj
    have hmul : (2 * j + 1) * (2 * j + 1) ≤ 407 * 407 :=
      Nat.mul_le_mul (by omega) (by omega)
    have hpos : 1 ≤ (2 * j + 1) * (2 * j + 1) := by nlinarith
    omega
  have hF2 : ∀ j : ℕ, 1 ≤ j → j ≤ 102 →
      83525 ≤ 83521 + 4 * j * j ∧ 83521 + 4 * j * j ≤ 125137 := by
    intro j hj1 hj2
    have h1 : 1 ≤ j * j := Nat.mul_le_mul hj1 hj1
    have h2 : j * j ≤ 102 * 102 := Nat.mul_le_mul hj2 hj2
    have h4 : 4 * j * j = 4 * (j * j) := by ring
    omega
  refine ⟨?_, hF1, hF2⟩
  intro g z u_tilde hg_le hg_odd hg17 hz hu hpit
  rcases clasificacion_g_hasta_125287 g z u_tilde hg_le hg_odd hg17 hz hu hpit with
    heq | ⟨j, hj, heq⟩ | ⟨j, hj1, hj2, heq⟩
  · omega
  · have := (hF1 j hj).1; omega
  · have := (hF2 j hj1 hj2).1; omega

/-- **Motor 3:** Separación exacta módulo `4`: toda Fórmula 1 y toda Fórmula 2 satisfacen
    `g ≡ 1 (mod 4)`, mientras que `125283 ≡ 3 (mod 4)`. En consecuencia `125283` es
    estrictamente disjunto de ambas familias, y bajo `|g| % 4 = 1` solo sobreviven Fórmula 1 y Fórmula 2. -/
theorem separacion_mod4_y_disjuncion_125283_1018 :
    (∀ j : ℕ, ((83521 + (2 * j + 1) * (2 * j + 1)) / 2) % 4 = 1) ∧
    (∀ j : ℕ, (83521 + 4 * j * j) % 4 = 1) ∧
    (125283 % 4 = 3) ∧
    (∀ g z u_tilde : ℤ, g.natAbs ≤ 125287 → g.natAbs % 4 = 1 → ¬ (17 : ℤ) ∣ g →
      z ≠ 0 → u_tilde ≠ 0 → g ^ 2 = (289 : ℤ) ^ 2 * z ^ 2 + u_tilde ^ 2 →
      (∃ j : ℕ, j < 204 ∧ g.natAbs = (83521 + (2 * j + 1) * (2 * j + 1)) / 2) ∨
      (∃ j : ℕ, 1 ≤ j ∧ j ≤ 102 ∧ g.natAbs = 83521 + 4 * j * j)) := by
  have hm1 : ∀ j : ℕ, ((83521 + (2 * j + 1) * (2 * j + 1)) / 2) % 4 = 1 := by
    intro j
    rw [(identidades_parametricas_y_realizacion_1018 j).1]
    have hev : ∃ t : ℕ, j * (j + 1) = 2 * t := by
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    rcases hev with ⟨t, ht⟩
    rw [show 2 * j * (j + 1) = 2 * (j * (j + 1)) by ring, ht]
    omega
  have hm2 : ∀ j : ℕ, (83521 + 4 * j * j) % 4 = 1 := by
    intro j
    rw [show 4 * j * j = 4 * (j * j) by ring]
    omega
  refine ⟨hm1, hm2, by decide, ?_⟩
  intro g z u_tilde hg_le hg4 hg17 hz hu hpit
  have hg_odd : g.natAbs % 2 = 1 := by omega
  rcases clasificacion_g_hasta_125287 g z u_tilde hg_le hg_odd hg17 hz hu hpit with
    heq | h1 | h2
  · omega
  · exact Or.inl h1
  · exact Or.inr h2

/-- **Motor 4:** Doble representación pitagórica del único solapamiento válido `g = 116645`
    (`j₁ = 193` en Fórmula 1 y `j₂ = 91` en Fórmula 2) y precisión exacta de los umbrales
    inmediatamente superiores a `125287`: `g₁(204) = 125401`, `g₂(103) = 125957` y
    `3 * 41765 = 125295`. -/
theorem doble_representacion_116645_y_umbrales_1018 :
    ((83521 + (2 * 193 + 1) * (2 * 193 + 1)) / 2 = 116645 ∧
     83521 + 4 * 91 * 91 = 116645 ∧
     (116645 : ℤ) ^ 2 = (289 : ℤ) ^ 2 * 387 ^ 2 + 33124 ^ 2 ∧
     (116645 : ℤ) ^ 2 = (289 : ℤ) ^ 2 * 364 ^ 2 + 50397 ^ 2) ∧
    ((83521 + (2 * 204 + 1) * (2 * 204 + 1)) / 2 = 125401 ∧
     83521 + 4 * 103 * 103 = 125957 ∧
     3 * 41765 = 125295) := by
  norm_num

/-- **Motor 5:** Necesidad constructiva de las hipótesis `|g| ≤ 125287` y `¬ 17 ∣ g`:
    - Si se relaja `|g| ≤ 125287`: `(125295, 9, 125268)` cumple la ecuación pitagórica con
      `g` impar y `17 ∤ 125295`, pero queda fuera de las tres ramas de `#1018`.
    - Si se relaja `¬ 17 ∣ g`: la terna `(1445, 3, 1156)` (`289 × (5, 3, 4)`) cumple la
      ecuación con `|g| = 1445 ≤ 125287` impar, pero `1445 < 41761` queda fuera de `#1018`. -/
theorem necesidad_hipotesis_y_testigos_1018 :
    ((125295 : ℤ) ^ 2 = (289 : ℤ) ^ 2 * 9 ^ 2 + 125268 ^ 2 ∧
     (125295 : ℕ) % 2 = 1 ∧ ¬ (17 : ℤ) ∣ 125295 ∧
     ¬ ((125295 : ℕ) = 125283 ∨
        (∃ j : ℕ, j < 204 ∧ 125295 = (83521 + (2 * j + 1) * (2 * j + 1)) / 2) ∨
        (∃ j : ℕ, 1 ≤ j ∧ j ≤ 102 ∧ 125295 = 83521 + 4 * j * j))) ∧
    ((1445 : ℤ) ^ 2 = (289 : ℤ) ^ 2 * 3 ^ 2 + 1156 ^ 2 ∧
     (1445 : ℕ) ≤ 125287 ∧ (1445 : ℕ) % 2 = 1 ∧
     ¬ ((1445 : ℕ) = 125283 ∨
        (∃ j : ℕ, j < 204 ∧ 1445 = (83521 + (2 * j + 1) * (2 * j + 1)) / 2) ∨
        (∃ j : ℕ, 1 ≤ j ∧ j ≤ 102 ∧ 1445 = 83521 + 4 * j * j))) := by
  have hF1 := cota_inferior_universal_y_cotas_ramas_1018.2.1
  have hF2 := cota_inferior_universal_y_cotas_ramas_1018.2.2
  refine ⟨⟨by norm_num, by decide, by omega, ?_⟩, ⟨by norm_num, by decide, by decide, ?_⟩⟩
  · rintro (h | ⟨j, hj, h⟩ | ⟨j, hj1, hj2, h⟩)
    · omega
    · have := (hF1 j hj).2; omega
    · have := (hF2 j hj1 hj2).2; omega
  · rintro (h | ⟨j, hj, h⟩ | ⟨j, hj1, hj2, h⟩)
    · omega
    · have := (hF1 j hj).1; omega
    · have := (hF2 j hj1 hj2).1; omega

/-- **Teorema Maestro del paquete #1018:** Síntesis unificada del Teorema `#1018`
    (`clasificacion_g_hasta_125287`) y sus cinco motores estructurales. -/
theorem teorema_1018_maestro :
    (∀ g z u_tilde : ℤ, g.natAbs ≤ 125287 → g.natAbs % 2 = 1 → ¬ (17 : ℤ) ∣ g →
      z ≠ 0 → u_tilde ≠ 0 → g ^ 2 = (289 : ℤ) ^ 2 * z ^ 2 + u_tilde ^ 2 →
      41761 ≤ g.natAbs ∧
      (g.natAbs = 125283 ∨
       (∃ j : ℕ, j < 204 ∧ g.natAbs = (83521 + (2 * j + 1) * (2 * j + 1)) / 2) ∨
       (∃ j : ℕ, 1 ≤ j ∧ j ≤ 102 ∧ g.natAbs = 83521 + 4 * j * j))) ∧
    ((116645 : ℤ) ^ 2 = (289 : ℤ) ^ 2 * 387 ^ 2 + 33124 ^ 2 ∧
     (116645 : ℤ) ^ 2 = (289 : ℤ) ^ 2 * 364 ^ 2 + 50397 ^ 2) ∧
    ((125295 : ℤ) ^ 2 = (289 : ℤ) ^ 2 * 9 ^ 2 + 125268 ^ 2 ∧
     (1445 : ℤ) ^ 2 = (289 : ℤ) ^ 2 * 3 ^ 2 + 1156 ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g z u_tilde h1 h2 h3 h4 h5 h6
    exact ⟨cota_inferior_universal_y_cotas_ramas_1018.1 g z u_tilde h1 h2 h3 h4 h5 h6,
           clasificacion_g_hasta_125287 g z u_tilde h1 h2 h3 h4 h5 h6⟩
  · exact ⟨doble_representacion_116645_y_umbrales_1018.1.2.2.1,
           doble_representacion_116645_y_umbrales_1018.1.2.2.2⟩
  · exact ⟨necesidad_hipotesis_y_testigos_1018.1.1,
           necesidad_hipotesis_y_testigos_1018.2.1⟩

#print axioms clasificacion_g_hasta_125287
#print axioms identidades_parametricas_y_realizacion_1018
#print axioms cota_inferior_universal_y_cotas_ramas_1018
#print axioms separacion_mod4_y_disjuncion_125283_1018
#print axioms doble_representacion_116645_y_umbrales_1018
#print axioms necesidad_hipotesis_y_testigos_1018
#print axioms teorema_1018_maestro

end MILO.Teorema1018Verificado
