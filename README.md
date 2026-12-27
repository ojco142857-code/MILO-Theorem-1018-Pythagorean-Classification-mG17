# Teorema #1018 de MILO — `clasificacion_g_hasta_125287`

**Español / English**

---

## Español

### Descripción científica

Este paquete autocontenido certifica en **Lean 4.36.0 + Mathlib** y **SymPy 1.14.0** el **Teorema #1018** del Índice Maestro de MILO (`clasificacion_g_hasta_125287`), procedente de `FORMAL_N3/CierreM0UnoCuatroSupervivientes_8_59.lean` (Sección 8.59, líneas 336–418), dentro del programa sobre el cuadrado mágico $3 \times 3$ de nueve cuadrados perfectos estrictamente positivos ($9/9$, Nivel 3 / $N_3$).

En el sector $17 \mid m_G$ ($k_1 = t = 1$, $F = 289 = 17^2$), toda solución entera $(g, z, \tilde{u})$ de la ecuación pitagórica
$$g^2 = 289^2 z^2 + \tilde{u}^2 \qquad (|g| \le 125\,287,\; g \text{ impar},\; 17 \nmid g,\; z \neq 0,\; \tilde{u} \neq 0)$$
pertenece exactamente a una de tres ramas:
1. El valor excepcional no coprimo $|g| = 125\,283 = 3 \cdot 41\,761$ ($\gcd(g, \tilde{u}) = 3$);
2. **Fórmula 1:** $|g| = \frac{83\,521 + (2j + 1)^2}{2} = 41\,761 + 2j(j+1)$ con $0 \le j < 204$;
3. **Fórmula 2:** $|g| = 83\,521 + 4j^2$ con $1 \le j \le 102$.

### Motores estructurales certificados (`Teorema1018ClasificacionGHasta125287Verificado.lean`)

1. **Motor 1 (`identidades_parametricas_y_realizacion_1018`):** Recíproco constructivo exacto para Fórmula 1, Fórmula 2 y el caso excepcional $(125\,283, 3, 125\,280)$ con $\gcd(125\,283, 125\,280) = 3$.
2. **Motor 2 (`cota_inferior_universal_y_cotas_ramas_1018`):** Cota inferior universal $41\,761 \le |g|$ y rangos exactos $[41\,761, 124\,585]$ (Fórmula 1) y $[83\,525, 125\,137]$ (Fórmula 2).
3. **Motor 3 (`separacion_mod4_y_disjuncion_125283_1018`):** Separación módulo $4$: toda Fórmula 1 y toda Fórmula 2 satisfacen $|g| \equiv 1 \pmod 4$, mientras que $125\,283 \equiv 3 \pmod 4$, probando disjunción estricta y refinamiento automático bajo $|g| \equiv 1 \pmod 4$.
4. **Motor 4 (`doble_representacion_116645_y_umbrales_1018`):** Doble representación pitagórica del único solapamiento válido $g = 116\,645$ ($(116\,645, 387, 33\,124)$ y $(116\,645, 364, 50\,397)$) y valores exactos inmediatamente por encima de $125\,287$: $g_1(204) = 125\,401$, $g_2(103) = 125\,957$ y $3 \cdot 41\,765 = 125\,295$.
5. **Motor 5 (`necesidad_hipotesis_y_testigos_1018`):** Necesidad constructiva de las hipótesis $|g| \le 125\,287$ (testigo $(125\,295, 9, 125\,268)$) y $17 \nmid g$ (testigo $(1\,445, 3, 1\,156) = 289 \times (5, 3, 4)$).
6. **Teorema Maestro (`teorema_1018_maestro`):** Síntesis unificada del paquete.

### Alcance honesto

Certifica incondicionalmente el Teorema #1018 y sus cinco motores sobre $\mathbb{Z}$ y $\mathbb{N}$. No cierra por sí solo el rango $N_* \ge 6\,035\,200$ en el sector $17 \mid m_G$, no cierra globalmente Nivel 3 ($N_3$) ni resuelve el problema $9/9$ estrictamente positivo para $\omega(E) \ge 4$.

---

## English

### Scientific Overview

This self-contained package formally verifies in **Lean 4.36.0 + Mathlib** and **SymPy 1.14.0** **Theorem #1018** of the MILO Master Index (`clasificacion_g_hasta_125287`), extracted from `FORMAL_N3/CierreM0UnoCuatroSupervivientes_8_59.lean` (Section 8.59, lines 336–418), within the MILO program on the strictly positive $3 \times 3$ magic square of squares ($9/9$, Level 3 / $N_3$).

In the $17 \mid m_G$ sector ($F = 289 = 17^2$), every integer solution $(g, z, \tilde{u})$ of $g^2 = 289^2 z^2 + \tilde{u}^2$ with $|g| \le 125\,287$, $g$ odd, $17 \nmid g$, $z \neq 0$, $\tilde{u} \neq 0$ belongs to exactly one of three classes: the non-primitive value $|g| = 125\,283$ ($d = 3$), Formula 1 ($j < 204$), or Formula 2 ($1 \le j \le 102$).

The verified Lake target certifies five structural engines—parametric realization identities, universal lower bound $41\,761 \le |g|$ and exact branch ranges, modulo-$4$ separation of $125\,283$, the double Pythagorean representation of the unique valid overlap $g = 116\,645$ together with sharp post-threshold values, and constructive necessity witnesses $(125\,295, 9, 125\,268)$ and $(1\,445, 3, 1\,156)$—with `0 sorry`, `0 sorryAx`, no `native_decide`, and standard axioms only.

### Honest Scope

This package unconditionally certifies Theorem #1018 and its five engines over $\mathbb{Z}$ and $\mathbb{N}$. It does not globally close Level 3 ($N_3$) or the strictly positive $9/9$ problem for $\omega(E) \ge 4$.

---

## Contenido del paquete (12 archivos canónicos)

1. `Articulo_Cientifico_Teorema_1018.pdf` / `Articulo_Cientifico_Teorema_1018.tex`
2. `Demostracion_Completa_Teorema_1018.pdf` / `Demostracion_Completa_Teorema_1018.tex`
3. `README.md`
4. `Teorema1018ClasificacionGHasta125287.lean`
5. `Teorema1018ClasificacionGHasta125287Verificado.lean`
6. `VERIFICACION_FINAL_LEAN.txt`
7. `verificacion_lean_registro.txt`
8. `lakefile.lean`
9. `lake-manifest.json`
10. `lean-toolchain`

**Autor / Author:** Guillermo Antonio Rojas Avilés — MILO, Honda, Tolima, Colombia (`https://cuadradosmagicos3x3.com/`)
