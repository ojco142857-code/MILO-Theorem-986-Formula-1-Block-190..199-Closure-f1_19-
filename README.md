# Teorema #986 de MILO — Cierre del Bloque 19 de Fórmula 1 (`j ∈ 190..199`) en la Franja Aislada 6M (`f1_19`)

**Autor / Author:** Guillermo Antonio Rojas Avilés (MILO, Honda, Tolima, Colombia — https://cuadradosmagicos3x3.com/)  
**Fecha / Date:** 2026-12-22  
**Referencia en el Índice Maestro de MILO:** Teorema `#986` (`CuadradosMagicos3x3.Nivel3.Seccion8_55.CierreAislado6M.f1_19`, Sección `8.55`, archivo fuente `FORMAL_N3/CierreAislado6M_8_55.lean`, línea 223).

---

## Resumen científico (Español)

En la rama $N_3$ del proyecto MILO sobre cuadrados mágicos $3 \times 3$ de nueve cuadrados perfectos estrictamente positivos, distintos y primitivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, ocho sumas mágicas iguales a $3E$), la Sección `8.55` certifica el cierre exhaustivo del punto aislado $k_1 = t = m_0 = 1$ en toda la franja $1 \le N_* \le 6\,034\,536$ del sector $17 \mid m_G$, $\neg\mathrm{IsSquare}(N_* \bmod 17)$, elevando el umbral del sector a $N_* \ge 6\,034\,553$.

Dentro de la Fórmula 1 ($g(j) = (83\,521 + (2j + 1)^2)/2$, $0 \le j < 204$), el **Teorema `#986` de MILO** (`f1_19`) certifica en el núcleo de Lean 4 (`by decide`, sin `native_decide` y sin `Nat.sqrt`) el cierre completo del **bloque 19** ($190 \le j \le 199$, $114\,341 \le g(j) \le 121\,361$):
- En $j = 195$, $2 \cdot 195 + 1 = 391 = 17 \cdot 23$ produce $g(195) = 118\,201 = 289 \cdot 409$, divisible por $17^2$ y excluido directamente por la condición $17 \nmid g$.
- En los $9$ valores restantes de $j$, de los $2\,446$ pares activos $(g, K)$ con $K \equiv 61 g$ o $228 g \pmod{289}$ y $9 K^2 \le g^2$, exactamente $2\,445$ ($99.96\%$) caen en la criba cuadrática `pasaQR6M` y el único par restante ($j = 194$, $g = 117\,421$) cae en `pasaFiltrosN854` ($0$ supervivientes locales).

Este paquete autocontenido certifica en **Lean 4.36.0 + Mathlib** y en **SymPy 1.14.0** el extracto fiel `f1_19` junto con cinco motores estructurales, el cierre efectivo `imposibilidad_solucion_bloque_f1_19` y `teorema_986_maestro`.

### Delimitación honesta del alcance
El Teorema `#986` y sus motores cierran incondicionalmente el bloque $190 \le j \le 199$ de Fórmula 1 en la franja $1 \le N_* \le 6\,034\,536$ del punto aislado $k_1 = t = m_0 = 1$. El régimen $N_* \ge 6\,034\,553$, el cierre global de $N_3$ y el problema $9/9$ para $\omega(E) \ge 4$ permanecen abiertos.

---

## Scientific Summary (English)

Within the $N_3$ branch of the MILO project on $3 \times 3$ magic squares of nine distinct, primitive, strictly positive integer squares ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, eight equal magic sums $3E$), Section `8.55` certifies the exhaustive closure of the isolated point $k_1 = t = m_0 = 1$ across $1 \le N_* \le 6\,034\,536$. **Theorem `#986` of MILO** (`f1_19`) verifies inside Lean 4's kernel (`by decide`, zero `native_decide`, zero `Nat.sqrt`) the complete elimination of block 19 ($190 \le j \le 199$, $114\,341 \le g(j) \le 121\,361$) of Formula 1, including the direct $17^2$-divisible exclusion at $j = 195$ ($g(195) = 118\,201 = 289 \cdot 409$) and the elimination of all $2\,446$ active pairs across the remaining nine indices with zero local survivors.

This self-contained package formally verifies in **Lean 4.36.0 + Mathlib** (zero `sorry`, zero `sorryAx`, no `native_decide`, standard axioms only) and in **SymPy 1.14.0** both `f1_19` and five structural engines plus `imposibilidad_solucion_bloque_f1_19`.

---

## Contenido del paquete (12 archivos exactos)

| # | Archivo | Descripción |
|---:|---|---|
| 1 | `Articulo_Cientifico_Teorema_986.pdf` | Artículo científico autocontenido (A4, márgenes 2.5 cm, 0 desbordamientos). |
| 2 | `Articulo_Cientifico_Teorema_986.tex` | Fuente LaTeX del artículo científico. |
| 3 | `Demostracion_Completa_Teorema_986.pdf` | Demostración paso a paso completa y autocontenida (A4, márgenes 2.5 cm). |
| 4 | `Demostracion_Completa_Teorema_986.tex` | Fuente LaTeX de la demostración completa. |
| 5 | `README.md` | Documentación científica bilingüe (Español / English). |
| 6 | `Teorema986BloqueF1_19.lean` | Extracto puro en Lean 4.36.0 del Teorema `#986` (`f1_19`). |
| 7 | `Teorema986BloqueF1_19Verificado.lean` | Objetivo Lake con los 5 motores, `imposibilidad_solucion_bloque_f1_19` y `teorema_986_maestro`. |
| 8 | `VERIFICACION_FINAL_LEAN.txt` | Resumen de certificación formal y auditoría de axiomas. |
| 9 | `verificacion_lean_registro.txt` | Registro completo de salida de Lean 4.36.0 (`EXIT_CODE = 0`). |
| 10 | `lakefile.lean` | Configuración Lake para Lean 4.36.0 + Mathlib. |
| 11 | `lake-manifest.json` | Manifiesto exacto de dependencias (`"name": "Teorema986BloqueF1_19"`). |
| 12 | `lean-toolchain` | Versión fijada del compilador (`leanprover/lean4:v4.36.0`). |

## Reproducción local

```bash
lake build
```
